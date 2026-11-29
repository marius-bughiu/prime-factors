import PrimeFactors.BiquadraticSecondSquare
import PrimeFactors.FactorClueSumPrecision
import PrimeFactors.DyadicGenus
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Norm.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Ordinary ambiguous classes in two quadratic extensions of conductor-16
cyclotomic base fields. The external inputs give the ordinary ambiguous order,
the norm–extension identity on ideal classes for the class-number-one bases,
and a bound on the unit norm index. All threshold deductions are internal. -/
namespace PrimeFactors.CyclotomicGenusResidues

open scoped NumberField
open SelectedSquareClassRank
open private PrimeFactors.BiquadraticSecondSquare.ofReal_sqrt_integral from PrimeFactors.BiquadraticSecondSquare

/-- True selects the full conductor-16 field, false its nonreal cyclic quartic subfield. -/
abbrev Base := Bool

def degree : Base → ℕ
  | true => 8
  | false => 4

noncomputable def zeta : ℂ := Complex.exp (2*Real.pi*Complex.I/(16:ℕ))

theorem primitive : IsPrimitiveRoot zeta 16 := Complex.isPrimitiveRoot_exp 16 (by decide)

private theorem eighth_power : zeta^8 = -1 := by
  have square : (zeta^8)^2=1 := by rw [←pow_mul]; exact primitive.pow_eq_one
  exact (sq_eq_one_iff.mp square).resolve_left (primitive.pow_ne_one_of_pos_of_lt (by decide) (by decide))

private theorem inverse_power : zeta^15=zeta⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [←pow_succ]
  exact primitive.pow_eq_one

noncomputable def generator : Base → ℂ
  | true => zeta
  | false => zeta-zeta^15

private theorem integral_generator (b : Base) : IsIntegral ℚ (generator b) := by
  have h : IsIntegral ℚ zeta := IsIntegral.of_pow (n:=16) (by decide)
    (primitive.pow_eq_one ▸ isIntegral_one)
  cases b with
  | true => exact h
  | false => exact h.sub (h.pow 15)

noncomputable def base (b : Base) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {generator b}

noncomputable def field (b : Base) (n : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {generator b, (Real.sqrt n : ℂ)}

instance (b : Base) : NumberField (base b) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact integral_generator b

instance (b : Base) (n : ℕ) : NumberField (field b n) where
  to_finiteDimensional := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact integral_generator b
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact PrimeFactors.BiquadraticSecondSquare.ofReal_sqrt_integral n

private theorem inclusion (b : Base) (n : ℕ) : base b ≤ field b n :=
  IntermediateField.adjoin.mono _ _ _ (by intro x hx; exact Or.inl (Set.mem_singleton_iff.mp hx))

noncomputable instance (b : Base) (n : ℕ) : Algebra (base b) (field b n) :=
  (IntermediateField.inclusion (inclusion b n)).toRingHom.toAlgebra

/-- Units of the base that are norms of arbitrary nonzero field elements. -/
noncomputable def normUnits (b : Base) (n : ℕ) : Subgroup (𝓞 (base b))ˣ :=
  ((Units.map (Algebra.norm (base b) : field b n →* base b)).range).comap
    (Units.map (algebraMap (𝓞 (base b)) (base b)).toMonoidHom)

noncomputable abbrev classes (b : Base) (n : ℕ) := ClassGroup (𝓞 (field b n))
noncomputable def rank (b : Base) (n : ℕ) := twoRank (classes b n)

/-- The Frobenius at r acts on zeta by its r-th power. The subgroup fixing
the quartic generator is {1,7}; the full field has trivial fixing subgroup. -/
def splits (b : Base) (r : ℕ) : Prop :=
  r%16=1 ∨ (b=false ∧ r%16=7)

noncomputable instance (b : Base) (r : ℕ) : Decidable (splits b r) := inferInstanceAs (Decidable (_ ∨ _))

private theorem powers {i j : ℕ} : zeta^i = zeta^j ↔ i%16=j%16 := by
  have fin : IsOfFinOrder zeta := isOfFinOrder_iff_pow_eq_one.mpr ⟨16,by decide,primitive.pow_eq_one⟩
  simpa only [←primitive.eq_orderOf] using fin.pow_inj_mod (n:=i) (m:=j)

private theorem difference_fixed {u v : ℂ} (hu : u≠0) (hv : v≠0) :
    u-u⁻¹=v-v⁻¹ ↔ u=v ∨ u*v= -1 := by
  have id : (u-u⁻¹-(v-v⁻¹))*(u*v)=(u-v)*(u*v+1) := by field_simp; ring
  constructor
  · intro h
    rw [h,sub_self,zero_mul] at id
    rcases mul_eq_zero.mp id.symm with eq | eq
    · exact Or.inl (sub_eq_zero.mp eq)
    · exact Or.inr (eq_neg_of_add_eq_zero_left eq)
  · intro h
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u-u⁻¹-(v-v⁻¹))*(u*v)=0 from ?_)).resolve_right (mul_ne_zero hu hv)
    rw [id]
    rcases h with rfl | h <;> simp [*]

/-- The cyclotomic Frobenius power fixes the displayed generator exactly
in the indicated residue classes, including the nonreal quartic stabilizer. -/
theorem generator_fixed (b : Base) (r : ℕ) :
    (match b with
    | true => zeta^r
    | false => zeta^r-(zeta^r)^15) = generator b ↔ splits b r := by
  have first : zeta^r=zeta ↔ r%16=1 := by simpa using (powers (i:=r) (j:=1))
  cases b with
  | true => simpa [generator,splits] using first
  | false =>
    have invert : (zeta^r)^15 = (zeta^r)⁻¹ := by
      rw [←pow_mul,Nat.mul_comm,pow_mul,inverse_power,inv_pow]
    simp only [generator,splits,invert,inverse_power,true_and]
    rw [difference_fixed (pow_ne_zero _ (primitive.ne_zero (by decide))) (primitive.ne_zero (by decide)),
      first,←pow_succ,←eighth_power,powers]
    omega

/-- The generator of the quartic base is a root of the stated Eisenstein polynomial. -/
theorem quartic_polynomial :
    (generator false)^4+4*(generator false)^2+2=0 := by
  change (zeta-zeta^15)^4+4*(zeta-zeta^15)^2+2=0
  rw [inverse_power]
  have nz := primitive.ne_zero (by decide)
  field_simp
  linear_combination zeta^2*eighth_power

/-- The residue degree is the order of the coset of Frobenius.
All units modulo sixteen have exponent dividing four. -/
noncomputable def residueDegree (b : Base) (r : ℕ) : ℕ :=
  if splits b r then 1 else if splits b ((r%16)^2) then 2 else 4

private theorem same_degree {p q : ℕ} (b : Base) (one : (p*q)%16=1) :
    residueDegree b p=residueDegree b q ∧
      degree b=residueDegree b p*(degree b/residueDegree b p) ∧
      (splits b p ↔ splits b q) := by
  have t : ∀ b : Base, ∀ a c : Fin 16, (a.val*c.val)%16=1 →
      residueDegree b a.val=residueDegree b c.val ∧
      degree b=residueDegree b a.val*(degree b/residueDegree b a.val) ∧
      (splits b a.val ↔ splits b c.val) := by intro baseChoice; cases baseChoice <;> decide +kernel
  have mod : (p%16*(q%16))%16=1 := (Nat.mul_mod p q 16).symm.trans one
  have h := t b ⟨p%16,Nat.mod_lt _ (by decide)⟩ ⟨q%16,Nat.mod_lt _ (by decide)⟩ mod
  simpa [residueDegree,splits] using h

/-- Finite certificate that the reported degree is the first positive
power acting trivially; none of the first four possibilities is skipped. -/
theorem frobenius_order (b : Base) {p : ℕ} (odd : p%2=1) (k : Fin 5) (hk : 0<k.val) :
    splits b ((p%16)^k.val) ↔ residueDegree b p ∣ k.val := by
  have t : ∀ b : Base, ∀ a : Fin 16, a.val%2=1 → ∀ k : Fin 5, 0<k.val →
      (splits b (a.val^k.val) ↔ residueDegree b a.val ∣ k.val) := by
    intro baseChoice; cases baseChoice <;> decide +kernel
  simpa [residueDegree,splits] using
    t b ⟨p%16,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) k hk

/-- Classical inputs over the two specified fields. The ambiguous formula
counts all fixed ordinary classes. For a class c its product with its conjugate
is the extension of its norm from the class-number-one base. The tame
ramification exponents at the odd squarefree divisors are supplied here;
the square at 2 is a separate checked prerequisite to this specialization. -/
structure AmbiguousData (b : Base) (p q : ℕ) where
  conjugate : classes b (p*q) →* classes b (p*q)
  transferImage : Subgroup (classes b (p*q))
  imageDivides : Nat.card transferImage ∣ NumberField.classNumber (base b)
  normTransfer : ∀ a, a * conjugate a ∈ transferImage
  exponent : ℕ
  normIndex : (normUnits b (p*q)).index = 2^exponent
  unitBound : exponent ≤ degree b/2
  chevalley : 2*(normUnits b (p*q)).index *
      Nat.card (conjugate.eqLocus (MonoidHom.id _)) =
    NumberField.classNumber (base b) * 2^(degree b/residueDegree b p + degree b/residueDegree b q)

structure GenusInput : Prop where
  baseOdd : ∀ b, Odd (NumberField.classNumber (base b))
  ordinary : ∀ b p q, Nat.Prime p → Nat.Prime q → p≠q → p≠2 → q≠2 →
    IsSquare ((p*q : ℕ) : ℤ_[2]) → Nonempty (AmbiguousData b p q)

/-- In any finite abelian group with a conjugation whose norm transfers land
in an odd subgroup, the 2-part of the fixed group has order 2^rank. For ideal
classes the odd subgroup can be the image of the base class group. -/
theorem odd_transfer {G : Type*} [CommGroup G] [Finite G] (σ : G →* G)
    (B : Subgroup G) (odd : Odd (Nat.card B)) (norm : ∀ a, a*σ a∈B) :
    ∃ u : ℕ, Odd u ∧ Nat.card (σ.eqLocus (MonoidHom.id _))=2^(twoRank G)*u := by
  let A := σ.eqLocus (MonoidHom.id _)
  let f := powMonoidHom (α:=G) 2
  let g := f.restrict A
  have fixes : f.ker≤A := by
    intro a ha
    change a^2=1 at ha
    let z : B := ⟨a*σ a,norm a⟩
    have sq : z^2=1 := by
      apply Subtype.ext
      change (a*σ a)^2=1
      rw [mul_pow,←map_pow,ha,map_one,one_mul]
    have cop := odd.coprime_two_left
    have o := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one sq) (orderOf_dvd_natCard (x:=z))
    rw [cop.gcd_eq_one] at o
    have eq := congrArg Subtype.val (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one o))
    change a*σ a=1 at eq
    change σ a=a
    exact mul_left_cancel (eq.trans (by simpa [pow_two] using ha.symm))
  have im : g.range≤B := by
    rintro _ ⟨a,rfl⟩
    have eq : σ a.val=a.val := a.property
    simpa only [g,f,MonoidHom.restrict_apply,powMonoidHom_apply,pow_two,eq] using
      (show a.val*σ a.val∈B from norm a.val)
  have oddRange : Odd (Nat.card g.range) := by
    by_contra bad
    have dvd := Subgroup.card_dvd_of_le im
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr
      ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans dvd))
  have ker : Nat.card g.ker=Nat.card f.ker := by
    dsimp only [g]
    rw [MonoidHom.ker_restrict]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe fixes).toEquiv
  have index : Nat.card f.ker=f.range.index := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    rw [←Subgroup.index_ker f,f.ker.card_mul_index,Subgroup.index_ker,f.range.index_mul_card]
  have pgroup : IsPGroup 2 f.ker := by
    intro a
    exact ⟨1,Subtype.ext (show a.val^2=1 from a.property)⟩
  obtain ⟨k,hk⟩ := pgroup.exists_card_eq
  have rk : twoRank G=k := by
    change Nat.log 2 f.range.index=k
    rw [←index,hk,Nat.log_pow (by decide)]
  refine ⟨Nat.card g.range,oddRange,?_⟩
  change Nat.card A=_
  rw [rk,←hk,←ker,←Subgroup.index_ker g,g.ker.card_mul_index]

/-- For a quadratic extension with odd base class number, taking the 2-adic
valuation in the ordinary ambiguous class formula gives the exact rank. -/
theorem odd_base_rank {G : Type*} [CommGroup G] [Finite G] (σ : G →* G)
    (B : Subgroup G) {h e t : ℕ} (odd : Odd h) (imageSize : Nat.card B ∣ h)
    (transfer : ∀ a, a*σ a ∈ B)
    (chevalley : 2*2^e*Nat.card (σ.eqLocus (MonoidHom.id _)) = h*2^t) :
    twoRank G+e+1=t := by
  have oddImage : Odd (Nat.card B) := by
    by_contra bad
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr
      ((even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp bad)).trans imageSize))
  obtain ⟨u,hu,count⟩ := odd_transfer σ B oddImage transfer
  have order : 2^(twoRank G+e+1)*u=2^t*h := by
    rw [count] at chevalley
    simpa only [pow_add,pow_one,mul_assoc,mul_comm,mul_left_comm] using chevalley
  have val (k j : ℕ) (hj : Odd j) : padicValNat 2 (2^k*j)=k := by
    have nz : j≠0 := by obtain ⟨a,ha⟩ := hj; omega
    have nd : ¬2∣j := by obtain ⟨a,ha⟩ := hj; omega
    rw [padicValNat.mul (by positivity) nz,padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd nd,add_zero]
  have eq := congrArg (padicValNat 2) order
  simpa only [val _ _ hu,val _ _ odd] using eq

theorem rank_count {b : Base} {p q : ℕ} (data : AmbiguousData b p q)
    (odd : Odd (NumberField.classNumber (base b))) :
    rank b (p*q) + data.exponent + 1 = degree b/residueDegree b p + degree b/residueDegree b q := by
  apply odd_base_rank data.conjugate data.transferImage odd data.imageDivides data.normTransfer
  simpa only [data.normIndex] using data.chevalley

/-- For a totally imaginary even-degree base, inverse Frobenius cosets have
the same order f, hence g=d/f ramified primes above each of p and q.
The bound e≤d/2 alone separates complete splitting from every other order. -/
theorem degree_threshold {d f g r e : ℕ} (hd : 2≤d) (hf : 0<f)
    (places : d=f*g) (units : e≤d/2) (formula : r+e+1=2*g) :
    (d≤r ↔ f=1) ∧ (f=1 → 2*d-1-d/2≤r ∧ r≤2*d-1) := by
  constructor
  · constructor
    · intro h
      by_contra nf
      have lower := Nat.mul_le_mul_right g (by omega : 2≤f)
      omega
    · rintro rfl
      simp only [one_mul] at places
      omega
  · rintro rfl
    simp only [one_mul] at places
    omega

/-- A rank at least the base degree detects complete splitting of both primes. -/
theorem detects (input : GenusInput) (b : Base) {p q : ℕ} (pp : p.Prime)
    (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%16=1) :
    degree b≤rank b (p*q) ↔ splits b p ∧ splits b q := by
  obtain ⟨data⟩ := input.ordinary b p q pp qp ne po qo
    (BiquadraticSecondSquare.dyadic_square (by omega))
  obtain ⟨same,places,both⟩ := same_degree b one
  have h := rank_count data (input.baseOdd b)
  rw [←same,←Nat.two_mul] at h
  have test := degree_threshold (d:=degree b) (by cases b <;> decide)
    (f:=residueDegree b p) (by unfold residueDegree; split_ifs <;> decide)
    places data.unitBound h
  rw [test.1]
  by_cases sp : splits b p
  · simp [residueDegree,sp,both.mp sp]
  · simp [residueDegree,sp]; split_ifs <;> decide

/-- Complete splitting gives rank 11 through 15 in the full base and
5 through 7 in the quartic base. Failing to split gives rank ≤7 or ≤3. -/
theorem rank_bands (input : GenusInput) (b : Base) {p q : ℕ} (pp : p.Prime)
    (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%16=1) :
    (splits b p → 2*degree b-1-degree b/2 ≤ rank b (p*q) ∧ rank b (p*q) ≤ 2*degree b-1) ∧
    (¬splits b p → rank b (p*q) < degree b) := by
  obtain ⟨data⟩ := input.ordinary b p q pp qp ne po qo
    (BiquadraticSecondSquare.dyadic_square (by omega))
  obtain ⟨same,_,both⟩ := same_degree b one
  have h := rank_count data (input.baseOdd b)
  rw [←same] at h
  constructor
  · intro sp
    simp only [residueDegree,sp,if_true,Nat.div_one] at h
    have := data.unitBound
    omega
  · exact fun no => lt_of_not_ge fun ge => no ((detects input b pp qp ne po qo one).mp ge).1

/-- The earlier mod-8 reading selects which of the two product-defined fields
to use. On the equal-lift branches its threshold then selects a residue modulo 16. -/
noncomputable def representative (n a8 : ℕ) : ℕ :=
  if a8=1 then (if 8≤rank true n then 1 else 9)
  else (if 4≤rank false n then 7 else 15)

theorem representative_correct (input : GenusInput) {p q : ℕ} (pp : p.Prime)
    (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%16=1)
    (branch : p%8=1 ∨ p%8=7) :
    p%16=representative (p*q) (p%8) ∧ q%16=representative (p*q) (p%8) := by
  have small : ∀ a c : Fin 16, (a.val*c.val)%16=1 →
      (a.val%8=1 ∨ a.val%8=7) → a.val=c.val := by decide +kernel
  have same := small ⟨p%16,Nat.mod_lt _ (by decide)⟩ ⟨q%16,Nat.mod_lt _ (by decide)⟩
    ((Nat.mul_mod p q 16).symm.trans one) (by simpa using branch)
  change p%16=q%16 at same
  have full := detects input true pp qp ne po qo one
  have quart := detects input false pp qp ne po qo one
  simp [degree,splits,←same] at full quart
  obtain h | h := branch
  · simp only [representative,h,if_pos rfl,←same,and_self]
    split_ifs with hi <;> have := full <;> omega
  · simp only [representative,h,show ¬ (7:ℕ)=1 by decide,if_false,←same,and_self]
    split_ifs with hi <;> have := quart <;> omega

/-- The exceptional inverse pairs give 128. For a common residue the modulus
is 256 or 512, determined by a further product bit. -/
def precision (n a : ℕ) := if a=3 ∨ a=5 then 128 else if n%32=(a^2+16*a)%32 then 512 else 256

private theorem greatest_sixteen {n a : ℕ} (one : n%16=1)
    (choices : a=1 ∨ a=3 ∨ a=5 ∨ a=7 ∨ a=9 ∨ a=15) :
    FactorClueSumPrecision.greatest n a 16 = precision n a := by
  have period : FactorClueSumPrecision.greatest n a 16 =
      FactorClueSumPrecision.greatest (n%32) a 16 := by
    change Int.gcd (16*((a:ℤ)^2-n+a*16)) 512 = Int.gcd (16*((a:ℤ)^2-↑(n%32)+a*16)) 512
    apply FactorClueSumPrecision.gcd_of_congruent
    change (16*((a:ℤ)^2-n+a*16))%512 = (16*((a:ℤ)^2-↑(n%32)+a*16))%512
    omega
  have tab : ∀ a n : Fin 32, n.val%16=1 →
      (a.val=1 ∨ a.val=3 ∨ a.val=5 ∨ a.val=7 ∨ a.val=9 ∨ a.val=15) →
      FactorClueSumPrecision.greatest n.val a.val 16 = precision n.val a.val := by decide +kernel
  have small : a<32 := by omega
  rw [period]
  exact (tab ⟨a,small⟩ ⟨n%32,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega) choices).trans (by simp [precision])

/-- The rank reading fixes eight or nine low sum bits. The odd scalar a has
a unique inverse modulo the selected power of two. -/
theorem sum_reading (input : GenusInput) {p q : ℕ} (pp : p.Prime)
    (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) (one : (p*q)%16=1)
    (branch : p%8=1 ∨ p%8=7) :
    let a := representative (p*q) (p%8)
    let m := precision (p*q) a
    a.Coprime m ∧ (a:ZMod m)*((p:ZMod m)+q)=(a:ZMod m)^2+(p*q:ℕ) := by
  let a := representative (p*q) (p%8)
  have hit : p%16=a := (representative_correct input pp qp ne po qo one branch).1
  have options : a=1 ∨ a=7 ∨ a=9 ∨ a=15 := by dsimp [a,representative]; split_ifs <;> simp
  have cop : a.Coprime 16 := by rcases options with h|h|h|h <;> rw [h] <;> decide
  have val := FactorClueSumPrecision.factor_sum (q:=q) rfl cop
    ⟨p/16,hit ▸ (Nat.mod_add_div p 16).symm⟩
  have inv := (FactorClueSumPrecision.at_greatest (N:=p*q) cop).2
  rw [greatest_sixteen one (by omega)] at val inv
  exact ⟨inv,val⟩

/-- The earlier Gaussian and imaginary biquadratic ranks select the common
residue mod 8 using only product-defined fields. -/
noncomputable def observedEight (n : ℕ) : ℕ :=
  let first := fieldTwoRank n
  DyadicSquareDecisionReadout.representative n (decide (2≤first))
    (decide (first=BiquadraticSecondSquare.rank true n))

/-- For common residues 1 and 7 use one higher rank. For 3 and 5 the
pair {3,11} or {5,13} already contains the indicated representative. -/
noncomputable def observedSixteen (n : ℕ) : ℕ :=
  let a := observedEight n
  if a=1 ∨ a=7 then representative n a else a

private theorem observed_eight (gaussian : GenusRankInput)
    (other : BiquadraticSecondSquare.ImaginaryGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%16=1) : observedEight (p*q)=p%8 := by
  have eq : p%8=q%8 := DyadicGenus.same_residue (by omega : (p*q)%8=1)
  obtain h | h := DyadicSquareDecisionReadout.selected_classes pp qp ne po qo
    (BiquadraticSecondSquare.answers_from_ranks gaussian other pp qp ne po qo)
  · exact h.1
  · exact h.1.trans eq.symm

theorem product_reading (input : GenusInput) (gaussian : GenusRankInput)
    (other : BiquadraticSecondSquare.ImaginaryGenusInput)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    (one : (p*q)%16=1) :
    let a := observedSixteen (p*q)
    let m := precision (p*q) a
    (p%16=a ∨ q%16=a) ∧ a.Coprime m ∧
    (a:ZMod m)*((p:ZMod m)+q)=(a:ZMod m)^2+(p*q:ℕ) := by
  dsimp only
  have obs := observed_eight gaussian other pp qp ne po qo one
  by_cases common : p%8=1 ∨ p%8=7
  · have rep : observedSixteen (p*q)=representative (p*q) (p%8) := by simp [observedSixteen,obs,common]
    rw [rep]
    exact ⟨Or.inl (representative_correct input pp qp ne po qo one common).1,
      sum_reading input pp qp ne po qo one common⟩
  · have rep : observedSixteen (p*q)=p%8 := by simp [observedSixteen,obs,common]
    rw [rep]
    have row : ∀ x y : Fin 16, (x.val*y.val)%16=1 → ¬(x.val%8=1 ∨ x.val%8=7) →
        (x.val=x.val%8 ∨ y.val=x.val%8) ∧ (x.val%8=3 ∨ x.val%8=5) := by decide +kernel
    have ⟨hit,choice⟩ := row ⟨p%16,Nat.mod_lt _ (by decide)⟩ ⟨q%16,Nat.mod_lt _ (by decide)⟩
      ((Nat.mul_mod p q 16).symm.trans one) (by simpa using common)
    simp only [Nat.mod_mod_of_dvd _ (by decide : 8∣16)] at hit choice
    have cop : (p%8).Coprime 16 := by rcases choice with a|a <;> rw [a] <;> decide
    have ident := greatest_sixteen (a:=p%8) one (by omega)
    have inv := (FactorClueSumPrecision.at_greatest (N:=p*q) cop).2
    rw [ident] at inv
    refine ⟨hit,inv,?_⟩
    rcases hit with h | h
    · have val := FactorClueSumPrecision.factor_sum (q:=q) rfl cop
        ⟨p/16,h ▸ (Nat.mod_add_div p 16).symm⟩
      rwa [ident] at val
    · have val := FactorClueSumPrecision.factor_sum (N:=p*q) (p:=q) (q:=p) (Nat.mul_comm ..) cop
        ⟨q/16,h ▸ (Nat.mod_add_div q 16).symm⟩
      rw [ident] at val
      simpa only [add_comm (q:ZMod (precision (p*q) (p%8))) (p:ZMod (precision (p*q) (p%8)))] using val

end PrimeFactors.CyclotomicGenusResidues
