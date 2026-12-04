import PrimeFactors.SignedCrossedDigitGroups
import PrimeFactors.SignedDigitSubsetMask
import PrimeFactors.SignedMaskEncoding
import Mathlib.Data.Int.Sqrt

/-! Two disjoint groups of signed binary digits can reveal the cross terms
of an integer product. Their quadratic roots are the other two partial
products. Adding one observed group to each root gives two gcd tests. -/
namespace PrimeFactors.SignedBandQuadratic

open SignedBinaryWeight
open private PrimeFactors.SignedCrossedDigitGroups.Gap from PrimeFactors.SignedCrossedDigitGroups
open private PrimeFactors.SignedCrossedDigitGroups.normalized_perm from PrimeFactors.SignedCrossedDigitGroups

def discriminant (N S T : ℤ) := (N-S-T)^2 - 4*S*T

def high (N S T : ℤ) := (N-S-T + Int.sqrt (discriminant N S T))/2

def low (N S T : ℤ) := (N-S-T - Int.sqrt (discriminant N S T))/2

noncomputable def readouts (N : ℕ) (S T : ℤ) : Finset ℕ :=
  {N.gcd (high N S T + S).natAbs, N.gcd (low N S T + S).natAbs}

private theorem square_mod_two (x : ℤ) : x^2%2=x%2 := by
  rw [pow_two,Int.mul_emod]
  rcases Int.emod_two_eq_zero_or_one x with h|h <;> rw [h] <;> decide

/-- A square discriminant has the same parity as the square of the root
sum, so both signed integer halvings are exact. -/
theorem square_halves {N S T : ℤ} (square : (Int.sqrt (discriminant N S T))^2=discriminant N S T) :
    2*high N S T=N-S-T+Int.sqrt (discriminant N S T) ∧
    2*low N S T=N-S-T-Int.sqrt (discriminant N S T) := by
  let R := N-S-T
  let w := Int.sqrt (discriminant N S T)
  have eq : w^2=R^2-4*(S*T) := by simpa only [w,R,discriminant,mul_assoc] using square
  have parity : w%2=R%2 := by rw [←square_mod_two w,←square_mod_two R]; omega
  change 2*((R+w)/2)=R+w ∧ 2*((R-w)/2)=R-w
  omega

theorem square_sum {N S T : ℤ} (square : (Int.sqrt (discriminant N S T))^2=discriminant N S T) :
    high N S T + low N S T=N-S-T := by
  obtain ⟨plus,minus⟩ := square_halves square
  omega

/-- Any square hit, whether or not a hidden source decomposition is known,
gives two signed indices whose product is exactly N times the first group. -/
theorem square_shifted_product {N S T : ℤ} (square : (Int.sqrt (discriminant N S T))^2=discriminant N S T) :
    (high N S T+S)*(low N S T+S)=N*S := by
  obtain ⟨plus,minus⟩ := square_halves square
  have doubled := congrArg₂ (·*·) plus minus
  have total := square_sum square
  have root : (Int.sqrt (discriminant N S T))^2=(N-S-T)^2-4*S*T := square
  have four : 4*((high N S T+S)*(low N S T+S))=4*(N*S) := by
    linear_combination doubled - root + 4*S*total
  omega

/-- The two other partial products can be signed, zero, equal, or in either order. -/
theorem source_roots (A a B b : ℤ) :
    let N := (A+a)*(B+b)
    let S := a*B
    let T := b*A
    discriminant N S T=(A*B-a*b)^2 ∧
    high N S T=max (A*B) (a*b) ∧ low N S T=min (A*B) (a*b) := by
  dsimp only
  have rest : (A+a)*(B+b)-a*B-b*A=A*B+a*b := by ring
  have sq : discriminant ((A+a)*(B+b)) (a*B) (b*A)=(A*B-a*b)^2 := by
    unfold discriminant
    ring
  refine ⟨sq,?_⟩
  simp only [high,low,rest,sq,pow_two,Int.sqrt_eq,Int.natCast_natAbs]
  rcases le_total (a*b) (A*B) with le|le
  · rw [abs_of_nonneg (sub_nonneg.mpr le),max_eq_left le,min_eq_right le]
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr le),max_eq_right le,min_eq_left le]
    omega

/-- Without primality assumptions, these are the two gcd values including
their saturation multipliers. Both roots only need to be shifted by S. -/
theorem gcd_table {p q : ℕ} {A a B b : ℤ} (P : (p:ℤ)=A+a) (Q : (q:ℤ)=B+b) :
    readouts (p*q) (a*B) (b*A)={p*Nat.gcd q B.natAbs, q*Nat.gcd p a.natAbs} := by
  have roots := (source_roots A a B b).2
  have N : ((p*q:ℕ):ℤ)=(A+a)*(B+b) := by rw [Nat.cast_mul,P,Q]
  have first : (p*q).gcd (A*B+a*B).natAbs=p*q.gcd B.natAbs := by
    rw [show A*B+a*B=(p:ℤ)*B by rw [P]; ring,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
  have second : (p*q).gcd (a*b+a*B).natAbs=q*p.gcd a.natAbs := by
    rw [show a*b+a*B=(q:ℤ)*a by rw [Q]; ring,Int.natAbs_mul,Int.natAbs_natCast,
      Nat.mul_comm p q,Nat.gcd_mul_left]
  rw [readouts,N,roots.1,roots.2]
  rcases le_total (a*b) (A*B) with le|le
  · rw [max_eq_left le,min_eq_right le,first,second]
  · rw [max_eq_right le,min_eq_left le,first,second,Finset.pair_comm]

/-- At least one of the two prime factors is read if the opposite prime
does not divide its corresponding multiplier. -/
theorem splits {p q : ℕ} {A a B b : ℤ} (hp : p.Prime) (hq : q.Prime)
    (P : (p:ℤ)=A+a) (Q : (q:ℤ)=B+b)
    (notBoth : ¬(q:ℤ)∣B ∨ ¬(p:ℤ)∣a) :
    p∈readouts (p*q) (a*B) (b*A) ∨ q∈readouts (p*q) (a*B) (b*A) := by
  rw [gcd_table P Q]
  rcases notBoth with h|h
  · have no : ¬ q∣B.natAbs := fun dv => h (Int.natAbs_dvd_natAbs.mp (by simpa using dv))
    simp [(hq.coprime_iff_not_dvd.mpr no).gcd_eq_one]
  · have no : ¬ p∣a.natAbs := fun dv => h (Int.natAbs_dvd_natAbs.mp (by simpa using dv))
    simp [(hp.coprime_iff_not_dvd.mpr no).gcd_eq_one]

/-- One observed group containing some, but not all, digits supplies the
nondivisibility needed for recovery from genuine cross terms. -/
theorem split_of_proper_group {p q : ℕ} {A a B b : ℤ} (hp : p.Prime) (hq : q.Prime)
    (P : (p:ℤ)=A+a) (Q : (q:ℤ)=B+b) (keep : ℕ → Bool)
    (read : SignedMaskEncoding.selected keep (p*q)=a*B)
    (on : ∃ x∈target (p*q), keep x.1=true) (off : ∃ x∈target (p*q), keep x.1=false) :
    p∈readouts (p*q) (a*B) (b*A) ∨ q∈readouts (p*q) (a*B) (b*A) := by
  apply splits hp hq P Q
  by_contra! h
  have dv : ((p*q:ℕ):ℤ)∣a*B := by
    rw [Nat.cast_mul]
    exact mul_dvd_mul h.2 h.1
  rw [←read] at dv
  rcases (SignedDigitSubsetMask.subset_divides (Nat.mul_pos hp.pos hq.pos)
    (fun x => keep x.1)).mp dv with none|all
  · obtain ⟨x,hx,yes⟩ := on
    exact Bool.noConfusion (yes.symm.trans (none x hx))
  · obtain ⟨x,hx,no⟩ := off
    exact Bool.noConfusion ((all x hx).symm.trans no)

/-- A signed, independently normalized word and its permitted exponent positions. -/
structure BandWord (band : ℕ → Bool) (z : ℤ) (xs : List Digit) : Prop where
  represents : value xs=z
  ordered : xs.Pairwise (fun i j => i.1+2≤j.1)
  inside : ∀ i∈xs, band i.1=true

def Apart (f g : ℕ → Bool) : Prop :=
  ∀ (i j : ℕ), f i = true → g j = true → i + 2 ≤ j ∨ j + 2 ≤ i

private theorem misses {f g : ℕ → Bool} (gap : Apart f g) {x : ℕ}
    (inside : f x=true) : g x=false := by
  cases h : g x
  · rfl
  · have := gap x x inside h
    omega

/-- The three input words and their exponent bands can be checked separately.
Their sorted union is the canonical public word. Each of the two specified
masks therefore reads its source cross term even in the presence of carries
inside any one independently normalized word. -/
theorem normalized_bands {N : ℕ} {R S T : ℤ} {fr fs ft : ℕ → Bool}
    {xs ys zs : List Digit} (reg : BandWord fr R xs) (left : BandWord fs S ys)
    (right : BandWord ft T zs) (rs : Apart fr fs) (rt : Apart fr ft) (st : Apart fs ft)
    (total : R+S+T=N) :
    SignedMaskEncoding.selected fs N=S ∧ SignedMaskEncoding.selected ft N=T := by
  let raw := xs++(ys++zs)
  have gaps : raw.Pairwise PrimeFactors.SignedCrossedDigitGroups.Gap := by
    apply List.pairwise_append.mpr
    refine ⟨reg.ordered.imp (fun h => Or.inl h),?_,?_⟩
    · exact List.pairwise_append.mpr ⟨left.ordered.imp (fun h => Or.inl h),
        right.ordered.imp (fun h => Or.inl h),
        fun i hi j hj => st i.1 j.1 (left.inside _ hi) (right.inside _ hj)⟩
    · intro i hi j hj
      rcases List.mem_append.mp hj with h|h
      · exact rs i.1 j.1 (reg.inside _ hi) (left.inside _ h)
      · exact rt i.1 j.1 (reg.inside _ hi) (right.inside _ h)
  have add (l m : List Digit) : value (l++m)=value l+value m := by simp [value]
  have perm := PrimeFactors.SignedCrossedDigitGroups.normalized_perm raw
    (by simpa only [raw,add,reg.represents,left.represents,right.represents,←add_assoc] using total) gaps
  have keep_r_s : xs.filter (fun x => fs x.1)=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx; simp [misses rs (reg.inside x hx)])
  have keep_r_t : xs.filter (fun x => ft x.1)=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx; simp [misses rt (reg.inside x hx)])
  have keep_s_t : ys.filter (fun x => ft x.1)=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx; simp [misses st (left.inside x hx)])
  have keep_t_s : zs.filter (fun x => fs x.1)=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx selected
    have := misses st selected
    simp [right.inside x hx] at this)
  have own_s := List.filter_eq_self.mpr left.inside
  have own_t := List.filter_eq_self.mpr right.inside
  have maskValue (f : ℕ → Bool) : SignedMaskEncoding.selected f N=value (raw.filter (fun x => f x.1)) :=
    ((perm.filter _).map term).sum_eq
  exact ⟨by simpa [raw,List.filter_append,keep_r_s,keep_t_s,own_s,left.represents] using maskValue fs,
    by simpa [raw,List.filter_append,keep_r_t,keep_s_t,own_t,right.represents] using maskValue ft⟩

/-- A source-level sufficient condition stated entirely on the independently
normalized partial products. The resulting gcds are obtained from the two
observations on the public product. -/
theorem source_band_table {p q : ℕ} {A a B b : ℤ} (P : (p:ℤ)=A+a) (Q : (q:ℤ)=B+b)
    {fr fs ft : ℕ → Bool} {xs ys zs : List Digit}
    (reg : BandWord fr (A*B+a*b) xs) (left : BandWord fs (a*B) ys) (right : BandWord ft (b*A) zs)
    (rs : Apart fr fs) (rt : Apart fr ft) (st : Apart fs ft) :
    readouts (p*q) (SignedMaskEncoding.selected fs (p*q)) (SignedMaskEncoding.selected ft (p*q))=
      {p*Nat.gcd q B.natAbs, q*Nat.gcd p a.natAbs} := by
  have total : A*B+a*b+a*B+b*A=((p*q:ℕ):ℤ) := by rw [Nat.cast_mul,P,Q]; ring
  obtain ⟨first,second⟩ := normalized_bands reg left right rs rt st total
  rw [first,second,gcd_table P Q]

private theorem occupied {N : ℕ} {f : ℕ → Bool} (live : SignedMaskEncoding.selected f N≠0) :
    ∃ x∈target N, f x.1=true := by
  by_contra! empty
  have nil : (target N).filter (fun x => f x.1)=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx; simp [empty x hx])
  exact live (by simp [SignedMaskEncoding.selected,nil,value])

/-- Two nonzero cross groups from separated source bands guarantee a prime
readout. The factor and the partner multiplier can have arbitrary signs
in their decompositions. -/
theorem source_band_split {p q : ℕ} {A a B b : ℤ} (hp : p.Prime) (hq : q.Prime)
    (P : (p:ℤ)=A+a) (Q : (q:ℤ)=B+b) {fr fs ft : ℕ → Bool} {xs ys zs : List Digit}
    (reg : BandWord fr (A*B+a*b) xs) (left : BandWord fs (a*B) ys) (right : BandWord ft (b*A) zs)
    (rs : Apart fr fs) (rt : Apart fr ft) (st : Apart fs ft) (nzS : a*B≠0) (nzT : b*A≠0) :
    let outputs := readouts (p*q) (SignedMaskEncoding.selected fs (p*q)) (SignedMaskEncoding.selected ft (p*q))
    p∈outputs ∨ q∈outputs := by
  have total : A*B+a*b+a*B+b*A=((p*q:ℕ):ℤ) := by rw [Nat.cast_mul,P,Q]; ring
  obtain ⟨first,second⟩ := normalized_bands reg left right rs rt st total
  dsimp only
  rw [first,second]
  obtain ⟨x,hx,xt⟩ := occupied (second ▸ nzT : SignedMaskEncoding.selected ft (p*q)≠0)
  apply split_of_proper_group hp hq P Q fs first (occupied (first ▸ nzS))
  refine ⟨x,hx,?_⟩
  cases h : fs x.1
  · rfl
  · have := misses st h
    simp [xt] at this

/-- Arbitrary guessed integers with a square discriminant can give only the
trivial gcds. These two integers are not assumed to be signed-digit groups. -/
theorem arbitrary_square_control :
    discriminant 35 6 (-32)=67^2 ∧ high 35 6 (-32)=64 ∧ low 35 6 (-32)= -3 ∧
      Nat.gcd 35 ((64:ℤ)+6).natAbs=35 ∧ Nat.gcd 35 ((-3:ℤ)+6).natAbs=1 := by
  have d : discriminant 35 6 (-32)=67*67 := by decide
  have sq : Int.sqrt (discriminant 35 6 (-32))=67 := by rw [d,Int.sqrt_eq]; decide
  have hi : high 35 6 (-32)=64 := by rw [high,sq]; decide
  have lo : low 35 6 (-32)= -3 := by rw [low,sq]; decide
  exact ⟨by simpa only [pow_two] using d,hi,lo,by decide,by decide⟩

end PrimeFactors.SignedBandQuadratic
