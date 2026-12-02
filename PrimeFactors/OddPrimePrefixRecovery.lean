import PrimeFactors.OddPrefixShiftKernel

/-! # Two factor endings from rational parities at an odd prime denominator -/

namespace PrimeFactors.OddPrimePrefixRecovery

open OddPrefixShiftKernel JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- A fixed product at an odd prime modulus resolves both exceptional constant
families, by the two roots of a square in the residue field. -/
theorem units {l : ℕ} [Fact l.Prime] (odd : Odd l) (a b c e : (ZMod l)ˣ)
    (product : a*b=c*e) (same : ∀j,column a j+column b j=column c j+column e j) :
    Equivalent a b c e := by
  rcases classify (Fact.out : l.Prime).one_lt odd a b c e same with main|⟨ab,ce⟩|⟨ab,ce⟩
  · exact main
  · subst b; subst e
    have roots:=Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using product)
    rcases roots with p|p
    · exact Or.inl ⟨p,p⟩
    · exact Or.inr (Or.inr (Or.inl ⟨p,p⟩))
  · rw [ab,ce,neg_mul,neg_mul,neg_inj] at product
    have roots:=Units.sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using product)
    rcases roots with p|p
    · exact Or.inl ⟨ab.trans ((congrArg Neg.neg p).trans ce.symm),p⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [ab,p,ce],p⟩))

private theorem odd_cast {a : ℕ} (h : Odd a) : (a:Bit)=1 :=
  (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp h)

/-- The residual parity column equals the floor bit plus the publicly known
site parity for an odd representative. The two site contributions cancel. -/
theorem floor_column {l a : ℕ} [NeZero l] (lo : Odd l) (ao : Odd a) (cop : a.Coprime l) (j : ℕ) :
    column (ZMod.unitOfCoprime a cop) (j:ZMod l) + ((j*a/l:ℕ):Bit)=(j:Bit) := by
  have eq:=congrArg (Nat.cast : ℕ→Bit) (Nat.mod_add_div (j*a) l)
  simp only [Nat.cast_add,Nat.cast_mul,odd_cast lo,odd_cast ao,one_mul,mul_one] at eq
  simpa only [column,ZMod.coe_unitOfCoprime,←Nat.cast_mul,ZMod.val_natCast] using eq

private theorem zero_site {l : ℕ} [NeZero l] (a : (ZMod l)ˣ) : column a 0=0 := by simp [column]

private theorem opposite {l : ℕ} [NeZero l] (odd : Odd l) (a : (ZMod l)ˣ) {j : ZMod l} (nz : j≠0) :
    column a (-j)=1+column a j := by
  haveI : NeZero (j*a.val) := ⟨fun h=>nz (by
    have e:=congrArg (·*(a⁻¹:(ZMod l)ˣ).val) h
    simpa only [mul_assoc,Units.mul_inv,mul_one,zero_mul] using e)⟩
  rw [column,column,neg_mul,ZMod.val_neg_of_ne_zero,Nat.cast_sub (j*a.val).val_lt.le,odd_cast odd,CharTwo.sub_eq_add]

/-- Reflection of the multiplier site means that only the positive first
half of the grid is needed to compare complete two-column profiles. -/
theorem complete {l : ℕ} [NeZero l] (odd : Odd l) (a b c e : (ZMod l)ˣ)
    (low : ∀j : ℕ, 0<j → j≤l/2 →
      column a (j:ZMod l)+column b (j:ZMod l)=column c (j:ZMod l)+column e (j:ZMod l)) :
    ∀j : ZMod l,column a j+column b j=column c j+column e j := by
  intro j
  by_cases zero : j=0
  · simp only [zero,zero_site]
  have pos : 0<j.val := Nat.pos_of_ne_zero (fun h=>zero ((ZMod.val_eq_zero j).mp h))
  by_cases lower : j.val≤l/2
  · simpa only [ZMod.natCast_zmod_val] using low j.val pos lower
  · haveI : NeZero j := ⟨zero⟩
    have idx := ZMod.val_neg_of_ne_zero j
    have lower' : (-j).val≤l/2 := by rw [idx]; omega
    have jp := j.val_lt
    have pos' : 0<(-j).val := by omega
    have h:=low (-j).val pos' lower'
    simp only [ZMod.natCast_zmod_val,opposite odd _ zero] at h
    linear_combination h

private theorem promote {l p a : ℕ} (odd : Odd l) (po : Odd p) (ao : Odd a)
    (h : (p:ZMod l)=(a:ZMod l)) : (p:ZMod (l*2))=(a:ZMod (l*2)) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  apply (Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_right).mp
  exact ⟨(ZMod.natCast_eq_natCast_iff ..).mp h,(Nat.odd_iff.mp po).trans (Nat.odd_iff.mp ao).symm⟩

private theorem promote_neg {l p a : ℕ} (odd : Odd l) (po : Odd p) (ao : Odd a)
    (h : (p:ZMod l) = -(a:ZMod l)) : (p:ZMod (l*2)) = -(a:ZMod (l*2)) := by
  apply eq_neg_of_add_eq_zero_left
  rw [←Nat.cast_add,ZMod.natCast_zmod_eq_zero_iff_dvd]
  apply odd.coprime_two_right.mul_dvd_of_dvd_of_dvd
  · apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
    rw [Nat.cast_add,h,neg_add_cancel]
  · exact (po.add_odd ao).two_dvd

/-- Once the product residue modulo 2l is supplied, all inclusive Jacobi
parities through the first half of the l-grid distinguish all pairs up to
unordered simultaneous sign. Equal factor residues are included. -/
theorem measured {l p q a b : ℕ} [Fact l.Prime] (lo : Odd l) (pp : p.Prime) (qp : q.Prime)
    (ap : a.Prime) (bp : b.Prime) (pq : p≠q) (ab : a≠b)
    (po : Odd p) (qo : Odd q) (ao : Odd a) (bo : Odd b)
    (pc : p.Coprime l) (qc : q.Coprime l) (ac : a.Coprime l) (bc : b.Coprime l)
    (prod : p*q ≡ a*b [MOD l*2])
    (readings : ∀ j : ℕ, 0<j → j≤l/2 →
      (characterSum (p*q) (j*(p*q)/l):Bit)=(characterSum (a*b) (j*(a*b)/l):Bit)) :
    Equivalent (p:ZMod (l*2)) (q:ZMod (l*2)) (a:ZMod (l*2)) (b:ZMod (l*2)) := by
  let P:=ZMod.unitOfCoprime p pc
  let Q:=ZMod.unitOfCoprime q qc
  let A:=ZMod.unitOfCoprime a ac
  let B:=ZMod.unitOfCoprime b bc
  have sameProduct : P*Q=A*B := by
    apply Units.ext
    simp only [Units.val_mul,P,Q,A,B,ZMod.coe_unitOfCoprime,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (prod.of_dvd (dvd_mul_right l 2))
  have raw (j : ℕ) (jp : 0<j) (row : j≤l/2) : column P (j:ZMod l)+column Q (j:ZMod l)=
      column A (j:ZMod l)+column B (j:ZMod l) := by
    have h:=readings j jp row
    rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
      FiniteRationalPrefixAmbiguity.raw_four_floors ap bp ab,
      PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j] at h
    dsimp only [P,Q,A,B]
    linear_combination h + floor_column lo po pc j + floor_column lo qo qc j -
      floor_column lo ao ac j - floor_column lo bo bc j
  have main:=units lo P Q A B sameProduct (complete lo P Q A B raw)
  have unpack {x y : ℕ} {xc : x.Coprime l} {yc : y.Coprime l} (xo : Odd x) (yo : Odd y)
      (e : ZMod.unitOfCoprime x xc=ZMod.unitOfCoprime y yc) := promote lo xo yo
    (by simpa only [ZMod.coe_unitOfCoprime] using congrArg Units.val e)
  have unpackN {x y : ℕ} {xc : x.Coprime l} {yc : y.Coprime l} (xo : Odd x) (yo : Odd y)
      (e : ZMod.unitOfCoprime x xc= -ZMod.unitOfCoprime y yc) := promote_neg lo xo yo
    (by simpa only [ZMod.coe_unitOfCoprime,Units.val_neg] using congrArg Units.val e)
  rcases main with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨unpack po ao x,unpack qo bo y⟩
  · exact Or.inr (Or.inl ⟨unpack po bo x,unpack qo ao y⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨unpackN po ao x,unpackN qo bo y⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨unpackN po bo x,unpackN qo ao y⟩))

/-- The five actual readings for 377 use inclusive endpoints 34, 68, 102,
137 and 171. The associated ending class is (7,13) or (9,15) modulo 22. -/
theorem example_377 : 13*29=377 ∧ 377%22=3 ∧
    ∀i : Fin 5, (characterSum 377 ((i.val+1)*377/11):Bit)=([1,1,0,1,1] : List Bit)[i] := by
  refine ⟨by decide,by decide,?_⟩
  intro i
  have eq:=FiniteRationalPrefixAmbiguity.raw_four_floors (by decide : Nat.Prime 13)
    (by decide : Nat.Prime 29) (by decide : (13:ℕ)≠29) (i.val+1) 11
  change (characterSum 377 ((i.val+1)*377/11):Bit)=_ at eq
  rw [eq]
  fin_cases i <;> decide

end PrimeFactors.OddPrimePrefixRecovery
