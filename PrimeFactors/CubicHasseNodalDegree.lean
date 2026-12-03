import PrimeFactors.CubicHasseDegreeGap
import PrimeFactors.CubicHasseGeneralPeak

/-! Exact local degree and consecutive-difference order of the singular
cubic X²(X+1). Every slot permitted by the binomial carry survives. -/
noncomputable section
namespace PrimeFactors.CubicHasseNodalDegree
open Polynomial CubicHasseCoefficient CubicHasseDegreeGap CubicHasseSeparation
open scoped Polynomial
open private product_half choose_unit from PrimeFactors.TranslatedHasse
open private carry_test from PrimeFactors.CubicHasseUnitTwistDegree

def model (R : Type*) [CommRing R] : R[X] := X^2*(X+1)

theorem power_coeff {R : Type*} [CommRing R] (h j : ℕ) :
    (model R ^ h).coeff (j+2*h) = (h.choose j : R) := by
  rw [model,mul_pow,←pow_mul,coeff_X_pow_mul,coeff_X_add_one_pow]

theorem own {R : Type*} [CommRing R] (h : ℕ) : (model R ^ h).coeff (2*h) = 1 := by
  simpa using power_coeff (R:=R) h 0

/-- Raw coefficient in the integer translation polynomial or its reduction. -/
theorem coefficient {R : Type*} [CommRing R] (h j : ℕ) :
    (shift (model R) h).coeff j = (((j+2*h).choose (2*h) : ℕ) : R)*(h.choose j : R) := by
  rw [shift,hasseDeriv_coeff,power_coeff]

theorem support {l : ℕ} [Fact l.Prime] {h j : ℕ} (short : h<l) :
    (shift (model (ZMod l)) h).coeff j ≠ 0 ↔ j≤cap l h := by
  rw [coefficient]
  by_cases low : j≤h
  · have nz := choose_unit (q:=l) short low
    rw [mul_ne_zero_iff,and_iff_left nz,carry_test (by omega : j<l)]
    have rem := Nat.mod_lt (2*h) (Fact.out : l.Prime).pos
    unfold cap
    omega
  · simp [Nat.choose_eq_zero_of_lt (by omega : h<j),cap,low]

theorem degree {l : ℕ} [Fact l.Prime] {h : ℕ} (short : h<l) :
    (shift (model (ZMod l)) h).degree = (cap l h : WithBot ℕ) := by
  apply degree_eq_of_le_of_coeff_ne_zero _ ((support short).mpr le_rfl)
  apply Polynomial.natDegree_le_iff_degree_le.mp
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simpa [not_le.mpr hj] using not_congr (support (j:=j) short)

theorem local_degree {p q : ℕ} [Fact p.Prime] (po : Odd p) (short : (q-1)/2<p) :
    (CubicHasseGeneralPeak.localPoly (model ℤ) p q).degree =
      (cap p ((q-1)/2) : WithBot ℕ) := by
  obtain ⟨s,hs⟩ := po
  have mapped : reduction (model ℤ) p=model (ZMod p) := by simp [model,reduction]
  rw [CubicHasseGeneralPeak.localPoly,mapped,show (p-1)/2=s by omega,
    show p-1=2*s by omega,own,map_one,one_mul,degree short]

/-- At the smaller and larger primes respectively. -/
def smaller (p q : ℕ) := min ((q-1)/2) (2*p-q)
def larger (p q : ℕ) := min ((p-1)/2) (q-p)
def order (p q : ℕ) := max (smaller p q) (larger p q)

theorem local_orders {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) :
    (CubicHasseGeneralPeak.localPoly (model ℤ) p q).degree = (smaller p q : WithBot ℕ) ∧
    (CubicHasseGeneralPeak.localPoly (model ℤ) q p).degree = (larger p q : WithBot ℕ) := by
  obtain ⟨s,hs⟩ := po
  obtain ⟨t,ht⟩ := qo
  rw [local_degree (⟨s,hs⟩ : Odd p) (by omega),local_degree (⟨t,ht⟩ : Odd q) (by omega)]
  have ep : 2*((p-1)/2)=p-1 := by omega
  have eq : 2*((q-1)/2)=q-1 := by omega
  simp only [cap,smaller,larger,eq,ep,Nat.mod_eq_sub_mod (show p≤q-1 by omega),
    Nat.mod_eq_of_lt (show q-1-p<p by omega),Nat.mod_eq_of_lt (show p-1<q by omega)]
  rw [show p-1-(q-1-p)=2*p-q by omega,show q-1-(p-1)=q-p by omega]
  exact ⟨rfl,rfl⟩

theorem exact_order {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) (c : ℤ) :
    CubicHasseGeneralPeak.measured (model ℤ) (p*q) c=(order p q : WithBot ℕ) := by
  obtain ⟨left,right⟩ := local_orders po qo lt band
  rw [CubicHasseGeneralPeak.exact_peak po qo lt.ne (by omega) band _ (by unfold model;compute_degree),
    left,right,order]
  rfl

/-- Equality of the two local degrees has a single linear locus. -/
theorem tie {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    smaller p q=larger p q ↔ 2*q=3*p+1 := by
  obtain ⟨s,hs⟩ := po
  obtain ⟨t,ht⟩ := qo
  unfold smaller larger
  omega

theorem alternatives {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    2*order p q+1=p ∨ 2*order p q+1=q ∨ order p q=2*p-q := by
  obtain ⟨s,hs⟩ := po
  obtain ⟨t,ht⟩ := qo
  unfold order smaller larger
  omega

/-- The measured degree itself is never smaller than the smaller-prime
half-index. A standard full difference table through this order uses D+1 shifts. -/
theorem half_lower {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    (p-1)/2≤order p q := by
  obtain ⟨s,hs⟩:=po
  obtain ⟨t,ht⟩:=qo
  unfold order smaller larger
  omega

theorem full_width_order {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q)
    (band : q<2*p) (width : 2^1023≤p) : 2^1022≤order p q := by
  apply le_trans _ (half_lower po qo lt band)
  obtain ⟨s,hs⟩:=po
  omega

/-- When just the degree is supplied, at most two explicit candidates. -/
noncomputable def candidates (N D : ℕ) : Finset ℕ := {2*D+1,((D^2+8*N).sqrt+D)/4}

theorem decode {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    p∈candidates (p*q) (order p q) ∨ q∈candidates (p*q) (order p q) := by
  rcases alternatives po qo lt band with h|h|h
  · exact Or.inl (Finset.mem_insert.mpr (.inl h.symm))
  · exact Or.inr (Finset.mem_insert.mpr (.inl h.symm))
  · let d:=order p q
    have eq : 2*p=d+q := by dsimp [d];omega
    have sq : d^2+8*(p*q)=(d+2*q)^2 := by nlinarith [congrArg (·*q) eq]
    left
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_singleton.mpr
    change p=((d^2+8*(p*q)).sqrt+d)/4
    rw [sq,Nat.sqrt_eq']
    omega

private theorem raw_local {l m j : ℕ} [Fact l.Prime] (lo : Odd l) (mo : Odd m)
    (small : (m-1)/2<l) :
    ((shift (model ℤ) ((l*m-1)/2)).coeff j : ZMod l)≠0 ↔
      l∣j ∧ j/l≤cap l ((m-1)/2) := by
  obtain ⟨s,hs⟩:=lo
  obtain ⟨t,ht⟩:=mo
  have lift : ((shift (model ℤ) ((l*m-1)/2)).coeff j : ZMod l) =
      (shift (model (ZMod l)) ((l*m-1)/2)).coeff j := by
    change Int.castRingHom (ZMod l) ((shift _ _).coeff j)=_
    rw [←coeff_map,CubicHasseFrobenius.map_shift];simp [model]
  have lt : t<l := by omega
  rw [lift,product_half (show l=2*s+1 by omega) (show m=2*t+1 by omega),
    CubicHasseFrobenius.polynomial_product (show l=2*s+1 by omega) (by unfold model;compute_degree),
    own,map_one,one_mul,←ZMod.expand_card,coeff_expand (Fact.out : l.Prime).pos,
    show (m-1)/2=t by omega]
  by_cases div : l∣j <;> simp [div,support lt]

/-- Every surviving raw monomial belongs to a prime-spaced progression.
The finite-difference order measures the larger *unscaled* endpoint. -/
theorem raw_support {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) (j : ℕ) :
    ((shift (model ℤ) ((p*q-1)/2)).coeff j : ZMod (p*q))≠0 ↔
      (p∣j ∧ j/p≤cap p ((q-1)/2)) ∨ (q∣j ∧ j/q≤cap q ((p-1)/2)) := by
  let z:=(shift (model ℤ) ((p*q-1)/2)).coeff j
  have cop:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr lt.ne
  let crt:=ZMod.chineseRemainder cop
  have eq : (z:ZMod (p*q))=0 ↔ (z:ZMod p)=0 ∧ (z:ZMod q)=0 := by
    rw [←crt.injective.eq_iff,map_intCast,map_zero,Prod.ext_iff];rfl
  change (z:ZMod (p*q))≠0 ↔ _
  rw [ne_eq,eq,not_and_or]
  have right:=raw_local (j:=j) qo po (show (p-1)/2<q by omega)
  rw [Nat.mul_comm q p] at right
  exact or_congr (raw_local po qo (by omega)) right

end PrimeFactors.CubicHasseNodalDegree
