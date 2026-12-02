import PrimeFactors.OddPrefixThirdSpectrum

/-! # The short list of possible first-third resonances

A missed separation requires one of fifteen ordinary nonempty subset sums
within two of zero, or an even-minus signed sum within a short even menu. -/

namespace PrimeFactors.OddPrefixThirdResonance

open Finset OddPrefixShiftKernel OddPrefixThirdSpectrum ThirdGridFlatProfiles
open private PrimeFactors.OddPrefixSineDistance.plus PrimeFactors.OddPrefixSineDistance.minus
  PrimeFactors.OddPrefixSineDistance.tally PrimeFactors.OddPrefixSineDistance.coefficient
  from PrimeFactors.OddPrefixSineDistance

def subsetValues {R : Type*} [Add R] (a b c e : R) : List R :=
  [a,b,a+b,c,e,a+c,a+e,b+c,b+e,c+e,a+b+c,a+b+e,a+c+e,b+c+e,a+b+c+e]

def evenValues {R : Type*} [AddGroup R] (a b c e : R) : List R :=
  [a+b+c+e,a+b-c-e,a-b+c-e,a-b-c+e]

noncomputable def nearTwo (d : ℕ) : List (ZMod d) := [0,1,-1,2,-2]
noncomputable def nearEven (d : ℕ) : List (ZMod d) := [0,2,-2,4,-4,6,-6,8,-8]

private noncomputable abbrev plusF {d : ℕ} (a b c e : ZMod d) := PrimeFactors.OddPrefixSineDistance.plus a b c e
private noncomputable abbrev minusF {d : ℕ} (a b c e : ZMod d) := PrimeFactors.OddPrefixSineDistance.minus a b c e

private theorem signs {d : ℕ} (a b c e : ZMod d) (i : Fin 8) :
    plusF a b c e i∈evenValues a b c e ∨ -(plusF a b c e i)∈evenValues a b c e := by
  fin_cases i <;> simp [plusF,PrimeFactors.OddPrefixSineDistance.plus,evenValues]

private theorem low_sign {d : ℕ} (a b c e : ZMod d)
    (none : ¬∃ x∈evenValues a b c e, x∈nearEven d) (x : ZMod d) (near : x∈nearEven d) :
    coefficients a b c e x≤0 := by
  have inv : -x∈nearEven d := by
    simp only [nearEven,List.mem_cons,List.not_mem_nil,or_false] at near ⊢
    rcases near with h|h|h|h|h|h|h|h|h <;> simp [h]
  have miss (i : Fin 8) : plusF a b c e i≠x := by
    intro hit
    rcases signs a b c e i with p|n
    · exact none ⟨x,hit ▸ p,near⟩
    · exact none ⟨-x,hit ▸ n,inv⟩
  simp only [coefficients,PrimeFactors.OddPrefixSineDistance.coefficient,PrimeFactors.OddPrefixSineDistance.tally,
    if_neg (miss _),sum_const_zero,zero_sub,neg_nonpos]
  apply sum_nonneg; intro i _; split <;> decide

private theorem minus_shape {d : ℕ} (a b c e : ZMod d) (i : Fin 8) :
    ∃ s∈subsetValues a b c e, minusF a b c e i=a+b+c+e-2*s := by
  fin_cases i
  · exact ⟨e,by simp [subsetValues],by change a+b+c-e=_; ring⟩
  · exact ⟨c,by simp [subsetValues],by change a+b-c+e=_; ring⟩
  · exact ⟨b,by simp [subsetValues],by change a-b+c+e=_; ring⟩
  · exact ⟨b+c+e,by simp [subsetValues],by change a-b-c-e=_; ring⟩
  · exact ⟨a+b+c,by simp [subsetValues],by change -(a+b+c-e)=_; ring⟩
  · exact ⟨a+b+e,by simp [subsetValues],by change -(a+b-c+e)=_; ring⟩
  · exact ⟨a+c+e,by simp [subsetValues],by change -(a-b+c+e)=_; ring⟩
  · exact ⟨a,by simp [subsetValues],by change -(a-b-c-e)=_; ring⟩

private theorem plus_shape {d : ℕ} (a b c e : ZMod d) (i : Fin 8) (nz : i≠0) :
    ∃ s∈subsetValues a b c e, plusF a b c e i=a+b+c+e-2*s := by
  fin_cases i
  · exact False.elim (nz rfl)
  · exact ⟨c+e,by simp [subsetValues],by change a+b-c-e=_; ring⟩
  · exact ⟨b+e,by simp [subsetValues],by change a-b+c-e=_; ring⟩
  · exact ⟨b+c,by simp [subsetValues],by change a-b-c+e=_; ring⟩
  · exact ⟨a+b+c+e,by simp [subsetValues],by change -(a+b+c+e)=_; ring⟩
  · exact ⟨a+b,by simp [subsetValues],by change -(a+b-c-e)=_; ring⟩
  · exact ⟨a+c,by simp [subsetValues],by change -(a-b+c-e)=_; ring⟩
  · exact ⟨a+e,by simp [subsetValues],by change -(a-b-c+e)=_; ring⟩

private theorem isolate {d : ℕ} [NeZero d] (odd : Odd d) (a b c e : ZMod d)
    (none : ¬∃ x∈subsetValues a b c e, x∈nearTwo d) (q : ZMod d) (small : q∈nearTwo d) :
    let k:=a+b+c+e
    coefficients a b c e (k-2*q) = if q=0 then 1 else 0 := by
  classical
  let k:=a+b+c+e
  let unit : IsUnit (2:ZMod d):=(ZMod.isUnit_iff_coprime 2 d).mpr odd.coprime_two_left
  have neq {s : ZMod d} (hs : s∈subsetValues a b c e) : k-2*s≠k-2*q := by
    intro eq
    exact none ⟨q,(unit.mul_left_cancel (show 2*s=2*q by linear_combination -eq)) ▸ hs,small⟩
  have miss (i : Fin 8) : minusF a b c e i≠k-2*q := by
    obtain ⟨s,hs,eq⟩:=minus_shape a b c e i
    exact eq ▸ neq hs
  have only0 (i : Fin 8) (ni : i≠0) : plusF a b c e i≠k-2*q := by
    obtain ⟨s,hs,eq⟩:=plus_shape a b c e i ni
    exact eq ▸ neq hs
  have head : plusF a b c e 0=k:=rfl
  change (∑ i : Fin 8, (if plusF a b c e i=k-2*q then (1:ℤ) else 0))-
    (∑ i : Fin 8, (if minusF a b c e i=k-2*q then (1:ℤ) else 0))=_
  rw [sum_eq_single (0:Fin 8) (fun i _ ni=>if_neg (only0 i ni)) (by simp)]
  simp only [if_neg (miss _),sum_const_zero,sub_zero,head]
  have eq : k=k-2*q ↔ q=0 := by
    constructor
    · intro h; apply unit.mul_left_cancel
      rw [mul_zero]; linear_combination h
    · rintro rfl; simp
  by_cases z : q=0
  · rw [if_pos (eq.mpr z),if_pos z]
  · rw [if_neg (fun h=> z (eq.mp h)),if_neg z]

/-- Missing the entire first third forces one of 75 short subset tests or
36 low-frequency tests, at every odd prime denominator. -/
theorem resonance {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤cutoff d →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) :
    (∃ x∈subsetValues a.val b.val c.val e.val, x∈nearTwo d) ∨
      ∃ x∈evenValues a.val b.val c.val e.val, x∈nearEven d := by
  by_contra no
  obtain ⟨sub,ev⟩:=not_or.mp no
  let k:=a.val+b.val+c.val+e.val
  let C:=coefficients a.val b.val c.val e.val
  have neg := low_sign a.val b.val c.val e.val ev
  have head := isolate lo a.val b.val c.val e.val sub 0 (by simp [nearTwo])
  have l2:= isolate lo a.val b.val c.val e.val sub 1 (by simp [nearTwo])
  have r2:= isolate lo a.val b.val c.val e.val sub (-1) (by simp [nearTwo])
  have l4:= isolate lo a.val b.val c.val e.val sub 2 (by simp [nearTwo])
  have r4:= isolate lo a.val b.val c.val e.val sub (-2) (by simp [nearTwo])
  have two : (2:ZMod d)≠0:=((ZMod.isUnit_iff_coprime 2 d).mpr lo.coprime_two_left).ne_zero
  simp only [mul_zero,sub_zero,ite_true,mul_one,mul_neg,sub_neg_eq_add,neg_eq_zero,
    if_neg one_ne_zero,if_neg two,show (2:ZMod d)*2=4 by ring] at head l2 r2 l4 r4
  have h:=isolated lo a b c e k ⟨neg _ (by simp [nearEven]),neg _ (by simp [nearEven]),
    neg _ (by simp [nearEven]),neg _ (by simp [nearEven]),neg _ (by simp [nearEven]),neg _ (by simp [nearEven]),
    neg _ (by simp [nearEven]),neg _ (by simp [nearEven]),neg _ (by simp [nearEven])⟩
    ⟨by rw [head]; decide,l2,r2,l4,r4⟩
  obtain ⟨j,jp,low,ne⟩:=h
  exact ne (same j jp low)

end PrimeFactors.OddPrefixThirdResonance
