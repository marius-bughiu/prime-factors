import PrimeFactors.OddPrefixFejerWindow
import PrimeFactors.OddPrefixWindowCompetitors

/-! # A bounded number of endings after any fixed reciprocal scan fraction

The window length, the number of short resonances and the size of every
observation fiber depend on the scan fraction alone. -/

namespace PrimeFactors.OddPrefixFejerResonance

open Finset OddPrefixShiftKernel OddPrefixThirdSpectrum OddPrefixThirdResonance
open OddPrefixFejerWindow OddPrefixWindowCompetitors
open private PrimeFactors.OddPrefixThirdResonance.signs PrimeFactors.OddPrefixThirdResonance.minus_shape
  from PrimeFactors.OddPrefixThirdResonance
open private PrimeFactors.OddPrefixSineDistance.plus PrimeFactors.OddPrefixSineDistance.minus
  PrimeFactors.OddPrefixSineDistance.tally PrimeFactors.OddPrefixSineDistance.coefficient
  from PrimeFactors.OddPrefixSineDistance

noncomputable def offsets (d m : ℕ) := (Icc (-(m:ℤ)) m).image (fun n : ℤ=>(n:ZMod d))
noncomputable def evenOffsets (d m : ℕ) := (Icc (-2*(m:ℤ)) (2*m)).image (fun n : ℤ=>2*(n:ZMod d))

private theorem baseline {d : ℕ} (a b c e : ZMod d) (B : Finset (ZMod d))
    (none : ¬∃ x∈evenValues a b c e, x∈B) {x : ZMod d} (near : x∈B) (op : -x∈B) :
    coefficients a b c e x≤0 := by
  have miss (i : Fin 8) : PrimeFactors.OddPrefixSineDistance.plus a b c e i≠x := by
    intro hit
    rcases PrimeFactors.OddPrefixThirdResonance.signs a b c e i with p|n
    · exact none ⟨x,hit ▸ p,near⟩
    · exact none ⟨-x,hit ▸ n,op⟩
  simp only [coefficients,PrimeFactors.OddPrefixSineDistance.coefficient,PrimeFactors.OddPrefixSineDistance.tally,
    if_neg (miss _),sum_const_zero,zero_sub,neg_nonpos]
  apply sum_nonneg; intro i _; split <;> decide

private theorem peak {d : ℕ} [NeZero d] (odd : Odd d) (a b c e : ZMod d) (A : Finset (ZMod d))
    (none : ¬∃ x∈subsetValues a b c e, x∈A) {q : ZMod d} (small : q∈A) :
    (if q=0 then 1 else 0)≤coefficients a b c e (a+b+c+e-2*q) := by
  let k:=a+b+c+e
  let unit : IsUnit (2:ZMod d):=(ZMod.isUnit_iff_coprime 2 d).mpr odd.coprime_two_left
  have miss (i : Fin 8) : PrimeFactors.OddPrefixSineDistance.minus a b c e i≠k-2*q := by
    obtain ⟨s,hs,eq⟩:=PrimeFactors.OddPrefixThirdResonance.minus_shape a b c e i
    intro hit
    have same : 2*s=2*q:=by dsimp only [k] at hit; linear_combination eq-hit
    exact none ⟨q,(unit.mul_left_cancel same) ▸ hs,small⟩
  change _≤(∑ i : Fin 8, (if PrimeFactors.OddPrefixSineDistance.plus a b c e i=k-2*q then (1:ℤ) else 0))-
    (∑ i : Fin 8, (if PrimeFactors.OddPrefixSineDistance.minus a b c e i=k-2*q then (1:ℤ) else 0))
  simp only [if_neg (miss _),sum_const_zero,sub_zero]
  have nn (i : Fin 8) (_ : i∈(univ : Finset (Fin 8))) : 0≤(if PrimeFactors.OddPrefixSineDistance.plus a b c e i=k-2*q then (1:ℤ) else 0) := by split <;> decide
  by_cases z : q=0
  · have h:=single_le_sum nn (mem_univ (0:Fin 8))
    rw [show PrimeFactors.OddPrefixSineDistance.plus a b c e 0=k by rfl,z,mul_zero,sub_zero,if_pos rfl] at h
    simpa only [z,if_pos rfl,mul_zero,sub_zero] using h
  · rw [if_neg z]; exact sum_nonneg nn

private theorem positive_score {d m : ℕ} [NeZero d] (odd : Odd d) (a b c e : ZMod d)
    (none : ¬∃ x∈subsetValues a b c e, x∈offsets d m) :
    (m+1:ℕ)≤smooth (m+1) (coefficients a b c e) (a+b+c+e) := by
  calc
    ((m+1:ℕ):ℤ) = ∑ _i∈range (m+1),(1:ℤ) := by simp
    _ = ∑ i∈range (m+1),∑ j∈range (m+1), (if j=i then (1:ℤ) else 0) := by
      apply sum_congr rfl
      intro i hi
      simp [hi]
    _ ≤ _ := by
      apply sum_le_sum; intro i hi; apply sum_le_sum; intro j hj
      have il:=mem_range.mp hi
      have jl:=mem_range.mp hj
      have inn : (i:ZMod d)-j∈offsets d m := by
        exact mem_image.mpr ⟨(i:ℤ)-j,mem_Icc.mpr ⟨by omega,by omega⟩,by push_cast; rfl⟩
      have p:=peak odd a b c e _ none inn
      by_cases eq : j=i
      · simpa only [eq,sub_self,if_pos rfl,mul_zero,sub_zero] using p
      · rw [if_neg eq]
        exact (show (0:ℤ)≤(if (i:ZMod d)-j=0 then (1:ℤ) else 0) by split <;> decide).trans p

private theorem nonpositive_score {d m : ℕ} (a b c e : ZMod d)
    (none : ¬∃ x∈evenValues a b c e, x∈evenOffsets d m) :
    smooth (m+1) (smooth (m+1) (coefficients a b c e)) 0≤0 := by
  apply sum_nonpos; intro i hi; apply sum_nonpos; intro j hj
  apply sum_nonpos; intro u hu; apply sum_nonpos; intro v hv
  obtain ⟨il,jl,ul,vl⟩:=show i<m+1 ∧ j<m+1 ∧ u<m+1 ∧ v<m+1 from
    ⟨mem_range.mp hi,mem_range.mp hj,mem_range.mp hu,mem_range.mp hv⟩
  let n:ℤ:=j-i+v-u
  have rangeN : -2*(m:ℤ)≤n ∧ n≤2*m:=by dsimp only [n]; omega
  have eq : 0-2*((i:ZMod d)-j)-2*((u:ZMod d)-v)=2*(n:ZMod d):=by push_cast [n]; ring
  rw [eq]
  apply baseline a b c e _ none
  · exact mem_image.mpr ⟨n,mem_Icc.mpr rangeN,rfl⟩
  · exact mem_image.mpr ⟨-n,mem_Icc.mpr ⟨by omega,by omega⟩,by push_cast; ring⟩

/-- Sufficient window width for a reciprocal fraction, with both integer
frequency menus explicit. -/
theorem resonance {d H m : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H)
    (room : (32:ℤ)*H^4<((m:ℤ)+1)^2) :
    Resonates (endpoint d H) (offsets d m) (evenOffsets d m) := by
  intro a b c e same
  by_contra absent
  obtain ⟨sub,ev⟩:=not_or.mp absent
  have p:=positive_score lo _ _ _ _ sub
  have base:=nonpositive_score _ _ _ _ ev
  have h:=OddPrefixFejerWindow.obstruction (L:=m+1) lo hp a b c e same (a.val+b.val+c.val+e.val)
  push_cast at p
  have ps:=pow_le_pow_left₀ (show (0:ℤ)≤m+1 by positivity) p 2
  omega

private theorem cards (d m : ℕ) :
    (offsets d m).card≤2*m+1 ∧ (evenOffsets d m).card≤4*m+1 := by
  constructor
  · apply (card_image_le (s:=Icc (-(m:ℤ)) m) (f:=fun n : ℤ=>(n:ZMod d))).trans
    rw [Int.card_Icc]; omega
  · apply (card_image_le (s:=Icc (-2*(m:ℤ)) (2*m)) (f:=fun n : ℤ=>2*(n:ZMod d))).trans
    rw [Int.card_Icc]; omega

/-- The window length may be chosen separately for any stated scan
fraction, giving slightly sharper numerical bounds at specific H. -/
theorem length_bound {d H m : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H)
    (room : (32:ℤ)*H^4<((m:ℤ)+1)^2) (a b : (ZMod d)ˣ) :
    (competitors (endpoint d H) a b).card≤80*m+32 := by
  have bound:=OddPrefixWindowCompetitors.all_rows _ _ (resonance (d:=d) lo hp room) a b
  obtain ⟨ac,bc⟩:=cards d m
  omega

/-- Uniform in the prime denominator and the reference row. A scan through
floor(d/H) leaves a bounded number of ordered first endings. -/
theorem all_fractions {d H : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H) (a b : (ZMod d)ˣ) :
    (competitors (endpoint d H) a b).card≤480*H^2 := by
  let m:=6*H^2-1
  have size : 0<6*H^2:=by positivity
  have eq : m+1=6*H^2:=by dsimp only [m]; omega
  have eqZ:=congrArg (Nat.cast : ℕ→ℤ) eq
  push_cast at eqZ
  have room : (32:ℤ)*H^4<((m:ℤ)+1)^2:=by
    rw [eqZ]
    nlinarith only [pow_pos (show (0:ℤ)<H by exact_mod_cast hp) 4]
  have bound:=length_bound lo hp room a b
  omega

/-- Two explicit fractions, valid at every odd prime denominator. -/
theorem fourth_fifth {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b : (ZMod d)ˣ) :
    (competitors (d/4) a b).card≤7232 ∧ (competitors (d/5) a b).card≤11312 :=
  ⟨length_bound (H:=4) (m:=90) lo (by decide) (by decide +kernel) a b,
   length_bound (H:=5) (m:=141) lo (by decide) (by decide +kernel) a b⟩

end PrimeFactors.OddPrefixFejerResonance
