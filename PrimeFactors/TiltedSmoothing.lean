import PrimeFactors.SmoothedJacobi
import PrimeFactors.JacobiEnergy
import PrimeFactors.TiltedTraceSieveCounts

namespace PrimeFactors.TiltedSmoothing
open Finset

/-- The nonnegative triangular cover contains J full copies of the input
interval. Fix the inner shift and translate each source index into range A. -/
theorem cover (F : ℤ → ℤ) (nonneg : ∀ i, 0 ≤ F i) {U A J : ℕ}
    (size : A = U + J - 1) (pos : 0 < J) :
    (J:ℤ) * (∑ i ∈ range U, F i) ≤
      ∑ x ∈ range A, ∑ y ∈ range J, F ((x:ℤ) + y - (J - 1 : ℤ)) := by
  have length : A + 1 = U + J := by omega
  rw [sum_comm]
  calc
    _ = ∑ _y ∈ range J, ∑ i ∈ range U, F i := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro y hy
      have small := mem_range.mp hy
      let shift (i : ℕ) := i + (J-1-y)
      have inj : Set.InjOn shift (↑(range U) : Set ℕ) :=
        fun _ _ _ _ eq => Nat.add_right_cancel eq
      have sub : (range U).image shift ⊆ range A := by
        apply image_subset_iff.mpr
        intro i hi
        have lt := mem_range.mp hi
        apply mem_range.mpr
        unfold shift
        omega
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => nonneg _))
      rw [sum_image inj]
      apply le_of_eq
      apply sum_congr rfl
      intro i _
      congr 1
      unfold shift
      omega

open ReciprocalSumCharacter
open private PrimeFactors.TiltedTraceSieveCounts.jac_product from PrimeFactors.TiltedTraceSieveCounts

private def offset (J : ℕ) (x : ℕ × ℕ) : ℤ := x.1+x.2-(J-1:ℤ)

private noncomputable def smoothed (d : ℕ) (a : ℤ) (A J : ℕ) : ℤ :=
  ∑ x ∈ range A ×ˢ range J, jacobiSym (a+12*offset J x) d

private theorem energy {d A J R : ℕ} (co : Nat.Coprime 12 d) (big : 1 < d)
    (sf : Squarefree d) (length : A ≤ (R+1)*J) (a : ℤ) :
    (smoothed d a A J)^2 ≤ (d:ℤ)*(R+1)*J^2 := by
  letI : NeZero d := ⟨by omega⟩
  have odd := Nat.coprime_two_left.mp (co.of_dvd_left (by decide : 2 ∣ 12))
  have good := JacobiEnergy.squarefree big odd sf
  have unit : IsUnit (12:ZMod d) := by
    simpa using (ZMod.isUnit_iff_coprime 12 d).mpr co
  let start := ((a-12*(J-1:ℤ) : ℤ):ZMod d)
  have f (i j : ℕ) : jacobiSym (a+12*offset J (i,j)) d =
      sign (start + 12 * ((i:ZMod d)+(j:ZMod d))) := by
    rw [←sign_cast (d:=d)]
    dsimp [offset,start]
    push_cast
    congr 1
    ring
  rw [smoothed,sum_product]
  simp_rw [f]
  refine (SmoothedJacobi.box sign good.1 good.2 start 12 unit A J).trans ?_
  have le : (A:ℤ) ≤ (R+1:ℤ)*J := by exact_mod_cast length
  calc
    _ ≤ (d:ℤ)*((R+1)*J)*J := by gcongr
    _ = _ := by ring

private theorem two_boxes {d A B J L R : ℕ} (co : Nat.Coprime 12 d)
    (big : 1<d) (sf : Squarefree d) (left : A ≤ (R+1)*J) (right : B ≤ (R+1)*L)
    (a b n : ℤ) :
    jacobiSym n d * smoothed d a A J * smoothed d b B L ≤
      (J:ℤ)*L*(R+1)*d := by
  have sn : (jacobiSym n d)^2 ≤ 1 := by
    rcases jacobiSym.trichotomy n d with h|h|h <;> rw [h] <;> decide
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  calc
    _ ≤ 1*((d:ℤ)*(R+1)*J^2)*(d*(R+1)*L^2) := by
      exact mul_le_mul (mul_le_mul sn (energy co big sf left a) (sq_nonneg _) zero_le_one)
        (energy co big sf right b) (sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem double_cover (F : ℤ → ℤ → ℤ) (nn : ∀ i j, 0 ≤ F i j)
    {U V A B J L : ℕ} (ha : A = U+J-1) (hb : B = V+L-1) (jp : 0<J) (lp : 0<L) :
    (J:ℤ)*L*(∑ i ∈ range U, ∑ j ∈ range V, F i j) ≤
      ∑ x ∈ range A ×ˢ range J, ∑ y ∈ range B ×ˢ range L, F (offset J x) (offset L y) := by
  rw [mul_assoc]
  have first := cover (fun i => (L:ℤ)*(∑ j ∈ range V, F i j))
    (fun i => mul_nonneg (by positivity) (sum_nonneg fun j _ => nn i j)) ha jp
  rw [←mul_sum] at first
  apply first.trans
  rw [sum_product]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [sum_product]
  exact cover (F (offset J (i,j))) (nn _) hb lp

/-- An unconditional bilinear bound. With J=ceil(U/R) and L=ceil(V/R)
the price of smoothing is the enlarged area A*B. -/
theorem rectangle (s : Finset ℕ) (large : ∀ p ∈ s, 1 < p)
    (sf : Squarefree (∏ p ∈ s, p)) (cop : Nat.Coprime 12 (∏ p ∈ s, p))
    {U V A B J L R : ℕ} (ha : A = U+J-1) (hb : B = V+L-1)
    (jp : 0<J) (lp : 0<L) (left : A ≤ (R+1)*J) (right : B ≤ (R+1)*L)
    (a b n : ℤ) :
    (∑ i ∈ range U, ∑ j ∈ range V, ∏ p ∈ s,
      (1+jacobiSym (n*(a+12*i)*(b+12*j)) p)) ≤
        (A:ℤ)*B + (R+1) * ∏ p ∈ s, (1+(p:ℤ)) := by
  let F (i j : ℤ) := ∏ p ∈ s, (1+jacobiSym (n*(a+12*i)*(b+12*j)) p)
  have nn (i j : ℤ) : 0 ≤ F i j := by
    apply prod_nonneg
    intro p _
    rcases jacobiSym.trichotomy (n*(a+12*i)*(b+12*j)) p with h|h|h <;> rw [h] <;> decide
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < (J:ℤ)*L by positivity)
  apply (double_cover F nn ha hb jp lp).trans
  let term (t : Finset ℕ) := jacobiSym n (∏ p ∈ t, p) *
    smoothed (∏ p ∈ t, p) a A J * smoothed (∏ p ∈ t, p) b B L
  have expand : (∑ x ∈ range A ×ˢ range J, ∑ y ∈ range B ×ˢ range L,
      F (offset J x) (offset L y)) = ∑ t ∈ s.powerset, term t := by
    unfold F
    simp_rw [prod_one_add]
    conv_lhs => arg 2; ext x; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have pos : ∀ p ∈ t, 1 < p := fun p hp => large p (mem_powerset.mp ht hp)
    simp_rw [PrimeFactors.TiltedTraceSieveCounts.jac_product _ t pos]
    rw [sum_comm]
    simp only [jacobiSym.mul_left,term,smoothed,mul_sum,sum_mul]
  rw [expand]
  calc
    _ ≤ ∑ t ∈ s.powerset, ((if t=∅ then (A:ℤ)*J*(B*L) else 0) +
          J*L*(R+1:ℤ) * ∏ p ∈ t, (p:ℤ)) := by
      apply sum_le_sum
      intro t ht
      by_cases empty : t=∅
      · simp [empty,term,smoothed,jacobiSym.one_right]; positivity
      rw [if_neg empty,zero_add,← Nat.cast_prod]
      have sub := mem_powerset.mp ht
      have div := prod_dvd_prod_of_subset t s (fun p : ℕ => p) sub
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
      have lo := Nat.le_of_dvd (prod_pos fun q hq => (show 0<1 by decide).trans (large q (sub hq)))
        (dvd_prod_of_mem (fun q : ℕ => q) hp)
      exact two_boxes (cop.of_dvd_right div) ((large p (sub hp)).trans_le lo)
        (sf.squarefree_of_dvd div) left right a b n
    _ = _ := by rw [sum_add_distrib,←mul_sum,←prod_one_add]; simp; ring

/-- Ceiling smoothing at scale R covers even the empty interval. -/
theorem window (U R : ℕ) (rp : 0 < R) :
    let J := (U-1)/R+1
    let A := U+J-1
    0 < J ∧ A ≤ (R+1)*J ∧ R*A ≤ (R+1)*U := by
  intro J A
  have div := Nat.mul_div_le (U-1) R
  have md := Nat.mod_add_div (U-1) R
  have lt := Nat.mod_lt (U-1) rp
  unfold A J
  generalize (U-1)/R = t at *
  rw [show U+(t+1)-1=U+t by omega]
  simp only [add_mul,mul_add,mul_one,one_mul]
  omega

end PrimeFactors.TiltedSmoothing
