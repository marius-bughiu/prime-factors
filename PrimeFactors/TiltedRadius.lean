import PrimeFactors.TiltedExtent
import PrimeFactors.TiltedLifted

/-! Scale the public trace bound separately for each pair of weights. -/
namespace PrimeFactors.TiltedRadius

noncomputable def gauge (k a t : ℤ) := max (12*k*|a-t|) (|a+t|+8*k*|a-t|)

theorem coords (k c d : ℤ) :
    gauge k (c+d) (c-d) = max (24*k*|d|) (2*|c|+16*k*|d|) := by
  unfold gauge
  rw [show (c+d)-(c-d)=2*d by ring, show (c+d)+(c-d)=2*c by ring,
    abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
  congr 1 <;> ring

/-- An entire subinterval of second weights lies in the smaller
hexagon. This is the part omitted from the expensive-row estimate. -/
theorem inside {k a t l u z : ℤ} (kp : 1 ≤ k)
    (ap : 0 ≤ a) (zp : 0 ≤ z) (lo : l ≤ a) (hi : a ≤ u)
    (lo₀ : k*(u-t) ≤ 4*z) (lo₁ : (8*k+1)*u-(8*k-1)*t ≤ 48*z)
    (hi₀ : k*(t-l) ≤ 4*z) (hi₁ : (8*k+1)*t-(8*k-1)*l ≤ 48*z) :
    gauge k a t ≤ 48*z := by
  have pos : 0 < k := by omega
  have x := mul_le_mul_of_nonneg_left hi pos.le
  have y := mul_le_mul_of_nonneg_left lo pos.le
  have diff : k*|a-t| ≤ 4*z := by
    rcases le_total t a with h|h
    · rw [abs_of_nonneg (by omega : 0 ≤ a-t)]
      linarith
    · rw [abs_of_nonpos (by omega : a-t ≤ 0)]
      linarith
  refine max_le (by linarith) ?_
  rcases le_total 0 (a+t) with h|h
  · rw [abs_of_nonneg h]
    rcases le_total t a with h'|h'
    · rw [abs_of_nonneg (by omega : 0 ≤ a-t)]
      linarith
    · rw [abs_of_nonpos (by omega : a-t ≤ 0)]
      have b := mul_le_mul_of_nonneg_left lo (show 0 ≤ 8*k-1 by omega)
      linarith
  · rw [abs_of_nonpos h]
    have b := mul_le_mul_of_nonneg_right kp (abs_nonneg (a-t))
    linarith only [b,diff,ap,zp,neg_le_abs (a-t),le_abs_self (a-t)]

/-- Scaling both coordinates multiplies the endpoint by the same amount. -/
private theorem hom {J : ℤ} (jp : 0 < J) (P N a t : ℤ) :
    TiltedUnordered.top P N (J*a) (J*t) = J*TiltedUnordered.top P N a t := by
  unfold TiltedUnordered.top
  rw [mul_max_of_nonneg _ _ jp.le]
  congr 1 <;> ring

/-- If the weights fit the j-th of J nested hexagons we can use
only ceil(j*(D+1)/J) positions, in either order. -/
theorem window {p q P K c d R L D J j W r : ℤ}
    (pp : 0 < p) (qp : 0 < q) (pc : p ≤ P) (qc : q ≤ P)
    (kp : 1 ≤ K) (size : 2*K*(P^2-p*q) ≤ P^2)
    (ap : 0 < c+d) (jp : 0 < J) (pos : 0 < j) (lp : 0 < L)
    (bound : J*gauge K (c+d) (c-d) ≤ 48*j*R)
    (price : 103*R*(P^2-p*q) < 25*K*P*L*(D+1))
    (cover : j*(D+1) ≤ J*W) (res : L ∣ (c+d)*p+(c-d)*q-r) :
    let U := TiltedUnordered.top P (p*q) (c+d) (c-d)
    ∃ i : ℤ, 0 ≤ i ∧ i < W ∧
      (c+d)*p+(c-d)*q = r+L*((U-P*r)/(P*L)-(W-1))+L*i := by
  intro U
  have Pp := pp.trans_le pc
  rw [coords, mul_max_of_nonneg _ _ jp.le, max_le_iff] at bound
  have cap : K*|J*d| ≤ 2*(j*R) := by
    rw [abs_mul,abs_of_pos jp]
    linarith only [bound.1]
  have slope : |J*c|+8*K*|J*d| ≤ 24*(j*R) := by
    rw [abs_mul,abs_mul,abs_of_pos jp]
    linarith only [bound.2]
  obtain ⟨low,high⟩ := TiltedExtent.envelope pp qp pc qc kp size
    (show 0 < J*c+J*d by rw [← mul_add]; exact mul_pos jp ap) cap slope
  rw [← mul_add,← mul_sub,hom jp] at low high
  let T := (c+d)*p+(c-d)*q
  have lower : 0 ≤ U-P*T := by
    apply nonneg_of_mul_nonneg_right _ jp
    dsimp [U,T]
    linear_combination low
  have upper : U-P*T < P*L*W := by
    have kp' : 0 < K := by omega
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 25*K*J by positivity)
    dsimp [U,T]
    linear_combination high + j*price + 25*K*P*L*cover
  obtain ⟨z,hz⟩ := res
  change T-r=L*z at hz
  let w := (U-P*r)/(P*L)
  have pl := mul_pos Pp lp
  have below : z ≤ w := by
    apply (Int.le_ediv_iff_mul_le pl).mpr
    linear_combination lower - P*hz
  have wb : w*(P*L) ≤ U-P*r := Int.ediv_mul_le _ pl.ne'
  have dist : w-z < W := by
    apply lt_of_mul_lt_mul_right _ pl.le
    linear_combination wb + P*hz + upper
  refine ⟨z-w+(W-1),by omega,by omega,?_⟩
  change T = r+L*(w-(W-1))+L*(z-w+(W-1))
  linear_combination hz

open Finset

/-- Count a staircase of costs using only upper bounds on populations
above simultaneous cutoffs. The two coordinates may be correlated. -/
theorem sum_price {α : Type*} (S : Finset α) (I J : ℕ) (g b : α → ℕ)
    (cost inc tail : ℕ → ℕ → ℕ)
    (initial : ∀ j, cost 0 j = 0)
    (step : ∀ i < I, ∀ j ≤ J, cost (i+1) j ≤ cost i j + ∑ t ∈ range j, inc i t)
    (cap : ∀ x ∈ S, g x ≤ I ∧ b x ≤ J)
    (count : ∀ i < I, ∀ j < J, (S.filter fun x => i < g x ∧ j < b x).card ≤ tail i j) :
    (∑ x ∈ S, cost (g x) (b x)) ≤ ∑ i ∈ range I, ∑ j ∈ range J, inc i j * tail i j := by
  have one (u v : ℕ) (hu : u ≤ I) (hv : v ≤ J) :
      cost u v ≤ ∑ i ∈ range u, ∑ j ∈ range v, inc i j := by
    induction u with
    | zero => simp [initial]
    | succ u ih =>
      rw [sum_range_succ]
      exact (step u hu v hv).trans (Nat.add_le_add_right (ih (by omega)) _)
  let f (x : α) (i j : ℕ) := if i < g x ∧ j < b x then inc i j else 0
  have cut (v n : ℕ) (h : v ≤ n) (c : ℕ → ℕ) :
      (∑ i ∈ range n, if i < v then c i else 0) = ∑ i ∈ range v, c i := by
    rw [← sum_filter]
    congr 1
    ext x
    simp only [mem_filter,mem_range]
    omega
  calc
    _ ≤ ∑ x ∈ S, ∑ i ∈ range I, ∑ j ∈ range J, f x i j := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hu,hv⟩ := cap x hx
      have row (i : ℕ) : (∑ j ∈ range J, f x i j) =
          if i < g x then (∑ j ∈ range (b x), inc i j) else 0 := by
        by_cases hit : i < g x
        · simpa only [f,hit,true_and,if_true] using cut _ _ hv (inc i)
        · simp [f,hit]
      simp_rw [row]
      rw [cut _ _ hu]
      exact one _ _ hu hv
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      unfold f
      rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
      exact Nat.mul_le_mul_left _ (count i (mem_range.mp hi) j (mem_range.mp hj))

end PrimeFactors.TiltedRadius
