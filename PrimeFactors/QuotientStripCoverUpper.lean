import PrimeFactors.QuotientStripAdaptiveTrace
import PrimeFactors.QuotientStripCoverBudget

/-!
# A complete uniform cover by weighted traces

Divide the whole ratio interval [1,2] into equal bins. Each bin has a fixed
primitive pair of weights, chosen independently of the product. The charge
counts one visit per bin and every integer in its trace enclosure.
-/

namespace PrimeFactors.QuotientStripCoverUpper

open QuotientStripAdaptiveTrace QuotientStripCoverBudget
open scoped BigOperators

/-- Left endpoint of bin i among n equal bins. -/
noncomputable def left {n : ℕ} (i : Fin n) : ℝ := 1 + (i.val : ℝ) / n

/-- Right endpoint, including 2 for the last bin. -/
noncomputable def right {n : ℕ} (i : Fin n) : ℝ := 1 + ((i.val : ℝ) + 1) / n

theorem endpoints {n : ℕ} (i : Fin n) :
    1 ≤ left i ∧ left i ≤ right i ∧ right i ≤ 2 ∧ right i - left i = 1 / n := by
  have np : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have next : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold left right
  refine ⟨by linarith only [div_nonneg (Nat.cast_nonneg i.val) np.le], by gcongr; linarith, ?_, by ring⟩
  have bound := (div_le_one np).2 next
  linarith

/-- The closed bins cover the endpoints as well as all intermediate ratios. -/
theorem covers {n : ℕ} (np : 0 < n) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 : ℝ) 2) :
    ∃ i : Fin n, ρ ∈ Set.Icc (left i) (right i) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast np
  obtain ⟨lo, hi⟩ := hρ
  rcases hi.lt_or_eq with high | rfl
  · let x := (ρ - 1) * (n : ℝ)
    have low := Nat.floor_le (show 0 ≤ x from mul_nonneg (sub_nonneg.mpr lo) pos.le)
    have top := Nat.lt_floor_add_one x
    have before : x < n := by dsimp [x]; nlinarith only [mul_pos (sub_pos.mpr high) pos]
    let i : Fin n := ⟨⌊x⌋₊, by exact_mod_cast low.trans_lt before⟩
    have l : (i.val : ℝ) / n ≤ ρ - 1 := (div_le_iff₀ pos).2 low
    have u : ρ - 1 ≤ ((i.val : ℝ) + 1) / n := (le_div_iff₀ pos).2 top.le
    exact ⟨i, by unfold left; linarith, by unfold right; linarith⟩
  · let i : Fin n := ⟨n - 1, by omega⟩
    have last : (i.val : ℝ) + 1 = n := by exact_mod_cast (show i.val + 1 = n by dsimp [i]; omega)
    have eq : right i = 2 := by norm_num [right, last, pos.ne']
    exact ⟨i, (endpoints i).2.1.trans (le_of_eq eq), eq.ge⟩

/-- A single family of primitive weights works at every scale below Kmax. -/
structure Partition (n cap den : ℕ) (Kmax : ℝ) where
  a : Fin n → ℕ
  b : Fin n → ℕ
  positive : 0 < n
  weights : ∀ i, 0 < b i ∧ b i ≤ den ∧ b i ≤ a i ∧ a i ≤ 2 * den ∧ (a i).Coprime (b i)
  count : ∀ i K, 0 < K → K < Kmax → labels K (left i) (right i) (a i) (b i) ≤ cap

namespace Partition

/-- Charge one visit and the complete rounded label count in each bin. -/
noncomputable def cost {n cap den : ℕ} {Kmax : ℝ} (P : Partition n cap den Kmax) (K : ℝ) : ℕ :=
  ∑ i : Fin n, (labels K (left i) (right i) (P.a i) (P.b i) + 1)

theorem cost_le {n cap den : ℕ} {Kmax K : ℝ} (P : Partition n cap den Kmax)
    (kp : 0 < K) (small : K < Kmax) : P.cost K ≤ n * (cap + 1) := by
  calc
    P.cost K ≤ ∑ _i : Fin n, (cap + 1) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_right (P.count i K kp small) 1
    _ = _ := by simp

/-- The true weighted sum occurs in a visited bin for every balanced pair. -/
theorem factor_hit {n cap den : ℕ} {Kmax K : ℝ} (P : Partition n cap den Kmax)
    {p q : ℕ} (pp : 0 < p) (ordered : p ≤ q) (balanced : q ≤ 2*p)
    (kp : 0 < K) (prod : K^2 = (p:ℝ)*q) :
    ∃ i : Fin n, (q:ℝ)/p ∈ Set.Icc (left i) (right i) ∧
      ((P.a i*p + P.b i*q : ℕ) : ℤ) ∈ enclosure K (left i) (right i) (P.a i) (P.b i) := by
  have pos : 0 < (p : ℝ) := by exact_mod_cast pp
  have range : (q:ℝ)/p ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div pos).2 (by exact_mod_cast ordered), (div_le_iff₀ pos).2 (by exact_mod_cast balanced)⟩
  obtain ⟨i, li, hi⟩ := covers P.positive range
  obtain ⟨low, order, _⟩ := endpoints i
  exact ⟨i, ⟨li, hi⟩, factor_mem _ _ kp (by linarith) (by linarith) pp prod
    ((le_div_iff₀ pos).1 li) ((div_le_iff₀ pos).1 hi)⟩

end Partition

private noncomputable def assemble {n cap den : ℕ} {Kmax : ℝ} (np : 0 < n)
    (rows : ∀ i : Fin n, ∃ a b : ℕ, (0 < b ∧ b ≤ den ∧ b ≤ a ∧ a ≤ 2*den ∧ a.Coprime b) ∧
      ∀ K, 0 < K → K < Kmax → labels K (left i) (right i) a b ≤ cap) :
    Partition n cap den Kmax := by
  classical
  choose a b weights count using rows
  exact ⟨a, b, np, weights, count⟩

/-- For arbitrary positive B, B² equal bins and denominator cap B suffice
for at most one label per bin whenever K < B³. -/
noncomputable def square_grid (B : ℕ) (bp : 0 < B) : Partition (B^2) 1 B ((B:ℝ)^3) := by
  have pos : 0 < (B:ℝ) := by exact_mod_cast bp
  apply assemble (by positivity)
  intro i
  obtain ⟨one, order, two, width⟩ := endpoints i
  have estimate : (1/(B:ℝ)^2)/(2*((B:ℝ)+1)) + B*(1/(B:ℝ)^2)^2/16 ≤ 1/(B:ℝ)^3 := by
    calc
      _ ≤ (1/(B:ℝ)^2)/(2*(B:ℝ)) + B*(1/(B:ℝ)^2)^2/16 := by
        gcongr
        linarith
      _ = (9/16) / (B:ℝ)^3 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨a,b,bpos,cap,ab,ba,co,all⟩ := capped one order two
    (by simpa only [Nat.cast_pow] using width.le) bp (by positivity) estimate
  refine ⟨a,b,⟨bpos,cap,ab,ba,co⟩,?_⟩
  intro K kp size
  have span := (all K kp size).2
  rw [mul_one_div_cancel (by positivity)] at span
  have small : QuotientStripTraceWidth.upperTrace K (left i) (right i) a b -
      QuotientStripTraceWidth.lowerTrace K (left i) (right i) a b < 1 := by exact_mod_cast span
  rw [labels, Int.card_Icc]
  omega

/-- The square grid charges at most 2B² visits and labels combined. -/
theorem square_cost {B : ℕ} (bp : 0 < B) {K : ℝ} (kp : 0 < K) (size : K < (B:ℝ)^3) :
    (square_grid B bp).cost K ≤ 2*B^2 := by
  simpa [Nat.mul_comm] using (square_grid B bp).cost_le kp size

/-- For every positive integer product, choosing the least B with N < B⁶
gives a complete partition whose charge cubed is at most 512N. -/
theorem cube_root_cost {N : ℕ} (np : 0 < N) :
    ∃ (B : ℕ) (bp : 0 < B), N < B^6 ∧ ((square_grid B bp).cost (Real.sqrt N))^3 ≤ 512*N := by
  have exists_bound : ∃ t : ℕ, N < (t+1)^6 :=
    ⟨N, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  let t := Nat.find exists_bound
  have high : N < (t+1)^6 := Nat.find_spec exists_bound
  have tp : 0 < t := by
    by_contra! zero
    rw [show t=0 by omega] at high
    norm_num at high
    omega
  have low : t^6 ≤ N := by
    have prev := Nat.find_min exists_bound (show t-1 < t by omega)
    simpa only [show t-1+1=t by omega, not_lt] using prev
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have scale : Real.sqrt N < (((t+1:ℕ):ℝ))^3 := by
    apply (Real.sqrt_lt' (by positivity)).2
    rw [← pow_mul]
    exact_mod_cast high
  have base := square_cost (Nat.succ_pos t) kp scale
  have power := Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 6
  refine ⟨t+1,Nat.succ_pos t,high,?_⟩
  calc
    _ ≤ (2*(t+1)^2)^3 := Nat.pow_le_pow_left base 3
    _ = 8*(t+1)^6 := by ring
    _ ≤ 8*(2*t)^6 := Nat.mul_le_mul_left _ power
    _ = 512*t^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

set_option exponentiation.threshold 4096 in
/-- Every one of the 2^682 bins encloses at most one label below scale 2^1024. -/
noncomputable def fine : Partition (2^682) 1 (2^342) (2^1024) := by
  apply assemble (by positivity)
  intro i
  obtain ⟨one, order, two, width⟩ := endpoints i
  obtain ⟨a,b,bp,bd,ba,ad,co,all⟩ := dyadic_682 one order two (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using width.le)
  exact ⟨a,b,⟨bp,bd,ba,by norm_num at ad ⊢; exact ad,co⟩, fun K kp size => (all K kp size).2.1⟩

set_option exponentiation.threshold 4096 in
/-- Halving the number of visits allows up to two labels in a bin. -/
noncomputable def coarse : Partition (2^681) 2 (2^342) (2^1024) := by
  apply assemble (by positivity)
  intro i
  obtain ⟨one, order, two, width⟩ := endpoints i
  obtain ⟨a,b,bp,bd,ba,ad,co,all⟩ := dyadic_681 one order two (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using width.le)
  exact ⟨a,b,⟨bp,bd,ba,by norm_num at ad ⊢; exact ad,co⟩, fun K kp size => (all K kp size).2⟩

set_option exponentiation.threshold 4096 in
/-- The visit-plus-label charge on both complete public partitions. -/
theorem full_width {N : ℕ} (np : 0 < N) (size : N < 2^2048) :
    fine.cost (Real.sqrt N) ≤ 2^683 ∧ coarse.cost (Real.sqrt N) ≤ 3 * 2^681 := by
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have small : Real.sqrt N < 2^1024 := by
    apply (Real.sqrt_lt' (by positivity)).2
    exact_mod_cast (show N < (2^1024)^2 by norm_num at size ⊢; exact size)
  exact ⟨(fine.cost_le kp small).trans (by norm_num), (coarse.cost_le kp small).trans (by norm_num)⟩

end PrimeFactors.QuotientStripCoverUpper
