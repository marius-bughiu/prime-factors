import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A collection of divisor bins with proportional unknown contributions can be
rescaled to readings of the form `slope i * S + offset`. We allow an arbitrary
real signal and offset, and a separate absolute error bound on each reading. -/

namespace PrimeFactors.SharedOffsetPrecision

variable {ι : Type*} {rows : Finset ι} {slope noise reading : ι → ℝ}

/-- The same offset must fit every reading at a proposed signal value. -/
def Fits (rows : Finset ι) (slope noise reading : ι → ℝ) (signal offset : ℝ) : Prop :=
  ∀ i ∈ rows, |reading i - (slope i * signal + offset)| ≤ noise i

/-- Interval intersection on a nonempty finite set. The witness is the largest
lower endpoint. Each lower endpoint need only be compared to the least upper
endpoint to implement the test. -/
theorem common_center_iff (hne : rows.Nonempty) (center radius : ι → ℝ) :
    (∃ x : ℝ, ∀ i ∈ rows, |center i - x| ≤ radius i) ↔
      ∀ i ∈ rows, ∀ j ∈ rows, center i - radius i ≤ center j + radius j := by
  constructor
  · rintro ⟨x, hx⟩ i hi j hj
    linarith only [(abs_le.mp (hx i hi)).2, (abs_le.mp (hx j hj)).1]
  · intro h
    obtain ⟨i, hi, hmax⟩ := rows.exists_max_image (fun k => center k - radius k) hne
    refine ⟨center i - radius i, fun j hj => abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [h i hi j hj]
    · linarith only [hmax j hj]

/-- Any estimator of a real signal can incur error at least `d` if every pair
of row slopes satisfies the indicated inequality. Both possible signals give
the same complete table of readings, even to a nonlinear estimator. -/
theorem indistinguishable (hne : rows.Nonempty) {d : ℝ}
    (overlap : ∀ i ∈ rows, ∀ j ∈ rows,
      d * (slope i - slope j) ≤ noise i + noise j)
    (estimate : (ι → ℝ) → ℝ) :
    ∃ signal offset : ℝ, Fits rows slope noise (fun _ => 0) signal offset ∧
      d ≤ |estimate (fun _ => 0) - signal| := by
  obtain ⟨x, hx⟩ := (common_center_iff hne (fun i => slope i * d) noise).2
    (fun i hi j hj => by linarith only [overlap i hi j hj])
  by_cases h : 0 ≤ estimate (fun _ => 0)
  · refine ⟨-d, x, fun i hi => ?_, ?_⟩
    · change |0 - (slope i * -d + x)| ≤ noise i
      convert hx i hi using 2
      ring
    · linarith only [le_abs_self (estimate (fun _ => 0) - -d), h]
  · refine ⟨d, -x, fun i hi => ?_, ?_⟩
    · change |0 - (slope i * d + -x)| ≤ noise i
      rw [zero_sub, abs_neg]
      exact hx i hi
    · linarith only [neg_le_abs (estimate (fun _ => 0) - d), lt_of_not_ge h]

/-- For slopes in increasing order, subtract the two observed bins and divide
by their slope difference. The common offset cancels. -/
theorem pair_error {i j : ι} (hi : i ∈ rows) (hj : j ∈ rows)
    (order : slope j < slope i) {signal offset : ℝ}
    (h : Fits rows slope noise reading signal offset) :
    |(reading i - reading j) / (slope i - slope j) - signal| ≤
      (noise i + noise j) / (slope i - slope j) := by
  have pos := sub_pos.mpr order
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos]
  apply div_le_div_of_nonneg_right _ pos.le
  rw [abs_le]
  have ei := abs_le.mp (h i hi)
  have ej := abs_le.mp (h j hj)
  constructor <;> linarith only [ei.1, ei.2, ej.1, ej.2]

/-- Some pair attains the smallest possible worst-case error, even among
estimators using every reading. The pair maximizes the directed difference of
slopes divided by the sum of the two error radii. -/
theorem optimal_pair (positive : ∀ i ∈ rows, 0 < noise i)
    (spread : ∃ a ∈ rows, ∃ b ∈ rows, slope b < slope a) :
    ∃ i ∈ rows, ∃ j ∈ rows, slope j < slope i ∧
      (let d := (noise i + noise j) / (slope i - slope j)
       (∀ reading signal offset, Fits rows slope noise reading signal offset →
         |(reading i - reading j) / (slope i - slope j) - signal| ≤ d) ∧
       (∀ estimate : (ι → ℝ) → ℝ, ∃ signal offset : ℝ,
         Fits rows slope noise (fun _ => 0) signal offset ∧
         d ≤ |estimate (fun _ => 0) - signal|)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := spread
  let score := fun (pair : ι × ι) =>
    (slope pair.1 - slope pair.2) / (noise pair.1 + noise pair.2)
  have memab : (a,b) ∈ rows ×ˢ rows := Finset.mem_product.mpr ⟨ha,hb⟩
  obtain ⟨⟨i,j⟩, hij, best⟩ := (rows ×ˢ rows).exists_max_image score ⟨(a,b),memab⟩
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have den := add_pos (positive i hi) (positive j hj)
  have habpos : 0 < score (a,b) :=
    div_pos (sub_pos.mpr hab) (add_pos (positive a ha) (positive b hb))
  have hpos := lt_of_lt_of_le habpos (best (a,b) memab)
  have gap : 0 < slope i - slope j := (div_pos_iff_of_pos_right den).mp hpos
  refine ⟨i,hi,j,hj,sub_pos.mp gap,fun _ _ _ h => pair_error hi hj (sub_pos.mp gap) h,?_⟩
  apply indistinguishable ⟨i,hi⟩
  intro k hk l hl
  have h := best (k,l) (Finset.mem_product.mpr ⟨hk,hl⟩)
  have bound := (div_le_div_iff₀ (add_pos (positive k hk) (positive l hl)) den).mp h
  rw [div_mul_eq_mul_div, div_le_iff₀ gap, mul_comm (noise i + noise j)]
  simpa only [mul_comm (slope i - slope j)] using bound

/-- For the two normalized bins at 323 the error radii for unit independent
bin noise are 1/7 and 1/12. Every estimator in the real-offset model has an
input with error at least 19/84; the two-row estimator attains this bound. -/
theorem example323_unit_radius :
    (1 / 7 : ℝ) + 1 / 12 = 19 / 84 ∧
    ∀ estimate : (Bool → ℝ) → ℝ, ∃ signal offset : ℝ,
      Fits (Finset.univ : Finset Bool) (fun b => if b then 1 else 0)
        (fun b => if b then 1/7 else 1/12) (fun _ => 0) signal offset ∧
      19/84 ≤ |estimate (fun _ => 0) - signal| := by
  constructor
  · norm_num
  · intro estimate
    apply indistinguishable Finset.univ_nonempty _ estimate
    intro i _ j _
    cases i <;> cases j <;> norm_num

end PrimeFactors.SharedOffsetPrecision
