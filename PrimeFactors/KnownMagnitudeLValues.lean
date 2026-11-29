import PrimeFactors.SmoothedClassNumberTail
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Data.Real.Pi.Bounds

/-! # Recovering first-eighth parity from approximations at s = 1

Here d is N or 2N, so the absolute field discriminant is 4d.
The finite period formulas and the two Dirichlet class-number formulas at
one are explicit inputs to the field statement. The numerical bounds and
integer rounding statements below are independent of those inputs.
-/

namespace PrimeFactors.KnownMagnitudeLValues

noncomputable section

/-- L(1,χ) expressed in terms of h(-4d). -/
def normalized (d h : ℕ) : ℝ := Real.pi*h/(2*Real.sqrt d)

/-- The real part of the actual Dirichlet series at 1 for conductor 4N or 8N. -/
def atOne (N : ℕ) (eight : Bool) : ℝ :=
  (LSeries (fun n => (SmoothedClassNumberTail.character N eight n : ℂ)) 1).re

def AtOneInput (N : ℕ) : Prop :=
  atOne N false = normalized N (QuadraticClassEight.classNumber false N) ∧
  atOne N true = normalized (2*N) (QuadraticClassEight.classNumber true N)

/-- A real estimate for the integral signed first-eighth sum. -/
def excess (N : ℕ) (a b : ℝ) : ℝ := Real.sqrt N / (2*Real.pi) * (a + Real.sqrt 2*b)

private theorem nearest {z : ℝ} {k : ℤ} (h : |z-k| < 1/2) : round z = k := by
  rw [round_eq]
  apply Int.floor_eq_iff.mpr
  have ⟨lo,hi⟩ := abs_lt.mp h
  constructor <;> linarith

theorem exact_excess {N a b : ℕ} (pos : 0<N) {k : ℤ} (sum : (a:ℤ)+b=4*k) :
    excess N (normalized N a) (normalized (2*N) b) = k := by
  have sum' : (a:ℝ)+b=4*k := by exact_mod_cast sum
  have sp : 0<Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have s2 : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  calc
    _ = ((a:ℝ)+b)/4 := by
      simp only [excess,normalized,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      field_simp [sp.ne',s2.ne',Real.pi_ne_zero]
      ring
    _ = _ := by linarith only [sum']

/-- This weighted error budget guarantees correct rounding even when the two
approximation errors have the same sign. -/
theorem round_known {N : ℕ} {A B a b : ℝ} {k : ℤ}
    (exactValue : excess N A B = k)
    (budget : Real.sqrt N * (|a-A| + Real.sqrt 2*|b-B|) < Real.pi) :
    round (excess N a b) = k := by
  apply nearest
  rw [←exactValue]
  have id : excess N a b - excess N A B =
      Real.sqrt N/(2*Real.pi)*((a-A)+Real.sqrt 2*(b-B)) := by unfold excess; ring
  rw [id,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt N/(2*Real.pi))]
  have upper := abs_add_le (a-A) (Real.sqrt 2*(b-B))
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at upper
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left upper (by positivity)) ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2*Real.pi)]
  linarith

/-- A common absolute error ε suffices whenever √N(1+√2)ε < π. -/
theorem equal_budget {N : ℕ} {A B a b ε : ℝ} {k : ℤ} (exactValue : excess N A B = k)
    (first : |a-A| ≤ ε) (second : |b-B| ≤ ε)
    (bound : Real.sqrt N * (1+Real.sqrt 2)*ε < Real.pi) :
    round (excess N a b) = k := by
  apply round_known exactValue
  have weighted := mul_le_mul_of_nonneg_left
    (add_le_add first (mul_le_mul_of_nonneg_left second (Real.sqrt_nonneg 2))) (Real.sqrt_nonneg N)
  exact weighted.trans_lt (by linarith only [bound])

/-- At the half-step a single combined reading is equidistant from two
consecutive hypothetical excesses. This is a sharp lattice statement. -/
theorem midpoint {N : ℕ} (pos : 0<N) (k : ℤ) :
    let step := 2*Real.pi/Real.sqrt N
    let w := ((k:ℝ)+1/2)*step
    |w-k*step| = Real.pi/Real.sqrt N ∧
    |w-((k:ℝ)+1)*step| = Real.pi/Real.sqrt N := by
  have sp : 0<Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have p : 0≤Real.pi/Real.sqrt N := by positivity
  dsimp
  constructor
  · rw [show ((k:ℝ)+1/2)*(2*Real.pi/Real.sqrt N)-k*(2*Real.pi/Real.sqrt N) =
        Real.pi/Real.sqrt N by ring,abs_of_nonneg p]
  · rw [show ((k:ℝ)+1/2)*(2*Real.pi/Real.sqrt N)-((k:ℝ)+1)*(2*Real.pi/Real.sqrt N) =
        -(Real.pi/Real.sqrt N) by ring,abs_neg,abs_of_nonneg p]

/-- When four divides an individual class number, round that count in steps of
four. This allows error below π/√d on the associated L-value. -/
theorem round_four {d h : ℕ} (pos : 0<d) {m : ℕ} (multiple : h=4*m) {z : ℝ}
    (bound : Real.sqrt d * |z-normalized d h| < Real.pi) :
    round (Real.sqrt d / (2*Real.pi)*z) = (m:ℤ) := by
  have sp : 0<Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have id : Real.sqrt d/(2*Real.pi)*normalized d h = (m:ℝ) := by
    rw [normalized,multiple,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [sp.ne',Real.pi_ne_zero]
    ring
  apply nearest
  simp only [Int.cast_natCast]
  rw [←id, ←mul_sub, abs_mul, abs_of_nonneg (by positivity : 0≤Real.sqrt d/(2*Real.pi)),
    div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0<2*Real.pi)]
  linarith

set_option exponentiation.threshold 4096 in
/-- Sufficient common absolute errors for every input below 2^2048. The second
budget uses the individual four-divisibilities. -/
theorem full_size_budgets {N : ℕ} (wide : N<2^2048) :
    Real.sqrt N*(1+Real.sqrt 2)*(1/(2:ℝ)^1024) < Real.pi ∧
      Real.sqrt (2*(N:ℝ))*(1/(2:ℝ)^1023) < Real.pi := by
  let R : ℝ := 2^1024
  have positive : 0<R := by dsimp [R]; positivity
  have bound : Real.sqrt N ≤ R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨positive.le,?_⟩
    dsimp [R]
    rw [←pow_mul]
    exact_mod_cast wide.le
  have small : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1.5)).mpr (by norm_num)
  constructor
  · calc
      _ ≤ R*(1+Real.sqrt 2)*(1/R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right bound (by positivity)
      _ = 1+Real.sqrt 2 := by field_simp
      _ < _ := by linarith only [small,Real.pi_gt_d2]
  · have half : 1/(2:ℝ)^1023 = 2/R := by
      change 1/(2:ℝ)^1023 = 2/(2:ℝ)^1024
      rw [show (2:ℝ)^1024 = 2^1023*2 from pow_succ 2 1023]
      field_simp
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),half]
    calc
      _ ≤ Real.sqrt 2*R*(2/R) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg 2)
      _ = 2*Real.sqrt 2 := by field_simp; ring
      _ < _ := by linarith only [small,Real.pi_gt_d2]

/-- The two classical analytic identifications turn a rounded score into the
square decision at this specific known product. -/
theorem field_answer {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (one : (p*q)%8=1) (analytic : AtOneInput (p*q))
    (periods : EighthClassNumberTransform.PeriodInput (p*q)
      (QuadraticClassEight.classNumber false (p*q)) (QuadraticClassEight.classNumber true (p*q)))
    {a b : ℝ} (budget : Real.sqrt (p*q:ℕ) *
      (|a-atOne (p*q) false| + Real.sqrt 2*|b-atOne (p*q) true|) < Real.pi) :
    (round (excess (p*q) a b) % 2 = 0) ↔ IsSquare (2:ZMod (p*q)) := by
  have large := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have sum := EighthClassNumberTransform.from_periods large one sf periods
  have exactValue := exact_excess (Nat.mul_pos pp.pos qp.pos) sum
  rw [analytic.1,analytic.2] at budget
  rw [round_known exactValue budget,EighthClassNumberTransform.eighth_eq_Ioc]
  rw [←JacobiEighthParity.even_iff_two pp qp ne po qo one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  change _ % 2 = 0 ↔ (2:ℤ) ∣ JacobiEighthParity.characterSum (p*q) (p*q/8)
  exact Int.dvd_iff_emod_eq_zero.symm

/-- Distinct odd products with opposite excess parity cannot have identical
weighted readings at one. After squaring those readings, clearing both public
magnitudes leaves a nonzero integral difference. -/
theorem cross_product_gap {N M : ℕ} (nOdd : N%2=1) (mOdd : M%2=1)
    {e f : ℕ} (opposite : e%2 ≠ f%2) :
    (2*Real.pi)^2 ≤ (N:ℝ)*M *
      |(2*Real.pi*e/Real.sqrt N)^2 - (2*Real.pi*f/Real.sqrt M)^2| := by
  have diff : e^2*M ≠ f^2*N := by
    intro eq
    have residues := congrArg (·%2) eq
    change (e^2*M)%2 = (f^2*N)%2 at residues
    rw [Nat.mul_mod, mOdd, mul_one, Nat.mod_mod, Nat.pow_mod e, Nat.mul_mod, nOdd,
      mul_one, Nat.mod_mod, Nat.pow_mod f] at residues
    rcases Nat.mod_two_eq_zero_or_one e with he|he <;>
      rcases Nat.mod_two_eq_zero_or_one f with hf|hf <;> simp_all
  have nz : (e:ℤ)^2*M - (f:ℤ)^2*N ≠ 0 := by
    intro h
    apply diff
    exact_mod_cast sub_eq_zero.mp h
  have iz := abs_pos.mpr nz
  have one : (1:ℝ) ≤ |(e:ℝ)^2*M - (f:ℝ)^2*N| := by
    exact_mod_cast (show (1:ℤ) ≤ |(e:ℤ)^2*M - (f:ℤ)^2*N| by omega)
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  rw [←abs_of_nonneg (mul_nonneg np.le mp.le), ←abs_mul]
  have id : (N:ℝ)*M*((2*Real.pi*e/Real.sqrt N)^2-(2*Real.pi*f/Real.sqrt M)^2)
      = (2*Real.pi)^2*((e:ℝ)^2*M-(f:ℝ)^2*N) := by
    rw [div_pow, div_pow, Real.sq_sqrt np.le, Real.sq_sqrt mp.le]
    field_simp [np.ne',mp.ne']
    ring
  rw [id,abs_mul,abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left one (sq_nonneg (2*Real.pi))

private theorem enclose (d h : ℕ) (pos : 0<d) (hp : 0<h) (a b : ℝ)
    (ap : 0≤a) (bp : 0≤b)
    (lo : (a*2)^2*(d:ℝ) < (3.141592*(h:ℝ))^2)
    (hi : (3.141593*(h:ℝ))^2 < (b*2)^2*(d:ℝ)) :
    a < normalized d h ∧ normalized d h < b := by
  have sp : 0<Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have squared := Real.sq_sqrt (show 0≤(d:ℝ) by positivity)
  have hpos : 0<(h:ℝ) := by exact_mod_cast hp
  have lower : a*2*Real.sqrt d < 3.141592*h := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,squared]
  have upper : 3.141593*h < b*2*Real.sqrt d := by
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow (b*2) (Real.sqrt d),squared]
  rw [normalized,lt_div_iff₀ (by positivity : 0<2*Real.sqrt d),
    div_lt_iff₀ (by positivity : 0<2*Real.sqrt d)]
  constructor
  · simpa only [mul_assoc] using lower.trans (mul_lt_mul_of_pos_right Real.pi_gt_d6 hpos)
  · exact (mul_lt_mul_of_pos_right Real.pi_lt_d6 hpos).trans
      (by simpa only [mul_assoc] using upper)

/-- All endpoints are exact rationals. The first two intervals coincide and
the last two fit inside a single interval of width 0.00028. -/
theorem controls :
    (2.01368 < normalized 44502761 8552 ∧ normalized 44502761 8552 < 2.01370) ∧
    (2.01368 < normalized 44544809 8556 ∧ normalized 44544809 8556 < 2.01370) ∧
    (0.56742 < normalized (2*44502761) 3408 ∧ normalized (2*44502761) 3408 < 0.56744) ∧
    (0.56716 < normalized (2*44544809) 3408 ∧ normalized (2*44544809) 3408 < 0.56717) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply enclose <;> norm_num

/-- The same pair of approximate L-values yields opposite rounded parities
after rescaling by each public product. -/
theorem same_approximation :
    round (excess 44502761 2.0137 0.5673) = 2990 ∧
    round (excess 44544809 2.0137 0.5673) = 2991 := by
  obtain ⟨⟨l₁,u₁⟩,⟨l₂,u₂⟩,⟨l₃,u₃⟩,l₄,u₄⟩ := controls
  have s : Real.sqrt 2 ≤ 1.415 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have bound (N : ℕ) (size : N ≤ 44544809) : Real.sqrt N*(1+Real.sqrt 2)*0.00014 < Real.pi := by
    have r : Real.sqrt N ≤ 6675 := Real.sqrt_le_iff.mpr ⟨by norm_num,by exact_mod_cast
      (show N ≤ 6675^2 from size.trans (by decide))⟩
    have prod := mul_le_mul r (add_le_add_left s 1) (by positivity) (by norm_num)
    nlinarith only [prod,Real.pi_gt_d6]
  constructor
  · exact equal_budget (exact_excess (by decide : 0<44502761)
      (by decide : (8552:ℤ)+3408=4*2990)) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (bound _ (by decide))
  · exact equal_budget (exact_excess (by decide : 0<44544809)
      (by decide : (8556:ℤ)+3408=4*2991)) (abs_le.mpr ⟨by linarith,by linarith⟩)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (bound _ (by decide))

open private PrimeFactors.DyadicSquareDecisionReadout.two_product
  from PrimeFactors.DyadicSquareDecisionReadout

theorem square_controls :
    IsSquare (2:ZMod 44502761) ∧ ¬IsSquare (2:ZMod 44544809) := by
  change IsSquare (2:ZMod (5503*8087)) ∧ ¬IsSquare (2:ZMod (6571*6779))
  rw [PrimeFactors.DyadicSquareDecisionReadout.two_product (by norm_num : Nat.Prime 5503)
    (by norm_num : Nat.Prime 8087) (by decide) (by decide) (by decide),
    PrimeFactors.DyadicSquareDecisionReadout.two_product (by norm_num : Nat.Prime 6571)
    (by norm_num : Nat.Prime 6779) (by decide) (by decide) (by decide)]
  decide

end
end PrimeFactors.KnownMagnitudeLValues
