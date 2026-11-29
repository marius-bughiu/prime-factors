import PrimeFactors.QuadraticLSeriesPrecision

/-! # Normalized special values at −8

For an odd real primitive quadratic character of true conductor d, Mathlib's
completed functional equation reflects L(−8) to L(9). The signed fundamental
discriminant is −d. A view at level 8N has the same analytic continuation;
the modulus used in the power d^(17/2) is 4N or 8N as appropriate. -/

namespace PrimeFactors.ReflectedQuadraticLValues

open Complex Filter DirichletCharacter QuadraticLSeriesPrecision QuadraticEulerPrefixPopulation
open scoped Topology
open private PrimeFactors.QuadraticLSeriesPrecision.bounded from PrimeFactors.QuadraticLSeriesPrecision
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096
noncomputable section

def conductor (N : ℕ) (eight : Bool) : ℕ := (if eight then 8 else 4)*N

instance {N : ℕ} [NeZero N] (b : Bool) : NeZero (conductor N b) := by
  cases b <;> unfold conductor <;> simp <;> infer_instance

noncomputable def twist (b : Bool) (z : ℤ) : ℤ := if b then ZMod.χ₈' z else ZMod.χ₄ z

/-- The classical primitive fundamental-discriminant character at its own
modulus and its quadratic Gauss-sum sign. The character values, including at
negative arguments, identify it with the Jacobi coefficients. Oddness,
self-duality and its shared analytic continuation are proved below. -/
structure FundamentalInput (N : ℕ) [NeZero N] (b : Bool) where
  χ : DirichletCharacter ℂ (conductor N b)
  values (z : ℤ) : χ z = ((jacobiSym z N * twist b z : ℤ) : ℂ)
  primitive : χ.IsPrimitive
  root_one : rootNumber χ = 1

private theorem on_nat {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b) (n : ℕ) :
    input.χ n = coeff N b n := by
  cases b <;> simpa only [coeff,SmoothedClassNumberTail.character,SmoothedClassNumberTail.sign,
    twist,Bool.false_eq_true,if_false,if_true,Int.cast_natCast,Int.cast_mul,
    Complex.ofReal_mul,Complex.ofReal_intCast] using input.values n

private theorem self_dual {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b) :
    input.χ⁻¹ = input.χ := by
  apply MulChar.IsQuadratic.inv
  intro x
  let z : ℤ := x.val
  have eq : (z:ZMod (conductor N b))=x := by simp [z]
  rw [←eq,input.values]
  have t : twist b z = 0 ∨ twist b z = 1 ∨ twist b z = -1 := by
    cases b
    · exact ZMod.isQuadratic_χ₄ _
    · exact ZMod.isQuadratic_χ₈' _
  rcases jacobiSym.trichotomy z N with h|h|h <;> rcases t with g|g|g <;> simp [h,g]

private theorem odd {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b) (one : N%4=1) :
    input.χ.Odd := by
  have val := input.values (-1)
  have j := jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one one))
  rw [ZMod.χ₄_nat_one_mod_four one] at j
  have t : twist b (-1) = -1 := by
    cases b
    · change ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1
      rw [ZMod.χ₄_int_eq_if_mod_four]
      norm_num
    · change ZMod.χ₈' ((-1 : ℤ) : ZMod 8) = -1
      rw [ZMod.χ₈'_int_eq_if_mod_eight]
      norm_num
  simpa [DirichletCharacter.Odd,j,t] using val

/-- At every point away from the possible pole the common-level continuation
agrees with the character at the true conductor. -/
theorem same_continuation {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b)
    {s : ℂ} (hs : s ≠ 1) : (dirichlet N b).LFunction s = input.χ.LFunction s := by
  have connected : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have regular {d : ℕ} [NeZero d] (c : DirichletCharacter ℂ d) :
      AnalyticOnNhd ℂ c.LFunction ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun t ht => (differentiableAt_LFunction _ _ (.inl ht)).differentiableWithinAt) isOpen_compl_singleton
  apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (regular (dirichlet N b))
    (regular input.χ) connected (by norm_num : (2:ℂ)∈({1}ᶜ : Set ℂ)) _ hs
  apply eventually_of_mem ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
    (by norm_num : 1<(2:ℂ).re))
  intro t (ht : 1<t.re)
  rw [actual_function N b ht, LFunction_eq_LSeries _ ht]
  apply congrArg (fun f => LSeries f t)
  exact funext fun n => (on_nat input n).symm

private theorem gamma_negative : Gammaℝ (-7) = 16*(Real.pi:ℂ)^4/105 := by
  have back (t : ℂ) (nz : t ≠ 0) : Gammaℝ t = Gammaℝ (t+2)*2*Real.pi/t := by
    rw [Gammaℝ_add_two nz]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,nz]
    ring
  rw [back (-7) (by norm_num)]
  norm_num only [show (-7:ℂ)+2 = -5 by norm_num]
  rw [back (-5) (by norm_num)]
  norm_num only [show (-5:ℂ)+2 = -3 by norm_num]
  rw [back (-3) (by norm_num)]
  norm_num only [show (-3:ℂ)+2 = -1 by norm_num]
  rw [back (-1) (by norm_num)]
  norm_num [Gammaℝ_one]
  ring

private theorem gamma_positive : Gammaℝ 10 = 24/(Real.pi:ℂ)^5 := by
  have two : Gammaℝ 2 = 1/(Real.pi:ℂ) := by
    rw [Gammaℝ_def]
    norm_num [Complex.cpow_neg_one]
  rw [show (10:ℂ)=8+2 by norm_num,Gammaℝ_add_two (by norm_num),
    show (8:ℂ)=6+2 by norm_num,Gammaℝ_add_two (by norm_num),
    show (6:ℂ)=4+2 by norm_num,Gammaℝ_add_two (by norm_num),
    show (4:ℂ)=2+2 by norm_num,Gammaℝ_add_two (by norm_num),two]
  ring

/-- The multiplier undoing the normalization. Its variable input is only the
positive public conductor. -/
def scale (d : ℕ) : ℂ := 315*(d:ℂ)^((17:ℂ)/2)/(2*(Real.pi:ℂ)^9)

/-- Specializing the primitive functional equation and simplifying both
Archimedean factors gives the exact normalized ordinary L-value. -/
theorem reflect {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b) (one : N%4=1) :
    (dirichlet N b).LFunction (-8) / scale (conductor N b) = LSeries (coeff N b) 9 := by
  have fe := input.primitive.completedLFunction_one_sub (9:ℂ)
  rw [input.root_one,self_dual input, mul_one,
    show (1:ℂ)-9 = -8 by norm_num,show (9:ℂ)-1/2=17/2 by norm_num] at fe
  have g₁ := LFunction_eq_completed_div_gammaFactor input.χ (-8) (.inl (by norm_num))
  have g₂ := LFunction_eq_completed_div_gammaFactor input.χ 9 (.inl (by norm_num))
  rw [(odd input one).gammaFactor_def,show (-8:ℂ)+1 = -7 by norm_num,gamma_negative] at g₁
  rw [(odd input one).gammaFactor_def,show (9:ℂ)+1 = 10 by norm_num,gamma_positive] at g₂
  rw [same_continuation input (by norm_num),←actual_function N b (by norm_num),
    same_continuation input (by norm_num),g₁,fe,g₂]
  have pn := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have dn : ((conductor N b:ℕ):ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have power : ((conductor N b:ℕ):ℂ)^((17:ℂ)/2)≠0 := Complex.cpow_ne_zero_iff.mpr (Or.inl dn)
  unfold scale
  field_simp [pn,power]
  ring

/-- The reflected site itself cannot be a zero. -/
theorem reflected_ne_zero {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b)
    (one : N%4=1) : (dirichlet N b).LFunction (-8) ≠ 0 := by
  intro zero
  have value := reflect input one
  rw [zero,zero_div,←actual_function N b (by norm_num),
    LFunction_eq_LSeries _ (by norm_num : 1<(9:ℂ).re)] at value
  exact LSeries_ne_zero_of_one_lt_re (dirichlet N b) (by norm_num : 1<(9:ℂ).re) value.symm

private theorem prefix_bound {B N a : ℕ} [NeZero N] (bp : 0<B)
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (mem : N∈matchingProducts (sites B) a)
    (b : Bool) (input : FundamentalInput N b) :
    ‖(dirichlet N b).LFunction (-8) / scale (conductor N b) - LSeries (coeff 1 b) 9‖
      ≤ 2/(8*(B:ℝ)^8) := by
  have mod8 : N%9240=1 := (readings (L:=sites B) (fun l h => (Finset.mem_filter.mp h).2.1) ha mem).1
  rw [reflect input (by omega)]
  exact tail (f:=coeff N b) (g:=coeff 1 b) (B:=B) (k:=8) (s:=(9:ℂ))
    bp (by decide) (by norm_num) (PrimeFactors.QuadraticLSeriesPrecision.bounded _ _)
    (PrimeFactors.QuadraticLSeriesPrecision.bounded _ _) (fun _ small => coefficient_prefix ha mem b small)

attribute [local irreducible] matchingProducts sites

/-- On every product with the reviewed prefix of split primes, the reflected
special value falls in the same radius-2⁻⁹⁸ disk for its chosen branch. -/
theorem at_negative_eight {N a : ℕ} [NeZero N] (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7)
    (mem : N∈matchingProducts (sites 4096) a) (b : Bool) (input : FundamentalInput N b) :
    ‖(dirichlet N b).LFunction (-8) / scale (conductor N b) - LSeries (coeff 1 b) 9‖
      ≤ 1/(2:ℝ)^98 :=
  (prefix_bound (B:=4096) (by decide) ha mem b input).trans (by norm_num)

/-- Squaring the scale reduces its conductor dependence to an integral power. -/
theorem squared_scale (d : ℕ) :
    scale d^2 = (315/(2*(Real.pi:ℂ)^9))^2*(d:ℂ)^17 := by
  have pow2 : ((d:ℂ)^((17:ℂ)/2))^2 = (d:ℂ)^17 := by
    rw [←Complex.cpow_mul_nat]
    norm_num
  unfold scale
  rw [show 315*(d:ℂ)^((17:ℂ)/2)/(2*(Real.pi:ℂ)^9) =
    (315/(2*(Real.pi:ℂ)^9))*(d:ℂ)^((17:ℂ)/2) by ring, mul_pow,pow2]

theorem squared_ratio {d m : ℕ} [NeZero d] [NeZero m] (x y : ℂ) :
    ((y/scale m)/(x/scale d))^2 = (y/x)^2*(d:ℂ)^17/(m:ℂ)^17 := by
  by_cases hx : x=0
  · simp [hx]
  rw [div_pow,div_pow,div_pow,squared_scale,squared_scale]
  have dz : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have mz : (m:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  field_simp [hx,dz,mz,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

/-- Exact integer checks for the four Bernoulli values in the accompanying
reproducer. Both raw ratios exceed nine while the normalized ratios lie
strictly between one and 1 + 1/39000000. -/
theorem ratio_controls :
    let compare := fun (x y : ℕ) => 9*x < y ∧ x^2*209^17 < y^2*161^17 ∧
      (39000000*y)^2*161^17 < (39000001*x)^2*209^17
    compare 3967197886791200034960 36450824833902398656980 ∧
    compare 1436131649170876935298696 13195253854357976993707336 := by decide +kernel

/-- Both odd primitive characters vanish at the adjacent trivial zero
−7; it carries no ordinary-value distinction. -/
theorem at_negative_seven {N : ℕ} [NeZero N] {b : Bool} (input : FundamentalInput N b)
    (one : N%4=1) : (dirichlet N b).LFunction (-7) = 0 := by
  rw [same_continuation input (by norm_num)]
  convert (odd input one).LFunction_neg_two_mul_nat_sub_one 3 using 1
  norm_num

end
end PrimeFactors.ReflectedQuadraticLValues
