import PrimeFactors.WedgeParitySupport
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Size of the higher prime-power correction in the strict wedge

The contribution of all levels starting with cubes, with both square
scales included, is strictly less than four times the square root of the
positive cutoff. The estimate holds for the full integer correction before
reducing its parity. -/

namespace PrimeFactors.WedgePrimePowerTail
open Finset WedgeParitySupport Real

private theorem row_le (D j : ℕ) {p : ℕ} (pp : 0<p) :
    ((D/p^j).sqrt:ℝ) ≤ √(D:ℝ)/(√(p:ℝ))^j := by
  let y := (D/p^j).sqrt
  have nat : y^2*p^j ≤ D :=
    (Nat.le_div_iff_mul_le (pow_pos pp _)).mp (Nat.sqrt_le' _)
  have sq : ((y:ℝ)*(√(p:ℝ))^j)^2 ≤ (√(D:ℝ))^2 := by
    rw [mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt (Nat.cast_nonneg p),
      Real.sq_sqrt (Nat.cast_nonneg D)]
    exact_mod_cast nat
  exact (le_div_iff₀ (by positivity)).mpr ((sq_le_sq₀ (by positivity) (by positivity)).mp sq)

private theorem per_prime (D J : ℕ) {p : ℕ} (pp : 5≤p) :
    (∑ j∈Icc 3 J, ((D/p^j).sqrt:ℝ)) ≤ (2*√(D:ℝ))/(√(p:ℝ))^3 := by
  let x := √(p:ℝ)
  have xp : 0<x := by dsimp [x]; positivity
  have x2 : 2≤x := by
    apply (sq_le_sq₀ (by norm_num) xp.le).mp
    rw [show x^2=(p:ℝ) from Real.sq_sqrt (Nat.cast_nonneg p)]
    exact_mod_cast (show 2^2≤p by omega)
  calc
    _ ≤ ∑ j∈Icc 3 J, √(D:ℝ)/x^j :=
      sum_le_sum (fun j _ => row_le D j (by omega))
    _ = ∑ i∈range (J+1-3), (√(D:ℝ)/x^3)*(1/x)^i := by
      rw [←Nat.Ico_succ_right, sum_Ico_eq_sum_range]
      apply sum_congr rfl
      intro i _
      rw [pow_add,div_pow,one_pow]
      ring
    _ ≤ (√(D:ℝ)/x^3)*2 := by
      rw [←mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply le_trans _ (sum_geometric_two_le (J+1-3))
      apply sum_le_sum
      intro i _
      gcongr
    _ = _ := by dsimp [x]; ring

/-- Each k≥5 is charged to the difference of the reciprocal square roots
at k−1 and k. The resulting upper bound telescopes from k=5 onward. -/
private theorem reciprocal_step (k : ℕ) (hk : 4≤k) :
    1/(√((k+1:ℕ):ℝ))^3 ≤ 2/√(k:ℝ)-2/√((k+1:ℕ):ℝ) := by
  let x := √((k+1:ℕ):ℝ)
  let y := √(k:ℝ)
  have yp : 0<y := by dsimp [y]; positivity
  have xp : 0<x := by dsimp [x]; positivity
  have xy : y≤x := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have edge : (x-y)*(x+y)=1 := by
    have xx := Real.sq_sqrt (Nat.cast_nonneg (k+1))
    have yy := Real.sq_sqrt (Nat.cast_nonneg k)
    push_cast at xx
    dsimp [x,y]
    push_cast
    nlinarith
  change 1/x^3 ≤ 2/y-2/x
  have key : y*(x+y) ≤ 2*x^2 := by
    have yy : y^2 ≤ x^2 := (sq_le_sq₀ yp.le xp.le).mpr xy
    nlinarith only [mul_le_mul_of_nonneg_right xy xp.le,yy]
  have scaled := mul_le_mul_of_nonneg_right key (sub_nonneg.mpr xy)
  have cleanup : y*(x+y)*(x-y)=y := by rw [mul_assoc,mul_comm (x+y),edge,mul_one]
  rw [cleanup] at scaled
  calc
    1/x^3 ≤ (2*(x-y))/(y*x) := by
      apply (div_le_div_iff₀ (pow_pos xp 3) (mul_pos yp xp)).mpr
      nlinarith only [mul_le_mul_of_nonneg_right scaled xp.le]
    _ = _ := by field_simp; ring

private theorem reciprocal_sum (D : ℕ) :
    ∑ p∈splitPrimes D, 1/(√(p:ℝ))^3 ≤ 1 := by
  have total (k : ℕ) (hk : 4≤k) :
      (∑ n∈Icc 5 k, 1/(√(n:ℝ))^3) + 2/√(k:ℝ) ≤ 1 := by
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega : 5≤k+1)]
      linarith only [ih,reciprocal_step k hk]
  have sub : splitPrimes D ⊆ Icc 5 (max 4 D) := by
    intro p hp
    obtain ⟨within,prime,split⟩ := mem_filter.mp hp
    have lo := prime.two_le
    exact mem_Icc.mpr ⟨by omega,(mem_Icc.mp within).2.trans (le_max_right _ _)⟩
  have all := total (max 4 D) (le_max_left _ _)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (by linarith only [all,show (0:ℝ)≤2/√((max 4 D:ℕ):ℝ) by positivity])

private theorem one_scale (D E J : ℕ) :
    (∑ p∈splitPrimes E, ∑ j∈Icc 3 J, ((D/p^j).sqrt:ℝ)) ≤ 2*√(D:ℝ) := by
  calc
    _ ≤ ∑ p∈splitPrimes E, (2*√(D:ℝ))*(1/(√(p:ℝ))^3) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_,prime,split⟩ := mem_filter.mp hp
      have lo := prime.two_le
      simpa only [mul_one_div] using per_prime D J (p:=p) (by omega)
    _ = (2*√(D:ℝ))*∑ p∈splitPrimes E, 1/(√(p:ℝ))^3 := (mul_sum ..).symm
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (reciprocal_sum E) (by positivity : 0≤2*√(D:ℝ))

/-- A uniform bound on all levels j≥3, hence also on the subfamily of higher
odd powers. Exponent two remains part of the explicit square correction. -/
theorem higher_levels {D : ℕ} (pos : 0<D) (J : ℕ) :
    ((∑ p∈splitPrimes D, ∑ j∈Icc 3 J, ((D/p^j).sqrt + ((D/p^j)/2).sqrt) : ℕ):ℝ) < 4*√(D:ℝ) := by
  push_cast
  have eq (p j : ℕ) : (D/p^j)/2=(D/2)/p^j := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm]
  simp_rw [eq,sum_add_distrib]
  have gain : √((D/2:ℕ):ℝ) < √(D:ℝ) :=
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast (show D/2<D by omega))
  linarith only [one_scale D D J,one_scale (D/2) D J,gain]

end PrimeFactors.WedgePrimePowerTail
