import PrimeFactors.CharacterWindowMoment

/-! A rectangular smoothing bound from the full-period character energy. -/
namespace PrimeFactors.SmoothedJacobi

open Finset
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem affine_inj {step : ZMod d} (hs : IsUnit step) (s : ZMod d)
    {n : ℕ} (le : n ≤ d) :
    Set.InjOn (fun i : ℕ => s + step*i) (range n : Finset ℕ) := by
  intro i hi j hj eq
  have small : i < d := (mem_range.mp hi).trans_le le
  have other : j < d := (mem_range.mp hj).trans_le le
  have same : (i : ZMod d) = j := hs.mul_right_inj.mp (add_left_cancel eq)
  simpa only [ZMod.val_natCast_of_lt small,ZMod.val_natCast_of_lt other]
    using congrArg ZMod.val same

private theorem full (chi : ZMod d → ℤ) (zero : ∑ x, chi x = 0)
    (s step : ZMod d) (hs : IsUnit step) :
    ∑ i ∈ range d, chi (s + step*i) = 0 := by
  have inj := affine_inj hs s (le_refl d)
  have cover : (range d).image (fun i : ℕ => s+step*i) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn inj,card_range,ZMod.card]
  rw [←sum_image inj,cover]
  exact zero

private def path (s step : ZMod d) (n : ℕ) :=
  (range (n%d)).image fun i : ℕ => s+step*i

omit [NeZero d] in
private theorem path_size (s step : ZMod d) (n : ℕ) : (path s step n).card ≤ n := by
  unfold path
  exact card_image_le.trans (by rw [card_range]; exact Nat.mod_le _ _)

/-- Strip all complete periods before treating the remaining block as a set.
The external translate v is not part of the resulting set. -/
private theorem trim (chi : ZMod d → ℤ) (zero : ∑ x, chi x = 0)
    (v s step : ZMod d) (hs : IsUnit step) (n : ℕ) :
    ∑ i ∈ range n, chi (v+(s+step*i)) = ∑ x ∈ path s step n, chi (v+x) := by
  let f (i : ℕ) := chi (v+(s+step*i))
  have more (k : ℕ) : ∑ i ∈ range (k+d), f i = ∑ i ∈ range k, f i := by
    rw [sum_range_add]
    have tail : ∑ i ∈ range d, f (k+i) = 0 := by
      simpa only [f,Nat.cast_add,mul_add,add_assoc] using full chi zero (v+(s+step*k)) step hs
    rw [tail,add_zero]
  have peel (a q : ℕ) : ∑ i ∈ range (a+d*q), f i = ∑ i ∈ range a, f i := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ,←Nat.add_assoc,more,ih]
  have inj := affine_inj hs s (Nat.mod_lt n (NeZero.pos d)).le
  rw [path,sum_image inj]
  simpa only [Nat.mod_add_div,f] using peel (n%d) (n/d)

/-- Character energy applied to the indicator of the second set and then
restricted to the first set. Neither set has to be an interval. -/
theorem set_box (chi : ZMod d → ℤ)
    (energy : ∀ f : ZMod d → ℤ, ∑ y, (∑ x, f x * chi (y+x))^2 ≤
      (d:ℤ)*∑ x, (f x)^2) (X Y : Finset (ZMod d)) :
    (∑ x ∈ X, ∑ y ∈ Y, chi (x+y))^2 ≤ (d:ℤ)*X.card*Y.card := by
  classical
  let f (x : ZMod d) : ℤ := if x ∈ Y then 1 else 0
  let g (x : ZMod d) := ∑ y ∈ Y, chi (x+y)
  have point (y : ZMod d) : (∑ x, f x * chi (y+x)) = g y := by
    simp [f,g,ite_mul,←sum_filter]
  have mass : (∑ x, (f x)^2) = (Y.card : ℤ) := by
    simp [f,ite_pow,←sum_filter]
  have e := energy f
  simp_rw [point,mass] at e
  have cs : (∑ x ∈ X, g x)^2 ≤ (X.card:ℤ)*∑ x ∈ X, (g x)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℤ)) g
  have sub : ∑ x ∈ X, (g x)^2 ≤ ∑ x, (g x)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  exact cs.trans ((mul_le_mul_of_nonneg_left (sub.trans e) (Int.natCast_nonneg X.card)).trans_eq
    (by ring))

/-- The box may be longer than a full period in either direction. A unit
step preserves the energy estimate, and complete periods have mean zero. -/
theorem box (chi : ZMod d → ℤ) (zero : ∑ x, chi x = 0)
    (energy : ∀ f : ZMod d → ℤ, ∑ y, (∑ x, f x * chi (y+x))^2 ≤
      (d:ℤ)*∑ x, (f x)^2) (s step : ZMod d) (hs : IsUnit step) (A B : ℕ) :
    (∑ x ∈ range A, ∑ y ∈ range B, chi (s + step * ((x:ZMod d) + y)))^2 ≤
      (d:ℤ)*A*B := by
  let X := path s step A
  let Y := path 0 step B
  have inner (x : ℕ) :
      ∑ y ∈ range B, chi (s+step*((x:ZMod d)+y)) = ∑ y ∈ Y, chi (s+step*x+y) := by
    simpa only [Y,zero_add,mul_add,add_assoc] using trim chi zero (s+step*x) 0 step hs B
  have outer (y : ZMod d) :
      ∑ x ∈ range A, chi (s+step*x+y) = ∑ x ∈ X, chi (x+y) := by
    simpa only [X,add_comm y] using trim chi zero y s step hs A
  simp_rw [inner]
  rw [sum_comm]
  simp_rw [outer]
  rw [sum_comm]
  apply (set_box chi energy X Y).trans
  have x : (X.card:ℤ) ≤ A := by exact_mod_cast path_size s step A
  have y : (Y.card:ℤ) ≤ B := by exact_mod_cast path_size 0 step B
  exact mul_le_mul (mul_le_mul_of_nonneg_left x (by positivity)) y (by positivity) (by positivity)

end PrimeFactors.SmoothedJacobi
