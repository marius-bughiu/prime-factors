import PrimeFactors.JacobiEnergy

/-! A bilinear energy bound for integer coordinates of fourth and sixth roots.
We represent a complex number by u + v√(-k), for k=1 or k=3, without a normalizing divisor. -/
namespace PrimeFactors.TiltedPhaseEnergy
open Finset
variable {α : Type} [Fintype α]

private def repeatPair (k : ℤ) (x y : α → ℤ) (p : α × Fin 4) : ℤ :=
  if p.2 = 0 then x p.1 else if (p.2.val:ℤ) ≤ k then y p.1 else 0

private theorem expand {k : ℤ} (hk : k=1 ∨ k=3) (x y u v : α → ℤ) :
    (∑ p, repeatPair k x y p * repeatPair k u v p) = ∑ i, (x i*u i+k*y i*v i) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rcases hk with rfl|rfl <;> norm_num [Fin.sum_univ_succ, repeatPair]
  ring

private theorem cauchy {k : ℤ} (hk : k=1 ∨ k=3) (x y u v : α → ℤ) :
    (∑ i, (x i*u i+k*y i*v i))^2 ≤
      (∑ i, (x i^2+k*y i^2))*(∑ i, (u i^2+k*v i^2)) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (repeatPair k x y) (repeatPair k u v)
  simp only [sq, expand hk] at h ⊢
  simp only [mul_assoc] at h ⊢
  exact h

/-- Bessel's inequality for the two orthogonal coordinates of the product. -/
theorem product {k : ℤ} (hk : k=1 ∨ k=3) (x y u v : α → ℤ) :
    (∑ i, (x i*u i-k*y i*v i))^2 + k*(∑ i, (x i*v i+y i*u i))^2 ≤
      (∑ i, (x i^2+k*y i^2))*(∑ i, (u i^2+k*v i^2)) := by
  have kp : 0 < k := by omega
  let r := ∑ i, (x i*u i-k*y i*v i)
  let t := ∑ i, (x i*v i+y i*u i)
  let a := fun i => r*u i+k*t*v i
  let b := fun i => t*u i-r*v i
  have inner : (∑ i, (x i*a i+k*y i*b i)) = r^2+k*t^2 := by
    calc
      _ = ∑ i, (r*(x i*u i-k*y i*v i)+k*t*(x i*v i+y i*u i)) := by
        refine sum_congr rfl fun i _ => ?_
        dsimp [a,b]
        ring
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; unfold r t; ring
  have norm : (∑ i, (a i^2+k*b i^2)) = (r^2+k*t^2)*(∑ i, (u i^2+k*v i^2)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    dsimp [a,b]
    ring
  have bound := cauchy hk x y a b
  rw [inner,norm] at bound
  change r^2+k*t^2 ≤ _
  rcases (show 0 ≤ r^2+k*t^2 by positivity).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (sum_nonneg fun _ _ => by positivity) (sum_nonneg fun _ _ => by positivity)
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [bound]

open ReciprocalSumCharacter

/-- Fold the two boxes into residue weights first. The Jacobi estimate
then applies to the two real coordinates independently. -/
theorem bilinear {k : ℤ} (hk : k=1 ∨ k=3) {d : ℕ} [NeZero d] (large : 1 < d) (odd : Odd d) (sf : Squarefree d)
    (x y a b : ZMod d → ℤ) (X Y : ℤ)
    (left : ∑ i, (x i^2+k*y i^2) ≤ X) (right : ∑ i, (a i^2+k*b i^2) ≤ Y) :
    let u := fun i => ∑ j, a j * sign (i+j)
    let v := fun i => ∑ j, b j * sign (i+j)
    (∑ i, (x i*u i-k*y i*v i))^2 + k*(∑ i, (x i*v i+y i*u i))^2 ≤ X*((d:ℤ)*Y) := by
  have kp : 0 < k := by omega
  intro u v
  have good := (JacobiEnergy.squarefree large odd sf).2
  have xpos : 0 ≤ X := le_trans (sum_nonneg fun _ _ => by positivity) left
  apply (product hk x y u v).trans
  apply mul_le_mul left _ (sum_nonneg fun _ _ => by positivity) xpos
  rw [sum_add_distrib, ← mul_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left right (show 0 ≤ (d:ℤ) by positivity))
  rw [sum_add_distrib, ← mul_sum]
  dsimp only [u,v]
  linarith only [good a, mul_le_mul_of_nonneg_left (good b) kp.le]

/-- The two intervals cannot both pay the worst sixth-root penalty.
For a short second interval its residues are distinct. Otherwise the
first interval's mass is at most 16 per residue. -/
theorem mixed {X Y A J d h : ℤ} (xp : 0 ≤ X) (yp : 0 ≤ Y) (jp : 0 ≤ J)
    (hp : 3 ≤ h) (size : A ≤ (h+1)*J)
    (long : X ≤ 6*A) (cap : X ≤ 16*d)
    (short : Y ≤ 6*J) (distinct : J ≤ d → Y ≤ 4*J) :
    X*Y ≤ 24*(h+1)*J^2 := by
  by_cases small : J ≤ d
  · have u : X ≤ 6*((h+1)*J) := by linarith
    exact (mul_le_mul u (distinct small) yp (xp.trans u)).trans_eq (by ring)
  · have u : X ≤ 4*((h+1)*J) := by nlinarith
    exact (mul_le_mul u short yp (xp.trans u)).trans_eq (by ring)

end PrimeFactors.TiltedPhaseEnergy
