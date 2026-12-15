import PrimeFactors.FermatFrontier

/-! A certificate for the error in the two-division Fermat jump. The input
R advances the old root r to one below the next discriminant. -/
namespace PrimeFactors.FermatJumpError

open FermatFrontier

/-- Upper estimate of the increment, also used in the jump denominator. -/
def upper (r R w : ℕ) := min w (R / (2*r+1))

private theorem increment_bounds {r R w d : ℕ} (big : 2*r+1 ≤ R) (cap : R ≤ w^2)
    (root : (r^2+R+1).sqrt = r+d) :
    1 ≤ d ∧ d ≤ upper r R w ∧ d*(2*r+d) ≤ R+1 := by
  have pos : r+1 ≤ (r^2+R+1).sqrt := Nat.le_sqrt'.mpr (by nlinarith only [big])
  have dp : 1 ≤ d := by omega
  have fit : (r+d)^2 ≤ r^2+R+1 := Nat.le_sqrt'.mp root.ge
  have prod : d*(2*r+d) ≤ R+1 := by nlinarith only [fit]
  have dw : d ≤ w := by
    by_contra! h
    have wp : 0 < w := by
      by_contra! zero
      rw [show w=0 by omega] at cap
      norm_num at cap
      omega
    have cmp := Nat.pow_le_pow_left (show w+1 ≤ d by omega) 2
    nlinarith only [cmp,prod,cap,wp,Nat.zero_le (d*r)]
  refine ⟨dp,le_min dw ?_,prod⟩
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  by_cases one : d=1
  · simpa only [one,one_mul] using big
  · nlinarith only [prod,dp,Nat.mul_le_mul_left d (show 2 ≤ d by omega)]

/-- Multiplying u(2r+1) ≤ R by d and using R ≥ d(2r+d) on the
remaining 2r+1−d copies of R leaves at most a cubic error. -/
private theorem cubic {r R u d : ℕ} (fit : d*(2*r+d) ≤ R)
    (low : d ≤ u) (small : u ≤ 2*r+1) (div : u*(2*r+1) ≤ R) :
    (2*r+1)*(d*(2*r+u))+d^2 ≤ (2*r+1)*R+u^3 := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (low.trans small)
  have bound : (2*r+1)*(d*(2*r+u))+d^2 ≤ (2*r+1)*R+d^3 := by
    have htR := congrArg (· * R) ht
    have htd := congrArg (· * (d*(2*r+d))) ht
    nlinarith only [htR,htd,Nat.mul_le_mul_left t fit,Nat.mul_le_mul_left d div]
  exact bound.trans (Nat.add_le_add_left (Nat.pow_le_pow_left low 3) _)

/-- A public budget B bounds the missing increments even at the next
discriminant. Retaining d² in the cubic inequality pays for the extra unit. -/
theorem jump_error {r R w B : ℕ} (big : 2*r+1 ≤ R) (cap : R ≤ w^2)
    (small : upper r R w ≤ 2*r+1)
    (budget : (upper r R w)^3 ≤ (2*r+1)*(B*(2*r+upper r R w))) :
    r + jump r R w ≤ (r^2+R).sqrt ∧ (r^2+R+1).sqrt ≤ r + jump r R w + B := by
  have lower := Nat.le_sqrt'.mpr (jump_le big cap)
  refine ⟨lower,?_⟩
  have mono : (r^2+R).sqrt ≤ (r^2+R+1).sqrt := Nat.sqrt_le_sqrt (Nat.le_succ _)
  obtain ⟨d,root⟩ := Nat.exists_eq_add_of_le (show r ≤ (r^2+R+1).sqrt by omega)
  obtain ⟨dp,du,fit⟩ := increment_bounds big cap root
  let u := upper r R w
  have div : u*(2*r+1) ≤ R := (Nat.le_div_iff_mul_le (by omega)).mp (min_le_right ..)
  have cp : 0 < 2*r+u := by dsimp [u]; omega
  have rem : R < (jump r R w+1)*(2*r+u) :=
    (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self _)
  by_contra large
  rw [root] at large
  have gap : jump r R w + 1 + B ≤ d := by omega
  have exceed : R+B*(2*r+u) < d*(2*r+u) := by
    have m := Nat.mul_le_mul_right (2*r+u) gap
    rw [add_mul] at m
    exact (Nat.add_lt_add_right rem _).trans_le m
  have cost := Nat.mul_le_mul_left (2*r+1)
    (show R+1+B*(2*r+u) ≤ d*(2*r+u) by omega)
  rw [mul_add (2*r+1) (R+1)] at cost
  have bound := cubic fit du small (div.trans (Nat.le_succ _))
  change u^3 ≤ (2*r+1)*(B*(2*r+u)) at budget
  change (2*r+1)*(d*(2*r+u))+d^2 ≤ (2*r+1)*(R+1)+u^3 at bound
  have positive := Nat.pow_pos dp (n:=2)
  omega

/-- One comparison against the next possible square corrects a one-step error. -/
def corrected (r R w : ℕ) :=
  let x := r+jump r R w
  if (x+1)^2 ≤ r^2+R then x+1 else x

theorem corrected_eq {r R w : ℕ} (big : 2*r+1 ≤ R) (cap : R ≤ w^2)
    (small : upper r R w ≤ 2*r+1)
    (budget : (upper r R w)^3 ≤ (2*r+1)*(2*r+upper r R w)) :
    corrected r R w = (r^2+R).sqrt := by
  obtain ⟨low,next⟩ := jump_error (B:=1) big cap small (by simpa using budget)
  have high := (Nat.sqrt_le_sqrt (Nat.le_succ (r^2+R))).trans next
  simp only [corrected,←Nat.le_sqrt']
  split <;> omega

end PrimeFactors.FermatJumpError
