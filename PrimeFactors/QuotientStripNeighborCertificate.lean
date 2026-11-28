import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-!
# When two weighted sums certify the integer product

Two integer linear forms with determinant ±1 encode the factor coordinates
bijectively. A modular square proposes the second sum for a given first sum.
Public bounds on the entire rectangle can force every modular lift to have
the exact integer product.
-/

namespace PrimeFactors.QuotientStripNeighborCertificate

/-- Integer inverse in either orientation of a unimodular matrix. -/
def coordX (a b u v z w : ℤ) := (a*v-b*u)*(v*z-b*w)
def coordY (a b u v z w : ℤ) := (a*v-b*u)*(a*w-u*z)

theorem inverse {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (z w : ℤ) :
    a*coordX a b u v z w+b*coordY a b u v z w=z ∧
    u*coordX a b u v z w+v*coordY a b u v z w=w := by
  unfold coordX coordY
  constructor <;> first | linear_combination z*unit | linear_combination w*unit

theorem recovers {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (x y : ℤ) :
    coordX a b u v (a*x+b*y) (u*x+v*y)=x ∧
    coordY a b u v (a*x+b*y) (u*x+v*y)=y := by
  unfold coordX coordY
  constructor <;> first | linear_combination x*unit | linear_combination y*unit

/-- This signed difference uses the two row sums and requires no square root. -/
def projectedGap (a b u v z w : ℤ) := 2*(a*b)*w-(a*v+b*u)*z

theorem gap_identity {a b u v : ℤ} (unit : (a*v-b*u)^2=1) (z w : ℤ) :
    4*(a*b)*(coordX a b u v z w*coordY a b u v z w)
      =z^2-(projectedGap a b u v z w)^2 := by
  unfold projectedGap coordX coordY
  linear_combination (4*(a*b)*(v*z-b*w)*(a*w-u*z)+z^2)*unit

/-- If the modular table supplies a square root with a given sign and the
second weighted sum satisfies its linear congruence, its inverse coordinates
have the correct product residue. -/
theorem residue {a b u v N P z w g : ℤ} (unit : (a*v-b*u)^2=1) (pp : 0<P)
    (cop : Int.gcd P (4*(a*b))=1)
    (square : g^2 ≡ z^2-4*(a*b)*N [ZMOD P])
    (orientation : projectedGap a b u v z w ≡ g [ZMOD P]) :
    coordX a b u v z w * coordY a b u v z w ≡ N [ZMOD P] := by
  have gap := (orientation.pow 2).trans square
  have scale : 4*(a*b)*(coordX a b u v z w*coordY a b u v z w) ≡ 4*(a*b)*N [ZMOD P] := by
    rw [gap_identity unit]
    have comp := (Int.ModEq.refl (z^2)).sub gap
    simpa only [sub_sub_cancel] using comp
  simpa only [cop, Nat.cast_one,Int.ediv_one] using Int.ModEq.cancel_left_div_gcd pp scale

/-- The minimum and maximum magnitudes attained by any element of a closed
interval containing g. -/
def lowerAbs (l h : ℤ) := max 0 (max l (-h))
noncomputable def upperAbs (l h : ℤ) := max |l| |h|

theorem abs_bounds {l h g : ℤ} (lo : l≤g) (hi : g≤h) :
    lowerAbs l h≤|g| ∧ |g|≤upperAbs l h := by
  constructor
  · exact max_le (abs_nonneg _) (max_le (lo.trans (le_abs_self _))
      ((neg_le_neg hi).trans (neg_le_abs _)))
  · apply abs_le.mpr
    refine ⟨?_,hi.trans ((le_abs_self h).trans (le_max_right ..))⟩
    have min := (neg_le_abs l).trans (le_max_left |l| |h|)
    dsimp [upperAbs]
    omega

/-- Strict endpoints matter. A different congruent integer can occur at
N−M or N+M. -/
theorem exact_of_modEq {N M product : ℤ} (mp : 0<M) (same : product ≡ N [ZMOD M])
    (low : N-M<product) (high : product<N+M) : product=N := by
  obtain ⟨j,eqn⟩ := same.dvd
  rcases lt_trichotomy j 0 with neg|zero|pos
  · have negone : j≤-1 := by omega
    have le := mul_le_mul_of_nonneg_left negone mp.le
    nlinarith only [le,eqn,high]
  · rw [zero,mul_zero] at eqn; omega
  · have one : 1≤j := pos
    have le := mul_le_mul_of_nonneg_left one mp.le
    nlinarith only [le,eqn,low]

/-- One public pair of inequalities certifies all congruent integer lifts
in the rectangle, whenever they exist. The tight gap interval at a fixed
first sum is also obtained by taking both first-sum endpoints equal. -/
theorem rectangle_exact {a b u v N M zl zh wl wh z w : ℤ}
    (unit : (a*v-b*u)^2=1) (kp : 0<a*b) (sp : 0≤a*v+b*u)
    (mp : 0<M) (zp : 0≤zl) (zlo : zl≤z) (zhi : z≤zh) (wlo : wl≤w) (whi : w≤wh)
    (modular : coordX a b u v z w*coordY a b u v z w ≡ N [ZMOD M])
    (low : 4*(a*b)*(N-M)<zl^2-(upperAbs (projectedGap a b u v zh wl)
      (projectedGap a b u v zl wh))^2)
    (high : zh^2-(lowerAbs (projectedGap a b u v zh wl)
      (projectedGap a b u v zl wh))^2<4*(a*b)*(N+M)) :
    coordX a b u v z w*coordY a b u v z w=N := by
  let g := projectedGap a b u v z w
  let l := projectedGap a b u v zh wl
  let h := projectedGap a b u v zl wh
  have left : l≤g := sub_le_sub (mul_le_mul_of_nonneg_left wlo (by omega : 0≤2*(a*b)))
    (mul_le_mul_of_nonneg_left zhi sp)
  have right : g≤h := sub_le_sub (mul_le_mul_of_nonneg_left whi (by omega : 0≤2*(a*b)))
    (mul_le_mul_of_nonneg_left zlo sp)
  obtain ⟨gl,gh⟩ := abs_bounds left right
  have gslo := pow_le_pow_left₀ (le_max_left 0 (max l (-h))) gl 2
  have gshi := pow_le_pow_left₀ (abs_nonneg g) gh 2
  rw [sq_abs] at gslo gshi
  change 4*(a*b)*(N-M)<zl^2-(upperAbs l h)^2 at low
  change zh^2-(lowerAbs l h)^2<4*(a*b)*(N+M) at high
  change (lowerAbs l h)^2≤g^2 at gslo
  have id := gap_identity unit z w
  change 4*(a*b)*(coordX a b u v z w*coordY a b u v z w)=z^2-g^2 at id
  apply exact_of_modEq mp modular
  · apply lt_of_mul_lt_mul_left (a:=4*(a*b)) _ (by omega)
    linarith only [low,gshi,id,pow_le_pow_left₀ zp zlo 2]
  · apply lt_of_mul_lt_mul_left (a:=4*(a*b)) _ (by omega)
    linarith only [high,gslo,id,pow_le_pow_left₀ (zp.trans zlo) zhi 2]

/-- Small auxiliary residues enlarge the period in the exactness test. -/
theorem combine {P C product N : ℤ} (cop : P.natAbs.Coprime C.natAbs)
    (oddWord : product ≡ N [ZMOD C]) (aux : product ≡ N [ZMOD P]) :
    product ≡ N [ZMOD P*C] := by
  exact (Int.modEq_and_modEq_iff_modEq_mul (m:=P) (n:=C) cop).mp ⟨aux,oddWord⟩

/-- Checking the two trace parities is enough to guarantee odd reconstructed
coordinates, by invertibility of the coefficient matrix modulo two. -/
theorem odd_inverse {a b u v z w : ℤ} (unit : (a*v-b*u)^2=1)
    (first : z ≡ a+b [ZMOD 2]) (second : w ≡ u+v [ZMOD 2]) :
    coordX a b u v z w ≡ 1 [ZMOD 2] ∧ coordY a b u v z w ≡ 1 [ZMOD 2] := by
  obtain ⟨x,y⟩ := recovers unit 1 1
  simp only [mul_one] at x y
  constructor
  · rw [←x]
    exact ((first.mul_left v).sub (second.mul_left b)).mul_left _
  · rw [←y]
    exact ((second.mul_left a).sub (first.mul_left u)).mul_left _

/-- A modular proposal in this particular rectangle already has the right
integer product. The two reconstructed integers give proper factors. -/
theorem positive_control :
    let N : ℤ := 74346719
    let z : ℤ := 59741
    let w : ℤ := 17400
    coordX 4 3 1 1 z w=7541 ∧ coordY 4 3 1 1 z w=9859 ∧
    coordX 4 3 1 1 z w*coordY 4 3 1 1 z w=N := by
  dsimp only
  refine ⟨by decide,by decide,?_⟩
  apply rectangle_exact (M:=65537) (zl:=59741) (zh:=59749) (wl:=17378) (wh:=17404)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) _ (by decide) (by decide)
  exact residue (g:=9859*3-7541*4) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A congruent product farther away can represent a different integer. This
candidate passes the first-coordinate interval and misses the second trace. -/
theorem false_control :
    let P : ℤ := 1021
    let N : ℤ := 102234593
    let z : ℤ := 49543
    let w : ℤ := 20598
    let x := coordX 3 2 1 1 z w
    let y := coordY 3 2 1 1 z w
    x=8347 ∧ y=12251 ∧ x*y ≡ N [ZMOD P] ∧ x*y=N+24*P ∧ 20596<w := by decide

end PrimeFactors.QuotientStripNeighborCertificate
