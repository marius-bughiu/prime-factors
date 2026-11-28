import PrimeFactors.FixedRatioShiftedCounts

/-!
# Shared leading product bits on one side of the 3:2 center

At an interior prime p the products of partners in consecutive translated
windows on either side of 3p/2 stay within a known distance of 3p²/2.
In a cell of twice that distance, at least one entire side has the same
quotient as the integer midpoint. The selected side may depend on p.
-/
namespace PrimeFactors.FixedRatioProductPrefix
open InteriorBatchPopulation (U)
open MeanSquarePrimePartners (H center)
open FixedRatioShiftedPrimeSlabs (partners shiftedCenter mem_partners)
open private interior_bounds from PrimeFactors.MeanSquarePrimePartners
attribute [local irreducible] InteriorBatchPopulation.interior partners
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- Upper offsets [0,n) or lower offsets [-n,0), both with integer endpoints. -/
def onSide (upper : Bool) (n : ℕ) (j : ℤ) : Prop :=
  if upper then 0≤j ∧ j<(n:ℤ) else -(n:ℤ)≤j ∧ j<0

/-- A full half-cell fits on at least one side of any natural anchor.
At a boundary it is the upper side; equality at the lower endpoint is safe. -/
theorem half_cell (A h : ℕ) (hp : 0<h) :
    ∃ upper : Bool, ∀ n : ℕ,
      (if upper then A≤n ∧ n≤A+h else n≤A ∧ A≤n+h) → n/(2*h)=A/(2*h) := by
  let k := A/(2*h)
  let r := A%(2*h)
  have pos : 0<2*h := by omega
  have part : r+k*(2*h)=A := by
    rw [Nat.mul_comm k]; exact Nat.mod_add_div A (2*h)
  have cap : r<2*h := Nat.mod_lt _ pos
  have cell (n : ℕ) (lo : k*(2*h)≤n) (hi : n<k*(2*h)+2*h) : n/(2*h)=k :=
    Nat.div_eq_of_lt_le lo (by simpa only [Nat.add_mul,Nat.one_mul] using hi)
  by_cases low : r<h
  · refine ⟨true,fun n bounds => ?_⟩
    change A≤n ∧ n≤A+h at bounds
    exact cell n (by omega) (by omega)
  · refine ⟨false,fun n bounds => ?_⟩
    change n≤A ∧ A≤n+h at bounds
    exact cell n (by omega) (by omega)

private theorem above {x y a n s : ℝ} (lo : x+a*s<y) (hi : y≤x+a*s+s)
    (al : 0≤a*s) (ar : (a+1)*s≤n*s) : 0≤y-x ∧ y-x≤n*s := by
  constructor <;> linarith only [lo,hi,al,ar]

private theorem below {x y a n s : ℝ} (lo : x+a*s<y) (hi : y≤x+a*s+s)
    (al : (-n)*s≤a*s) (ar : (a+1)*s≤0*s) : 0≤x-y ∧ x-y≤n*s := by
  constructor <;> linarith only [lo,hi,al,ar]

private theorem displacement {p q n : ℕ} {j : ℤ} {upper : Bool}
    (ind : onSide upper n j) (member : q∈partners j p) :
    if upper then 0≤(q:ℝ)-3*p/2 ∧ (q:ℝ)-3*p/2≤n*((H:ℝ)+1)
    else 0≤3*(p:ℝ)/2-q ∧ 3*(p:ℝ)/2-q≤n*((H:ℝ)+1) := by
  obtain ⟨_,lo,hi⟩ := mem_partners member
  simp only [shiftedCenter,center,Nat.cast_add_one] at lo hi
  rw [add_assoc (3*(p:ℝ)/2+(j:ℝ)*(↑H+1))] at hi
  have sp : 0≤(H:ℝ)+1 := by positivity
  cases upper with
  | true =>
    change 0≤j ∧ j<(n:ℤ) at ind
    have l : 0≤(j:ℝ) := by exact_mod_cast ind.1
    have t : (j:ℝ)+1≤n := by exact_mod_cast (show j+1≤(n:ℤ) by omega)
    have left := mul_nonneg l sp
    have right := mul_le_mul_of_nonneg_right t sp
    exact above lo hi left right
  | false =>
    change -(n:ℤ)≤j ∧ j<0 at ind
    have l : -(n:ℝ)≤j := by exact_mod_cast ind.1
    have t : (j:ℝ)+1≤0 := by exact_mod_cast (show j+1≤0 by omega)
    have left := mul_le_mul_of_nonneg_right l sp
    have right := mul_le_mul_of_nonneg_right t sp
    exact below lo hi left right

/-- For any width sufficient for n partner windows the product prefix is
constant throughout one choice of direction. The only data needed to choose
the direction are the anchor p and the half-cell width h. -/
theorem shared {p n h : ℕ} (hp : 0<h) (budget : p*(n*(H+1))≤h) :
    ∃ upper : Bool, ∀ {j : ℤ} {q : ℕ}, onSide upper n j → q∈partners j p →
      p*q/(2*h)=(3*p*p/2)/(2*h) := by
  let A := 3*p*p/2
  obtain ⟨u,same⟩ := half_cell A h hp
  refine ⟨u,fun {j q} index member => same (p*q) ?_⟩
  have chk := displacement index member
  have big : (p:ℝ)*(n*((H:ℝ)+1))≤h := by exact_mod_cast budget
  have pp := Nat.cast_nonneg (α:=ℝ) p
  cases u with
  | true =>
    obtain ⟨low,high⟩ := chk
    have l := mul_nonneg pp low
    have t := mul_le_mul_of_nonneg_left high pp
    have lo : 3*p*p≤2*(p*q) := by exact_mod_cast (show 3*(p:ℝ)*p≤2*(p*q) by nlinarith only [l])
    have hi : 2*(p*q)≤3*p*p+2*h := by
      exact_mod_cast (show 2*((p:ℝ)*q)≤3*p*p+2*h by nlinarith only [t.trans big])
    change 3*p*p/2≤p*q ∧ p*q≤3*p*p/2+h
    omega
  | false =>
    obtain ⟨low,high⟩ := chk
    have l := mul_nonneg pp low
    have t := mul_le_mul_of_nonneg_left high pp
    have lo : 2*(p*q)≤3*p*p := by exact_mod_cast (show 2*((p:ℝ)*q)≤3*p*p by nlinarith only [l])
    have hi : 3*p*p≤2*(p*q)+2*h := by
      exact_mod_cast (show 3*(p:ℝ)*p≤2*(p*q)+2*h by nlinarith only [t.trans big])
    change p*q≤3*p*p/2 ∧ 3*p*p/2≤p*q+h
    omega

theorem same_501 {p : ℕ} (pm : p∈InteriorBatchPopulation.interior) :
    ∃ upper : Bool, ∀ {j : ℤ} {q : ℕ}, onSide upper 1152 j → q∈partners j p →
      p*q/2^1547=(3*p*p/2)/2^1547 := by
  have limit := (interior_bounds pm).2.1
  have budget := (Nat.mul_le_mul_right (1152*(H+1)) limit).trans
    (by decide +kernel : 82*(U/128)*(1152*(H+1))≤2^1546)
  exact shared (h:=2^1546) (by positivity) budget

/-- The first 384 offsets on each side fit a still smaller half-cell and
therefore permit a common 503-bit prefix on one side. -/
theorem same_503 {p : ℕ} (pm : p∈InteriorBatchPopulation.interior) :
    ∃ upper : Bool, ∀ {j : ℤ} {q : ℕ}, onSide upper 384 j → q∈partners j p →
      p*q/2^1545=(3*p*p/2)/2^1545 := by
  have limit := (interior_bounds pm).2.1
  have budget := (Nat.mul_le_mul_right (384*(H+1)) limit).trans
    (by decide +kernel : 82*(U/128)*(384*(H+1))≤2^1544)
  exact shared (h:=2^1544) (by positivity) budget

end PrimeFactors.FixedRatioProductPrefix
