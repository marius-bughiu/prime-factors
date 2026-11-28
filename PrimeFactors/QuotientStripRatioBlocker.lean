import PrimeFactors.QuotientStripRealFirst

/-!
# When one affordable fraction rules out every fraction beyond it

For a fixed positive pair of coordinates, crossing any different fraction of
weight at most r forces the normalized gap above the admissible maximum.
Consequently a public interval of possible ratios has at most one additional
reduced candidate on each side, regardless of the number of denominators.
-/

namespace PrimeFactors.QuotientStripRatioBlocker
open QuotientStripRealFirst

/-- If a/b < u/v ≤ y/x, the determinant gives two lower bounds on the gap. -/
theorem separating_gap {x y : ℝ} {a b u v : ℕ} (xp : 0<x) (yp : 0<y)
    (different : a*v<b*u) (side : (u:ℝ)*x≤v*y) :
    x*y≤((u*v:ℕ):ℝ)*((a:ℝ)*x-b*y)^2 := by
  have one : (a:ℝ)*v+1≤(b:ℝ)*u := by exact_mod_cast different
  have av : 0≤(a:ℝ) := by positivity
  have bv : 0≤(b:ℝ) := by positivity
  have ex : x≤(v:ℝ)*(b*y-a*x) := by
    nlinarith only [mul_le_mul_of_nonneg_left one xp.le,mul_le_mul_of_nonneg_left side bv]
  have ey : y≤(u:ℝ)*(b*y-a*x) := by
    nlinarith only [mul_le_mul_of_nonneg_left one yp.le,mul_le_mul_of_nonneg_left side av]
  have product := mul_le_mul ex ey yp.le (xp.le.trans ex)
  push_cast
  nlinarith only [product]

/-- No positive pair with a genuine Lehman height can reach across a
different eligible center, including when the hidden ratio equals that center. -/
theorem cannot_cross {x y : ℝ} {r a b u v : ℕ} (xp : 0<x) (yp : 0<y)
    (hp : 0<a*b) (uv : 0<u*v) (cap : u*v≤r)
    (side : (a*v<b*u ∧ (u:ℝ)*x≤v*y) ∨ (b*u<a*v ∧ (v:ℝ)*y≤u*x)) :
    ¬admitted (x*y) r x y a b := by
  intro accept
  have lower : x*y≤((u*v:ℕ):ℝ)*((a:ℝ)*x-b*y)^2 := by
    rcases side with ⟨order,le⟩ | ⟨order,le⟩
    · exact separating_gap xp yp order le
    · simpa only [mul_comm y x,Nat.mul_comm v u,sub_sq_comm ((b:ℝ)*y) _] using
        separating_gap (a:=b) (b:=a) (u:=v) (v:=u) yp xp order le
  have rp : (0:ℝ)<r := by exact_mod_cast uv.trans_le cap
  have lim := (lt_div_iff₀ rp).mp (accept.trans_lt (gap_lt_div (mul_pos xp yp) (uv.trans_le cap) hp))
  have le := mul_le_mul_of_nonneg_right (show ((u*v:ℕ):ℝ)≤r by exact_mod_cast cap)
    (sq_nonneg ((a:ℝ)*x-b*y))
  linarith only [lower,le,show (r:ℝ)*((a:ℝ)*x-b*y)^2<x*y by simpa only [mul_comm] using lim]

/-- If L≤x≤U and xy=N, a rational center at or above N/L² rules out higher
centers. A center at or below N/U² rules out lower ones. All premise checks
for the separating center use only the budget, the product and the factor interval. -/
theorem outside_factor_interval {N L U x y : ℝ} {r a b u v : ℕ}
    (xp : 0<x) (yp : 0<y) (lp : 0≤L) (lo : L≤x) (hi : x≤U) (prod : x*y=N)
    (hp : 0<a*b) (uv : 0<u*v) (cap : u*v≤r)
    (side : (a*v<b*u ∧ (u:ℝ)*U^2≤v*N) ∨ (b*u<a*v ∧ (v:ℝ)*N≤u*L^2)) :
    ¬admitted N r x y a b := by
  rw [←prod]
  apply cannot_cross xp yp hp uv cap
  rcases side with ⟨det,s⟩ | ⟨det,s⟩
  · left; refine ⟨det,?_⟩
    have sq := mul_self_le_mul_self xp.le hi
    have bound := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤u by positivity)
    apply le_of_mul_le_mul_left (a:=x) _ xp
    nlinarith only [bound,s,show (v:ℝ)*(x*y)=v*N by rw [prod]]
  · right; refine ⟨det,?_⟩
    have sq := mul_self_le_mul_self lp lo
    have bound := mul_le_mul_of_nonneg_left sq (show (0:ℝ)≤u by positivity)
    apply le_of_mul_le_mul_left (a:=x) _ xp
    nlinarith only [bound,s,show (v:ℝ)*(x*y)=v*N by rw [prod]]

end PrimeFactors.QuotientStripRatioBlocker
