import PrimeFactors.QuotientStripAdaptiveTrace
import PrimeFactors.QuotientStripRecordChoice

/-!
# Comparing the range of two weighted sums

At the equal-endpoint slope R = uv, the change of variable t ↦ R/t
exchanges the two endpoints. It converts either sign of a − bR into the
same formula for the deviations below the maximum. Each coefficient in
that formula has a nonnegative multiplier throughout the interval.
-/

namespace PrimeFactors.QuotientStripWidthDominance

open QuotientStripAdaptiveTrace

/-- Deviations parameterized with a common orientation for both signs of the error. -/
noncomputable def envelope (u v a b t : ℝ) :=
  max b (a/(u*v))*defect u v t + |a-b*(u*v)| *(1/t-1/v)

/-- Bound on every ordered difference of values, equivalently a bound on the diameter. -/
def Bounded (u v a b W : ℝ) : Prop :=
  ∀ x ∈ Set.Icc u v, ∀ y ∈ Set.Icc u v, profile a b x-profile a b y ≤ W

private theorem reflect {u v t : ℝ} (up : 0<u) (ht : t∈Set.Icc u v) :
    u*v/t ∈ Set.Icc u v ∧ u*v/(u*v/t)=t := by
  have tp := up.trans_le ht.1
  have vp := tp.trans_le ht.2
  refine ⟨⟨(le_div_iff₀ tp).2 (mul_le_mul_of_nonneg_left ht.2 up.le),
    (div_le_iff₀ tp).2 (by simpa [mul_comm] using mul_le_mul_of_nonneg_right ht.1 vp.le)⟩,?_⟩
  field_simp

/-- An endpoint and a bijection of the interval realize each envelope value
as the difference between that endpoint and another profile value. -/
private theorem orientations {u v a b : ℝ} (up : 0<u) (uv : u≤v) :
    ∃ h∈Set.Icc u v, ∃ r : ℝ→ℝ, ∀ t∈Set.Icc u v,
      r t∈Set.Icc u v ∧ r (r t)=t ∧ profile a b h-profile a b (r t)=envelope u v a b t := by
  have vp := up.trans_le uv
  have rp := mul_pos up vp
  by_cases below : a≤b*(u*v)
  · refine ⟨v,⟨uv,le_rfl⟩,id,?_⟩
    intro t ht
    have tp := up.trans_le ht.1
    refine ⟨ht,rfl,?_⟩
    simp only [id_eq,envelope,max_eq_left ((div_le_iff₀ rp).2 below),
      abs_of_nonpos (sub_nonpos.mpr below),profile,defect]
    field_simp
    ring
  · have above := le_of_not_ge below
    refine ⟨u,⟨le_rfl,uv⟩,fun t => u*v/t,?_⟩
    intro t ht
    have tp := up.trans_le ht.1
    obtain ⟨mem,back⟩ := reflect up ht
    refine ⟨mem,back,?_⟩
    simp only [envelope,max_eq_right ((le_div_iff₀ rp).2 above),
      abs_of_nonneg (sub_nonneg.mpr above),profile,defect]
    field_simp
    ring

private theorem nonneg {u v a b t : ℝ} (up : 0<u) (bn : 0≤b)
    (ht : t∈Set.Icc u v) : 0≤envelope u v a b t := by
  have tp := up.trans_le ht.1
  exact add_nonneg (mul_nonneg (bn.trans (le_max_left ..)) (defect_bounds up ht.1 ht.2).1)
    (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (one_div_le_one_div_of_le tp ht.2)))

theorem bounded_iff {u v a b W : ℝ} (up : 0<u) (uv : u≤v) (bn : 0≤b) :
    Bounded u v a b W ↔ ∀ t∈Set.Icc u v, envelope u v a b t≤W := by
  obtain ⟨h,hm,r,repr⟩ := orientations (a:=a) (b:=b) up uv
  constructor
  · intro ok t ht
    obtain ⟨rt,_,eqn⟩ := repr t ht
    exact eqn ▸ ok h hm (r t) rt
  · intro bound x hx y hy
    have step (s : ℝ) (hs : s∈Set.Icc u v) :
        0≤profile a b h-profile a b s ∧ profile a b h-profile a b s≤W := by
      obtain ⟨sr,back,_⟩ := repr s hs
      have eqn := (repr (r s) sr).2.2
      rw [back] at eqn
      rw [eqn]
      exact ⟨nonneg up bn sr,bound _ sr⟩
    linarith only [(step x hx).1,(step y hy).2]

/-- Improving both the scaled weight and the cross-product approximation
error can only shorten the real trace enclosure, for any proposed bound. -/
theorem dominates {u v a b c d W : ℝ} (up : 0<u) (uv : u≤v) (bn : 0≤b) (dn : 0≤d)
    (size : max d (c/(u*v)) ≤ max b (a/(u*v)))
    (error : |c-d*(u*v)| ≤ |a-b*(u*v)|) (bound : Bounded u v a b W) :
    Bounded u v c d W := by
  apply (bounded_iff up uv dn).2
  intro t ht
  have tp := up.trans_le ht.1
  exact (add_le_add (mul_le_mul_of_nonneg_right size (defect_bounds up ht.1 ht.2).1)
    (mul_le_mul_of_nonneg_right error
      (sub_nonneg.mpr (one_div_le_one_div_of_le tp ht.2)))).trans
    ((bounded_iff up uv bn).mp bound t ht)

/-- For a rational equal-endpoint slope, every positive row is matched by a
row from the ordinary convergents or the two initial integers. The matching
row costs no more denominator and respects every original diameter bound. -/
theorem rational_shortlist {p q a b : ℕ} {u v : ℝ} (pp : 0<p) (lower : p≤q) (upper : q≤2*p)
    (ap : 0<a) (bp : 0<b) (up : 0<u) (uv : u≤v) (center : u*v=(q:ℝ)/p) :
    ∃ c d : ℕ, 0<c ∧ 0<d ∧ d≤b ∧
      ((d=1 ∧ (c=1 ∨ c=2)) ∨ ∃ i, (c:ℚ)/d=((q:ℝ)/p).convergent i) ∧
      ∀ W, Bounded u v a b W → Bounded u v c d W := by
  obtain ⟨c,d,cp,dp,cap,sz,err,record⟩ := QuotientStripRecordChoice.choose pp lower upper ap bp
  rw [←center] at sz err
  exact ⟨c,d,cp,dp,cap,record,fun _ h => dominates up uv (by positivity) (by positivity) sz err h⟩

/-- Rounding the smaller-factor domain to integer endpoints gives a rational
equal-endpoint slope, determined by the product and those two endpoints. -/
theorem rounded_center {K : ℝ} {N L U : ℕ} (square : K^2=N) (lp : 0<L) (up : 0<U) :
    (K/U)*(K/L)=(N:ℝ)/(L*U) := by
  rw [←square]
  field_simp
  ring

/-- An interval of smaller real length has at most one additional integer
because its two endpoints can lie in different positions between integers. -/
theorem integer_count {l h L H : ℝ} (span : h-l≤H-L) :
    (Finset.Icc (⌈l⌉:ℤ) ⌊h⌋).card ≤ (Finset.Icc (⌈L⌉:ℤ) ⌊H⌋).card+1 := by
  have diff : (⌊h⌋:ℤ)-⌈l⌉≤(⌊H⌋:ℤ)-⌈L⌉+1 := by
    have real : ((⌊h⌋:ℤ):ℝ)-⌈l⌉<((⌊H⌋:ℤ):ℝ)-⌈L⌉+2 := by
      linarith only [span,Int.floor_le h,Int.le_ceil l,Int.lt_floor_add_one H,Int.ceil_lt_add_one L]
    have cut : (⌊h⌋:ℤ)-⌈l⌉<(⌊H⌋:ℤ)-⌈L⌉+2 := by exact_mod_cast real
    omega
  simp only [Int.card_Icc]
  omega

end PrimeFactors.QuotientStripWidthDominance
