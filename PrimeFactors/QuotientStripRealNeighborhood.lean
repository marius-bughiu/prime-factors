import PrimeFactors.QuotientStripRealFirst

/-!
# An interval of first real factor ratios

With t=(y/x)/(a/b), k=ab, h=uv, m=bu and n=av, the squared difference of the
weighted factors divided by N/k is (m-n*t)^2/t. A determinant bound separates
all rival pairs with uv<ab throughout an explicit interval around a/b.
-/
namespace PrimeFactors.QuotientStripRealNeighborhood

private def NormalBand (k w h m n t : ℝ) : Prop :=
  (m-n*t)^2 ≤ (k*(16*h*w+1)/(16*h*w^2))*t

private theorem swap {k w h m n t : ℝ} (tp : 0<t) :
    NormalBand k w h m n t ↔ NormalBand k w h n m (1/t) := by
  unfold NormalBand
  have eqn : (n-m*(1/t))^2*t^2 = (m-n*t)^2 := by field_simp; ring
  have wt : (k*(16*h*w+1)/(16*h*w^2)*(1/t))*t^2 =
      k*(16*h*w+1)/(16*h*w^2)*t := by
    rw [mul_assoc,show (1/t)*t^2=t by field_simp; ring]
  rw [←eqn,←wt]
  exact mul_le_mul_iff_of_pos_right (sq_pos_of_pos tp)

private theorem excludes {k w h m n t : ℝ} (kp : 1≤k) (hp : 1≤h) (room : k+1≤w)
    (np : 0<n) (sep : m+1≤n ∨ n+1≤m) (prod : m*n<k^2)
    (side : 1≤t) (radius : 4*k*w*(t-1)≤w-k) : ¬NormalBand k w h m n t := by
  let e := (w-k)/(4*w)
  have wp : 0<w := by linarith
  have ep : 0<e := div_pos (by linarith) (by positivity)
  have we : 4*w*e=w-k := by dsimp only [e]; field_simp
  have elo : e≤1/4 := by
    dsimp only [e]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  have ke : k*(t-1)≤e := by
    apply le_of_mul_le_mul_left (a:=4*w) _ (by positivity); linarith only [we,radius]
  have te : t≤1+e := by nlinarith only [ke,mul_nonneg (sub_nonneg.mpr kp) (sub_nonneg.mpr side)]
  have ab : 1-e ≤ |m-n*t| := by
    rcases sep with lo | hi
    · apply le_trans _ (neg_le_abs _)
      nlinarith only [lo,mul_nonneg np.le (sub_nonneg.mpr side),ep]
    · have nk : n≤k := by
        by_contra! big
        have g := (sq_lt_sq₀ (by linarith : 0≤k) np.le).mpr big
        have f := mul_le_mul_of_nonneg_right (show n≤m by linarith) np.le
        nlinarith only [prod,g,f]
      apply le_trans _ (le_abs_self _)
      nlinarith only [hi,ke,mul_nonneg (sub_nonneg.mpr nk) (sub_nonneg.mpr side)]
  have sq := (sq_le_sq₀ (by linarith only [elo] : 0≤1-e) (abs_nonneg _)).mpr ab
  rw [sq_abs] at sq
  let D := k*(16*h*w+1)/(16*h*w^2)
  have dp : 0≤D := by dsimp only [D]; positivity
  have elt : D≤1-15/4*e := by
    dsimp only [D]
    apply (div_le_iff₀ (by positivity)).mpr
    have hw : k≤h*w*(w-k) := by
      have m1 := mul_le_mul_of_nonneg_right hp wp.le
      have m2 := mul_le_mul_of_nonneg_left (show 1≤w-k by linarith) (show 0≤h*w by positivity)
      nlinarith only [m1,m2,room]
    have scaler := congrArg (fun z : ℝ => 15*h*w*z) we
    dsimp only at scaler
    nlinarith only [hw,scaler]
  have hard : (1-15/4*e)*(1+e)<(1-e)^2 := by nlinarith only [ep,sq_nonneg e]
  apply not_le.mpr
  calc D*t ≤ D*(1+e) := mul_le_mul_of_nonneg_left te dp
    _ ≤ (1-15/4*e)*(1+e) := mul_le_mul_of_nonneg_right elt (by linarith)
    _ < (1-e)^2 := hard
    _ ≤ _ := sq

private theorem admits {k w t : ℝ} (kp : 1≤k) (wp : 0<w) (side : 1≤t)
    (radius : k*w*(t-1)^2≤1) : NormalBand k w k k k t := by
  have k0 : 0<k := by linarith
  have small : (k-k*t)^2 ≤ k/w := by
    apply (le_div_iff₀ wp).mpr
    nlinarith only [mul_le_mul_of_nonneg_left radius k0.le]
  have cap : k/w≤k*(16*k*w+1)/(16*k*w^2) := by
    rw [div_le_div_iff₀ wp (by positivity)]
    nlinarith only [mul_nonneg k0.le wp.le]
  exact small.trans (cap.trans (le_mul_of_one_le_right (by positivity) side))

/-- A multiplicative radius containing no smaller weight allocation. -/
noncomputable def radius (k w : ℝ) : ℝ := min ((w-k)/(4*k*w)) (1/Real.sqrt (k*w))

theorem radius_pos {k w : ℝ} (kp : 1≤k) (room : k+1≤w) : 0<radius k w := by
  have kw : 0<k*w := mul_pos (by linarith) (by linarith)
  have wp : 0<w := by linarith
  unfold radius
  exact lt_min (div_pos (by linarith) (by positivity)) (one_div_pos.mpr (Real.sqrt_pos.mpr kw))

private theorem open_first {k w t : ℝ} (kp : 1≤k) (room : k+1≤w) (tp : 0<t)
    (bound : max t (1/t) < 1+radius k w) :
    NormalBand k w k k k t ∧ ∀ h m n : ℝ, 1≤h → 0<m → 0<n →
      (m+1≤n ∨ n+1≤m) → m*n<k^2 → ¬NormalBand k w h m n t := by
  have k0 : 0<k := by linarith
  have wp : 0<w := by linarith
  have kw : 0<k*w := mul_pos k0 wp
  have one_side (s : ℝ) (side : 1≤s) (lim : s<1+radius k w) :
      NormalBand k w k k k s ∧ ∀ h m n : ℝ, 1≤h → 0<m → 0<n →
      (m+1≤n ∨ n+1≤m) → m*n<k^2 → ¬NormalBand k w h m n s := by
    have rad : s-1≤radius k w := by linarith
    have x := (le_div_iff₀ (show 0<4*k*w by positivity)).mp (rad.trans (min_le_left _ _))
    have y := (le_div_iff₀ (Real.sqrt_pos.mpr kw)).mp (rad.trans (min_le_right _ _))
    have ys := (sq_le_sq₀ (mul_nonneg (sub_nonneg.mpr side) (Real.sqrt_nonneg _)) (by norm_num : (0:ℝ)≤1)).mpr y
    rw [mul_pow,Real.sq_sqrt kw.le] at ys
    exact ⟨admits kp wp side (by nlinarith only [ys]),fun h m n hp _ np sep prod =>
      excludes kp hp room np sep prod side (by linarith only [x])⟩
  by_cases side : 1≤t
  · exact one_side t side ((le_max_left ..).trans_lt bound)
  · have lo : 1≤1/t := (le_div_iff₀ tp).mpr (by linarith)
    obtain ⟨yes,no⟩ := one_side (1/t) lo ((le_max_right ..).trans_lt bound)
    exact ⟨(swap tp).mpr yes,fun h m n hp mp np sep prod yes =>
      no h n m hp np mp sep.symm (mul_comm m n ▸ prod) ((swap tp).mp yes)⟩

open QuotientStripRealFirst

private theorem normalize {x y t : ℝ} {a b u v r : ℕ} (xp : 0<x) (bp : 0<b) (up : 0<u)
    (vp : 0<v) (ratio : (a:ℝ)*x*t=b*y) :
    NormalBand ((a:ℝ)*b) ((r:ℝ)+1) ((u:ℝ)*v) ((u:ℝ)*b) ((v:ℝ)*a) t ↔
    admitted (x*y) r x y u v := by
  let W := 16*((u:ℝ)*v)*((r:ℝ)+1)^2
  let L := 16*((u:ℝ)*v)*((r:ℝ)+1)+1
  have Wp : 0<W := by dsimp [W]; positivity
  have delta : ((u:ℝ)*b-(v:ℝ)*a*t)*x = b*((u:ℝ)*x-(v:ℝ)*y) := by
    nlinarith only [congrArg (fun z : ℝ => v*z) ratio]
  have left : (((u:ℝ)*b-(v:ℝ)*a*t)^2*W)*x^2 =
      (b:ℝ)^2*(((u:ℝ)*x-(v:ℝ)*y)^2*W) := by
    calc _ = (((u:ℝ)*b-(v:ℝ)*a*t)*x)^2*W := by ring
      _ = _ := by rw [delta]; ring
  have right : (((a:ℝ)*b)*L*t)*x^2=(b:ℝ)^2*((x*y)*L) := by
    calc _ = (a*x*t)*(b*x*L) := by ring
      _ = _ := by rw [ratio]; ring
  unfold NormalBand admitted gapLimit
  push_cast
  change _ ≤ (((a:ℝ)*b)*L/W)*t ↔ _≤(x*y)*L/W
  rw [div_mul_eq_mul_div,le_div_iff₀ Wp,le_div_iff₀ Wp,
    ←mul_le_mul_iff_of_pos_right (sq_pos_of_pos xp),left,right,
    mul_le_mul_iff_of_pos_left (sq_pos_of_pos (show 0<(b:ℝ) by exact_mod_cast bp))]

/-- An open interval of relative factor ratios, in the original real trace model.
The condition t=b*y/(a*x) only uses the factor ratio, independent of x*y. -/
theorem first_of_ratio {x y t : ℝ} {r a b : ℕ}
    (xp : 0<x) (tp : 0<t) (bp : 0<b) (ap : 0<a) (kr : a*b≤r)
    (co : a.Coprime b) (ratio : (a:ℝ)*x*t=b*y)
    (lim : max t (1/t) < 1+radius ((a:ℝ)*b) ((r:ℝ)+1)) :
    admitted (x*y) r x y a b ∧
      ∀ u v : ℕ, 0<u → 0<v → u*v<a*b → ¬admitted (x*y) r x y u v := by
  have kp : (1:ℝ)≤(a:ℝ)*b := by exact_mod_cast Nat.mul_pos ap bp
  have room : (a:ℝ)*b+1≤(r:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right kr 1
  obtain ⟨own,away⟩ := open_first kp room tp lim
  constructor
  · apply (normalize xp bp ap bp ratio).mp
    simpa [mul_comm] using own
  · intro u v up vp smaller ok
    have crossed := earlier_cross co up vp smaller
    have sep : (u:ℝ)*b+1≤(v:ℝ)*a ∨ (v:ℝ)*a+1≤(u:ℝ)*b := by
      rcases le_abs.mp crossed with h | h
      · right; linarith
      · left; linarith
    have low : ((u:ℝ)*b)*((v:ℝ)*a)<((a:ℝ)*b)^2 := by
      have weighted := Nat.mul_lt_mul_of_pos_right smaller (Nat.mul_pos ap bp)
      have cast : ((u:ℝ)*v)*((a:ℝ)*b)<((a:ℝ)*b)*((a:ℝ)*b) := by exact_mod_cast weighted
      nlinarith only [cast]
    exact away ((u:ℝ)*v) ((u:ℝ)*b) ((v:ℝ)*a) (by exact_mod_cast Nat.mul_pos up vp)
      (by positivity) (by positivity) sep low ((normalize xp bp up vp ratio).mpr ok)

/-- For one publicly fixed product, every balanced factor ratio in the stated
open interval makes ab the first multiplier in the real allocation model. -/
theorem fixed_product {N θ : ℝ} {r a b : ℕ} (np : 0<N) (lower : 1≤θ) (upper : θ≤2)
    (ap : 0<a) (bp : 0<b) (kr : a*b≤r) (co : a.Coprime b)
    (near : let center := (a:ℝ)/b
            let E := radius ((a:ℝ)*b) ((r:ℝ)+1)
            θ ∈ Set.Ioo (center/(1+E)) (center*(1+E))) :
    ∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧ y/x=θ ∧ admitted N r x y a b ∧
      ∀ u v : ℕ, 0<u → 0<v → u*v<a*b → ¬admitted N r x y u v := by
  let center := (a:ℝ)/b
  let E := radius ((a:ℝ)*b) ((r:ℝ)+1)
  let t := θ/center
  let x := Real.sqrt (N/θ)
  let y := x*θ
  have a0 : (0:ℝ)<a := by exact_mod_cast ap
  have b0 : (0:ℝ)<b := by exact_mod_cast bp
  have centerpos : 0<center := by dsimp [center]; positivity
  have θpos : 0<θ := by linarith
  have tp : 0<t := div_pos θpos centerpos
  have xp : 0<x := Real.sqrt_pos.mpr (div_pos np θpos)
  have room : (a:ℝ)*b+1≤(r:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right kr 1
  have ep : 0<E := radius_pos (by exact_mod_cast Nat.mul_pos ap bp) room
  have pos : 0<1+E := by linarith
  change center/(1+E)<θ ∧ θ<center*(1+E) at near
  have lim : max t (1/t)<1+E := by
    apply max_lt
    · exact (div_lt_iff₀ centerpos).mpr ((mul_comm center (1+E)) ▸ near.2)
    · dsimp only [t]
      rw [one_div_div]
      apply (div_lt_iff₀ θpos).mpr
      simpa only [mul_comm θ] using (div_lt_iff₀ pos).mp near.1
  have ratio : (a:ℝ)*x*t=b*y := by dsimp only [t,center,y]; field_simp; ring
  have prod : x*y=N := by
    change x*(x*θ)=N
    rw [←mul_assoc,←sq,Real.sq_sqrt (div_nonneg np.le θpos.le)]
    exact div_mul_cancel₀ _ θpos.ne'
  have yes := first_of_ratio xp tp bp ap kr co ratio lim
  rw [prod] at yes
  exact ⟨x,y,xp,le_mul_of_one_le_right xp.le lower,
    by simpa only [y,mul_comm x] using mul_le_mul_of_nonneg_left upper xp.le,
    prod,by dsimp only [y]; field_simp,yes⟩

open QuotientStripMultiplierSupport

/-- The continuous 3:2 center exists for 299, but the integer column is empty. -/
theorem empty_integer_example (z : ℕ) : ¬Window 299 6 6 z := by
  intro win
  by_cases small : z≤84
  · exact (not_le.mpr (show 84^2<4*6*299 by decide))
      (win.2.2.1.trans (Nat.pow_le_pow_left small 2))
  · have high := Nat.mul_le_mul_right (denominator 6 6) (show 85≤z by omega)
    exact (not_le.mpr (show 4*6*299*(denominator 6 6+1)^2<(85*denominator 6 6)^2 by decide))
      ((Nat.pow_le_pow_left high 2).trans win.2.2.2)

/-- An integer trace may meet parity and coprimality and yield two real
coordinates, while its integral discriminant has no integer square root. -/
theorem nonsquare_integer_example : Window 1517 11 6 191 ∧ Congruence 1517 6 191 ∧
    Nat.Coprime 191 6 ∧ 191^2-4*6*1517=73 ∧ ∀ d : ℕ, d^2≠73 := by
  refine ⟨by unfold Window denominator; decide, by unfold Congruence; decide, by decide, by decide, ?_⟩
  intro d eqn
  by_cases small : d≤8
  · have := Nat.pow_le_pow_left small 2
    omega
  · have := Nat.pow_le_pow_left (show 9≤d by omega) 2
    omega

end PrimeFactors.QuotientStripRealNeighborhood
