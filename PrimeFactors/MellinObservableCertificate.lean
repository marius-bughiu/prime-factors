import PrimeFactors.SelbergMultipleCoefficients

/-!
# Precision certificates for two factor-sum observables

With a known interval for the entire signed remainder, one approximate reading
can determine the unique even factor sum. A separate certificate uses an
approximation to the individual prime-log coefficient 2 log(p) log(q).
In the balanced domain, changes to the possible factor sum are bounded by
sqrt(N) times changes to that coefficient. At 2,048 bits an absolute coefficient
error at most 2^-1024 therefore suffices. These are conditional measurement
statements. Acquiring a reading and certifying its complete error are inputs.
-/

namespace PrimeFactors.MellinObservableCertificate

open PrimeFactors.SelbergMultipleCoefficients

/-- A separately bounded signed remainder and certified observation determine a unique
even integer whenever their combined interval has width strictly below two. -/
theorem even_unique {s t : ℤ} {lo hi : ℝ} (es : Even s) (et : Even t)
    (hs : lo ≤ (s:ℝ) ∧ (s:ℝ) ≤ hi) (ht : lo ≤ (t:ℝ) ∧ (t:ℝ) ≤ hi)
    (width : hi-lo < 2) : s=t := by
  have h1 : s-t < 2 := by exact_mod_cast (show (s:ℝ)-t < 2 by linarith only [hs.2,ht.1,width])
  have h2 : t-s < 2 := by exact_mod_cast (show (t:ℝ)-s < 2 by linarith only [ht.2,hs.1,width])
  obtain ⟨a, ha⟩ := es
  obtain ⟨b, hb⟩ := et
  omega

/-- An approximate reading and an independent interval for the complete remainder
identify the even sum if their combined interval width is strictly below two. -/
theorem residual_certificate {s t : ℤ} {m ε l h R : ℝ}
    (es : Even s) (et : Even t) (reading : |m-((s:ℝ)+R)| ≤ ε)
    (residual : l ≤ R ∧ R ≤ h) (candidate : m-ε-h ≤ (t:ℝ) ∧ (t:ℝ) ≤ m+ε-l)
    (budget : 2*ε+h-l < 2) : s=t := by
  apply even_unique es et _ candidate (by linarith)
  obtain ⟨a,b⟩ := abs_le.mp reading
  constructor <;> linarith [residual.1,residual.2]

/-- In the balanced real domain, error in the prime-log coefficient controls
error in the integer factor sum, uniformly also near equal factors. -/
theorem sum_spacing {n x y : ℝ} (xp : 0<x) (xy : x≤y)
    (top : y*y≤n) (bal : n≤2*x*x) :
    0 ≤ (x+n/x)-(y+n/y) ∧
    (x+n/x)-(y+n/y) ≤ Real.sqrt n * (predicted n y-predicted n x) := by
  have yp := xp.trans_le xy
  have pp := mul_pos xp yp
  have np := (mul_pos yp yp).trans_le top
  let v := n/(x*y)
  have v1 : 1 ≤ v := (one_le_div pp).2
    ((mul_le_mul_of_nonneg_right xy yp.le).trans top)
  have v2 : v ≤ 2 := (div_le_iff₀ pp).2 (by
    nlinarith only [bal,mul_le_mul_of_nonneg_left xy xp.le])
  have vp : 0<v := lt_of_lt_of_le zero_lt_one v1
  have hl : 1-v⁻¹ ≤ Real.log v := Real.one_sub_inv_le_log_of_pos vp
  have hmul := mul_le_mul_of_nonneg_right hl vp.le
  have simp_inv : (1-v⁻¹)*v=v-1 := by field_simp
  rw [simp_inv] at hmul
  have vl : 0 ≤ Real.log v := Real.log_nonneg v1
  have vb : v-1 ≤ 2*Real.log v := hmul.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left v2 vl])
  have yl : y-x ≤ y * Real.log (y/x) := by
    have z := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos (div_pos yp xp)) yp.le
    have re : (1-(y/x)⁻¹)*y=y-x := by field_simp
    rw [re,mul_comm] at z
    exact z
  have dd : (x+n/x)-(y+n/y) = (y-x)*(v-1) := by
    dsimp [v]; field_simp; ring
  have coef : predicted n y-predicted n x = 2*Real.log (y/x)*Real.log v := by
    dsimp [v,predicted]
    rw [Real.log_div yp.ne' xp.ne',Real.log_div np.ne' pp.ne',Real.log_mul xp.ne' yp.ne']
    ring
  have cd := (candidate_spacing xp xy top bal).1
  rw [dd]
  refine ⟨mul_nonneg (sub_nonneg.2 xy) (sub_nonneg.2 v1), ?_⟩
  calc
    (y-x)*(v-1) ≤ (y*Real.log (y/x))*(2*Real.log v) :=
      mul_le_mul yl vb (sub_nonneg.2 v1) ((sub_nonneg.2 xy).trans yl)
    _ = y*(predicted n y-predicted n x) := by rw [coef]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (by nlinarith only [top])) cd

/-- Feasible even sums agree when the product is below 2^2048 and both
balanced log-product predictions have absolute uncertainty at most 2^-1024. -/
theorem close_readings {n x y m : ℝ} {s t : ℤ} (es : Even s) (et : Even t)
    (xp : 0<x) (xy : x≤y) (top : y*y≤n) (bal : n≤2*x*x)
    (bit : Real.sqrt n < (2:ℝ)^1024)
    (hx : |predicted n x-m| ≤ 1/(2:ℝ)^1024)
    (hy : |predicted n y-m| ≤ 1/(2:ℝ)^1024)
    (hs : (s:ℝ)=x+n/x) (ht : (t:ℝ)=y+n/y) : s=t := by
  have g := sum_spacing xp xy top bal
  have co : predicted n y-predicted n x ≤ 2/(2:ℝ)^1024 := by
    linarith [(abs_le.mp hx).1,(abs_le.mp hy).2]
  have pos : 0 < (2:ℝ)/(2:ℝ)^1024 := by positivity
  have two : (2:ℝ)^1024*(2/(2:ℝ)^1024)=2 := by field_simp
  have dlo : (s:ℝ)-(t:ℝ)<2 := by
    rw [hs,ht]
    calc
      _ ≤ _ := g.2
      _ ≤ Real.sqrt n * (2/(2:ℝ)^1024) := mul_le_mul_of_nonneg_left co (Real.sqrt_nonneg _)
      _ < (2:ℝ)^1024*(2/(2:ℝ)^1024) := mul_lt_mul_of_pos_right bit pos
      _ = _ := two
  apply even_unique es et (lo:=(t:ℝ)) (hi:=(s:ℝ)) _ _ dlo
  all_goals constructor <;> first | exact le_rfl | linarith [g.1]

/-- The integer feasibility problem uses public n and the certified reading only.
The candidate smaller factor is real and no divisibility condition enters. -/
def Feasible (n : ℕ) (m : ℝ) (s : ℤ) : Prop :=
  Even s ∧ ∃ x : ℝ, 0<x ∧ x*x≤n ∧ (n:ℝ)≤2*x*x ∧
    (s:ℝ)=x+n/x ∧ |predicted n x-m| ≤ 1/(2:ℝ)^1024

/-- A certified approximation of the individual log-product coefficient gives one
and only one feasible even sum for an odd balanced semiprime below 2^2048. -/
theorem individual_coefficient_certificate {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (odd : 2<p) (ord : p<q) (balanced : q≤2*p) (bits : p*q<2^2048)
    {m : ℝ} (reading : |second (p*q)-m| ≤ 1/(2:ℝ)^1024) :
    ∀ s : ℤ, Feasible (p*q) m s ↔ s=(p:ℤ)+q := by
  have pp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have qp : 0<(q:ℝ) := by exact_mod_cast hq.pos
  have ordR : (p:ℝ)≤q := by exact_mod_cast ord.le
  have balR : (q:ℝ)≤2*p := by exact_mod_cast balanced
  have co := second_two_powers hp hq ord.ne (a:=1) (b:=1) (by decide) (by decide)
  simp only [pow_one] at co
  have pred : predicted (p*q : ℕ) p = second (p*q) := by
    rw [co,predicted,Nat.cast_mul,Real.log_mul pp.ne' qp.ne']
    ring
  have fs : Feasible (p*q) m ((p:ℤ)+q) := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two odd.ne'
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (odd.trans ord).ne'
    refine ⟨⟨(i:ℤ)+j+1,by omega⟩,p,pp,?_,?_,?_,by rw [pred]; exact reading⟩
    · rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ordR pp.le
    · rw [Nat.cast_mul]; nlinarith only [mul_le_mul_of_nonneg_left balR pp.le]
    · push_cast; field_simp
  have bound : Real.sqrt ((p*q:ℕ):ℝ)<(2:ℝ)^1024 := by
    have bn : ((p*q:ℕ):ℝ)<2^2048 := by exact_mod_cast bits
    apply (Real.sqrt_lt' (by positivity)).2
    simpa only [←pow_mul] using bn
  intro s
  constructor
  · rintro ⟨es,x,xp,xt,xb,ss,mx⟩
    obtain ⟨et,y,yp,yt,yb,st,my⟩ := fs
    rcases le_total x y with xy|yx
    · exact close_readings es et xp xy yt xb bound mx my ss st
    · exact (close_readings et es yp yx xt yb bound my mx st ss).symm
  · rintro rfl; exact fs

end PrimeFactors.MellinObservableCertificate
