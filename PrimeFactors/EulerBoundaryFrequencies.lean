import PrimeFactors.MissingEulerLowZeros
import Mathlib.NumberTheory.Bertrand

/-! The first two fundamental ordinates of the omitted Euler factors, measured
with a common absolute error radius. Two proposed decompositions have the same
product, so their two timing differences have an exact ratio. The comparison
also allows a shared additive bias on a pair of observed times. None of these
error models supplies an evaluator for the analytic signal. -/
namespace PrimeFactors.EulerBoundaryFrequencies

open Real MissingEulerLowZeros

/-- In the range q<p², the first two ordinates come from q and p respectively.
Only this ratio condition is needed, independent of the bit widths. -/
theorem first_two {p q : ℕ} (big : 1<p) (sorted : p<q) (range : q<p^2) :
    count p q (ordinate q 1)=1 ∧ count p q (ordinate p 1)=2 := by
  have large := big.trans sorted
  have start : ordinate p 0<ordinate q 1 := (order_iff big large 0 1).mpr (by simpa using big)
  have next : ordinate p 1<ordinate q 2 := (order_iff big large 1 2).mpr (by simpa using range)
  exact ⟨odd_rank big sorted 0 start,even_rank big sorted 0 next⟩

/-- The ratio cutoff is sharp for the rank count. At a tie the count
includes both multiplicities, as in the definition of count. -/
theorem smaller_second_iff {p q : ℕ} (big : 1<p) (sorted : p<q) :
    count p q (ordinate p 1)=2 ↔ q<p^2 := by
  refine ⟨?_,fun h => (first_two big sorted h).2⟩
  intro counted
  by_contra! no
  have large := big.trans sorted
  have before : ordinate q 2≤ordinate p 1 := le_of_not_gt (fun incompatible =>
    (not_lt_of_ge no) (by simpa using (order_iff big large 1 2).mp incompatible))
  have pos (x : ℕ) (hx : 1<x) : 0<eulerHeight x :=
    div_pos (by positivity) (log_pos (by exact_mod_cast hx))
  have low : 2≤⌊ordinate p 1/eulerHeight q⌋₊ := Nat.le_floor ((le_div_iff₀ (pos q large)).mpr before)
  have own : ⌊ordinate p 1/eulerHeight p⌋₊=1 := by simp [ordinate,(pos p big).ne']
  rw [count,own] at counted
  omega

/-- The adversarial error radius at which two fundamental timing intervals meet. -/
noncomputable def radius (x y : ℝ) := (eulerHeight x-eulerHeight y)/2

private theorem radius_eq {x y : ℝ} (hx : 1<x) (hy : 1<y) :
    radius x y=π*(log y-log x)/(log x*log y) := by
  unfold radius eulerHeight
  field_simp [(log_pos hx).ne',(log_pos hy).ne']
  ring

private theorem radius_pos {x y : ℝ} (hx : 1<x) (ord : x<y) : 0<radius x y := by
  rw [radius_eq hx (hx.trans ord)]
  exact div_pos (mul_pos pi_pos (sub_pos.mpr (log_lt_log (by linarith) ord)))
    (mul_pos (log_pos hx) (log_pos (hx.trans ord)))

/-- The smaller members b<a of two product decompositions ax=by give a
larger timing gap than the respective larger members x<y. -/
theorem gain_exact {b a x y : ℝ} (hb : 1<b) (ba : b<a) (ax : a≤x) (xy : x<y)
    (product : a*x=b*y) :
    radius b a = radius x y*(log x*log y)/(log b*log a) ∧ radius x y≤radius b a := by
  have ha := hb.trans ba
  have hx := ha.trans_le ax
  have hy := hx.trans xy
  have identity := congrArg log product
  rw [log_mul (by linarith) (by linarith),log_mul (by linarith) (by linarith)] at identity
  have delta : log a-log b=log y-log x := by linarith
  have eq : radius b a=radius x y*(log x*log y)/(log b*log a) := by
    rw [radius_eq hb ha,radius_eq hx hy,delta]
    field_simp [(log_pos hx).ne',(log_pos hy).ne',(log_pos ha).ne',(log_pos hb).ne']
  refine ⟨eq,?_⟩
  rw [eq,le_div_iff₀ (mul_pos (log_pos hb) (log_pos ha))]
  apply mul_le_mul_of_nonneg_left _ (radius_pos hx xy).le
  exact mul_le_mul (log_le_log (by linarith) (ba.le.trans ax))
    (log_le_log (by linarith) (ax.trans xy.le)) (log_pos ha).le (log_pos hx).le

/-- A common pair of observations fits both models when each timing has an
independent error in the closed interval [-ε,ε]. -/
def Compatible (x a y b ε : ℝ) := ∃ u v : ℝ,
  |u-eulerHeight x|≤ε ∧ |u-eulerHeight y|≤ε ∧ |v-eulerHeight a|≤ε ∧ |v-eulerHeight b|≤ε

private theorem common_time {a b ε : ℝ} : (∃ t : ℝ, |t-a|≤ε ∧ |t-b|≤ε) ↔ |a-b|≤2*ε := by
  constructor
  · rintro ⟨t,ta,tb⟩
    obtain ⟨_,_⟩ := abs_le.mp ta
    obtain ⟨_,_⟩ := abs_le.mp tb
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    obtain ⟨_,_⟩ := abs_le.mp h
    exact ⟨(a+b)/2,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- For a fixed product, the smaller-factor timing alone realizes the full
two-dimensional worst-case distinction threshold. Equality is ambiguous. -/
theorem joint_threshold {b a x y : ℝ} (hb : 1<b) (ba : b<a) (ax : a≤x) (xy : x<y)
    (product : a*x=b*y) (ε : ℝ) : Compatible x a y b ε ↔ radius b a≤ε := by
  have chain := (gain_exact hb ba ax xy product).2
  have first := radius_pos ((hb.trans ba).trans_le ax) xy
  have second := radius_pos hb ba
  change 0<(eulerHeight x-eulerHeight y)/2 at first
  change 0<(eulerHeight b-eulerHeight a)/2 at second
  constructor
  · rintro ⟨u,v,_,_,va,vb⟩
    have le := common_time.mp ⟨v,vb,va⟩
    rw [abs_of_pos (by linarith)] at le
    unfold radius
    linarith
  · intro h
    obtain ⟨u,ux,uy⟩ := (common_time (a:=eulerHeight x) (b:=eulerHeight y) (ε:=ε)).mpr
      (by rw [abs_of_pos (by linarith)]; unfold radius at chain h; linarith)
    obtain ⟨v,vb,va⟩ := (common_time (a:=eulerHeight b) (b:=eulerHeight a) (ε:=ε)).mpr
      (by rw [abs_of_pos (by linarith)]; unfold radius at h; linarith)
    exact ⟨u,v,ux,uy,va,vb⟩

/-- For all four candidates in [2^k,2^(k+1)), the improvement from
calibrating both coordinates is bounded just by the common bit width. -/
theorem equal_width_gain {b a x y : ℝ} {k : ℕ} (bits : 0<k) (low : (2:ℝ)^k≤b)
    (ba : b<a) (ax : a≤x) (xy : x<y) (high : y<(2:ℝ)^(k+1)) (product : a*x=b*y) :
    radius b a < radius x y * (((k:ℝ)+1)/k)^2 := by
  have lower : (k:ℝ)*log 2≤log b := by
    simpa only [Real.log_pow] using (log_le_log (by positivity) low)
  have upper : log y<((k:ℝ)+1)*log 2 := by
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using (log_lt_log (by
      have := zero_lt_one.trans_le ((one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans low)
      linarith) high)
  have kr : 0<(k:ℝ) := by exact_mod_cast bits
  have base : 0<log 2 := log_pos (by norm_num)
  have hb : 1<b := by
    have bound : 1<(2:ℝ)^k := one_lt_pow₀ (by norm_num) bits.ne'
    exact bound.trans_le low
  have ha := hb.trans ba
  have hx := ha.trans_le ax
  have ly := log_pos (hx.trans xy)
  have boundA := log_le_log (by linarith : 0<b) ba.le
  have boundX := log_le_log (by linarith : 0<x) xy.le
  have lx : 0<log x := log_pos hx
  have scale : 0<((k:ℝ)+1)/k := by positivity
  have one : log x < (((k:ℝ)+1)/k)*log b := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ kr]
    nlinarith [mul_le_mul_of_nonneg_left lower (by positivity : 0≤(k:ℝ)+1),
      mul_lt_mul_of_pos_right (boundX.trans_lt upper) kr]
  have two : log y < (((k:ℝ)+1)/k)*log a := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ kr]
    nlinarith [mul_le_mul_of_nonneg_left (lower.trans boundA) (by positivity : 0≤(k:ℝ)+1),
      mul_lt_mul_of_pos_right upper kr]
  have both := mul_lt_mul one two.le ly (mul_pos scale (log_pos hb)).le
  rw [(gain_exact hb ba ax xy product).1,div_lt_iff₀ (mul_pos (log_pos hb) (log_pos ha))]
  calc
    _ < radius x y*((((k:ℝ)+1)/k)*log b*((((k:ℝ)+1)/k)*log a)) :=
      mul_lt_mul_of_pos_left both (radius_pos hx xy)
    _ = _ := by ring

/-- Error radii for adjacent trial integers in a common 1,024-bit window
improve by less than 0.196% even when both fundamental timings are used. -/
theorem gain_1024 {b a x y : ℝ} (low : (2:ℝ)^1023≤b) (ba : b<a) (ax : a≤x) (xy : x<y)
    (high : y<(2:ℝ)^1024) (product : a*x=b*y) :
    radius b a < radius x y*(1+196/100000) := by
  have bound := equal_width_gain (k:=1023) (by decide) low ba ax xy high product
  apply bound.trans
  apply mul_lt_mul_of_pos_left _ (radius_pos _ xy)
  · norm_num
  · have one : (1:ℝ)<2^1023 := one_lt_pow₀ (by norm_num) (by decide)
    linarith [one.trans_le low]

/-- Allow an unknown additive offset between the two models' clocks.
The offset is the same at both events. All remaining errors are bounded by ε. -/
def CompatibleWithBias (x a y b ε : ℝ) := ∃ d u v : ℝ,
  |u-eulerHeight x|≤ε ∧ |u-(eulerHeight y+d)|≤ε ∧
  |v-eulerHeight a|≤ε ∧ |v-(eulerHeight b+d)|≤ε

/-- Measuring the separation of the two consecutive events removes an
arbitrary common clock bias. Its exact worst-case radius is the mean of
the two one-coordinate radii. -/
theorem bias_threshold {b a x y : ℝ} (hb : 1<b) (ba : b<a) (ax : a≤x) (xy : x<y)
    (ε : ℝ) : CompatibleWithBias x a y b ε ↔ (radius b a+radius x y)/2≤ε := by
  have large := radius_pos ((hb.trans ba).trans_le ax) xy
  have small := radius_pos hb ba
  unfold radius at large small ⊢
  constructor
  · rintro ⟨d,u,v,ux,uy,va,vb⟩
    obtain ⟨_,_⟩ := abs_le.mp ux
    obtain ⟨_,_⟩ := abs_le.mp uy
    obtain ⟨_,_⟩ := abs_le.mp va
    obtain ⟨_,_⟩ := abs_le.mp vb
    linarith
  · intro limit
    let d := (eulerHeight x+eulerHeight a-eulerHeight y-eulerHeight b)/2
    refine ⟨d,(eulerHeight x+eulerHeight y+d)/2,(eulerHeight a+eulerHeight b+d)/2,?_⟩
    dsimp only [d]
    repeat' constructor
    all_goals exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The shared-bias tolerance retains more than 99.902 percent of the
calibrated tolerance throughout a common 1,024-bit candidate interval. -/
theorem bias_retains_1024 {b a x y : ℝ} (low : (2:ℝ)^1023≤b) (ba : b<a) (ax : a≤x) (xy : x<y)
    (high : y<(2:ℝ)^1024) (product : a*x=b*y) :
    (99902/100000)*radius b a < (radius b a+radius x y)/2 := by
  have improvement := gain_1024 low ba ax xy high product
  have one : (1:ℝ)<2^1023 := one_lt_pow₀ (by norm_num) (by decide)
  have pos := radius_pos (((one.trans_le low).trans ba).trans_le ax) xy
  linarith

noncomputable def coefficient (N k : ℕ) : ℂ :=
  (1 : DirichletCharacter ℂ N) (k : ZMod N)

theorem coefficient_eq (N k : ℕ) : coefficient N k=if k.Coprime N then 1 else 0 := by
  by_cases cop : k.Coprime N
  · rw [if_pos cop]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr cop)
  · rw [if_neg cop]
    exact MulChar.map_nonunit _ (fun h => cop ((ZMod.isUnit_iff_coprime ..).mp h))

/-- The levels p*q and p*r have identical principal-character coefficients
through q-1, even after the coefficient at the common factor p is observed.
The first differing index is exactly q. These are different public levels. -/
theorem first_coefficient_difference {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) :
    (∀ k, 0<k → k<q → coefficient (p*q) k=coefficient (p*r) k) ∧
    coefficient (p*q) q=0 ∧ coefficient (p*r) q=1 := by
  have unitBefore {n k : ℕ} (hn : n.Prime) (pos : 0<k) (small : k<n) : k.Coprime n :=
    (hn.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm
  have qp : q.Coprime p := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp.pos pq)
  have no : ¬q.Coprime q := by simpa using hq.ne_one
  constructor
  · intro k pos small
    have eq : k.Coprime (p*q) ↔ k.Coprime (p*r) := by
      rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
      exact ⟨fun h => ⟨h.1,unitBefore hr pos (small.trans qr)⟩,
        fun h => ⟨h.1,unitBefore hq pos small⟩⟩
    simp only [coefficient_eq,eq]
  · simp [coefficient_eq,Nat.coprime_mul_iff_right,unitBefore hr hq.pos qr,qp,no]

/-- Every prescribed finite prefix can agree at two semiprime levels whose
first boundary heights differ and whose second heights agree. This concerns
coefficient-only observations. The levels themselves are distinct. -/
theorem prefix_collision (K : ℕ) : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    K<p ∧ p<q ∧ q<r ∧ r<p^2 ∧
    (∀ k, 0<k → k<q → coefficient (p*q) k=coefficient (p*r) k) ∧
    ordinate r 1<ordinate q 1 ∧ count p q (ordinate p 1)=2 ∧ count p r (ordinate p 1)=2 := by
  obtain ⟨p,lower,hp⟩ := Nat.exists_infinite_primes (K+5)
  obtain ⟨q,hq,pq,limitQ⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  obtain ⟨r,hr,qr,limitR⟩ := Nat.exists_prime_lt_and_le_two_mul q hq.ne_zero
  have limit : r<p^2 := by nlinarith [Nat.mul_le_mul_right p (show 5≤p by omega)]
  exact ⟨p,q,r,hp,hq,hr,by omega,pq,qr,limit,(first_coefficient_difference hp hq hr pq qr).1,
    (order_iff hr.one_lt hq.one_lt 1 1).mpr (by simpa using qr),
    (first_two hp.one_lt pq (qr.trans limit)).2,(first_two hp.one_lt (pq.trans qr) limit).2⟩

/-- The first six coefficients agree for 77 and 91. Their common smaller
prime still leaves every coefficient through ten identical. -/
theorem controls :
    (∀ k, 0<k → k<11 → coefficient 77 k=coefficient 91 k) ∧
    coefficient 77 11=0 ∧ coefficient 91 11=1 ∧ ordinate 13 1<ordinate 11 1 ∧
    count 7 11 (ordinate 7 1)=2 ∧ count 7 13 (ordinate 7 1)=2 := by
  have c := first_coefficient_difference (p:=7) (q:=11) (r:=13) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨c.1,c.2.1,c.2.2,(order_iff (by decide : 1<13) (by decide : 1<11) ..).mpr (by decide),
    (first_two (by decide : 1<7) (by decide : 7<11) (by decide)).2,
    (first_two (by decide : 1<7) (by decide : 7<13) (by decide)).2⟩

end PrimeFactors.EulerBoundaryFrequencies
