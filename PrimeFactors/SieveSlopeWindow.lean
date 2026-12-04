import PrimeFactors.DegenerateSieveSlope
import Mathlib.Algebra.Order.Floor.Ring

/-! Endpoint costs of a contiguous baby-index envelope for a stationary slope.
The endpoints are public candidate positions; they need not divide the product.
Their rational label spread constrains the enclosure, not the number of factors. -/

namespace PrimeFactors.SieveSlopeWindow

open DegenerateSieveSlope

noncomputable def label (N m a t B p : ℚ) := (a*p+t*N/p+B)/m^2

theorem difference {N m a t B P Q : ℚ} (p : 0<P) (q : 0<Q) :
    label N m a t B Q - label N m a t B P = (Q-P)/m^2*(a-t*(N/(P*Q))) := by
  by_cases mz : m=0
  · simp [mz,label]
  · unfold label
    field_simp [p.ne',q.ne',mz]
    ring

theorem spread {N m a t B P Q : ℚ} (p : 0<P) (order : P≤Q) :
    |label N m a t B Q-label N m a t B P| = (Q-P)/m^2*|a-t*(N/(P*Q))| := by
  rw [difference p (p.trans_le order),abs_mul,abs_of_nonneg (div_nonneg (sub_nonneg.mpr order) (sq_nonneg m))]

theorem ratio_ge_one {N P Q : ℚ} (p : 0<P) (order : P≤Q) (balanced : Q^2≤N) : 1≤N/(P*Q) := by
  have pos := p.trans_le order
  apply (le_div_iff₀ (mul_pos p pos)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right order pos.le,balanced]

theorem lower_bound {N m a t B P Q D K : ℚ} (p : 0<P) (order : P≤Q)
    (balanced : Q^2≤N) (apos : 0≤a) (cap : a≤K) (forced : D-K≤|t|) :
    (Q-P)/m^2*(D-2*K) ≤ |label N m a t B Q-label N m a t B P| := by
  rw [spread p order]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr order) (sq_nonneg m))
  let R := N/(P*Q)
  have rho : 1≤R := ratio_ge_one p order balanced
  have tri := abs_add_le (t*R-a) a
  rw [sub_add_cancel,abs_mul,abs_of_nonneg (by linarith : 0≤R),abs_of_nonneg apos,
    abs_sub_comm (t*R) a] at tri
  change _ ≤ |a-t*R|
  linarith only [tri,mul_le_mul_of_nonneg_left rho (abs_nonneg t),cap,forced]

theorem stationary {N m r B P Q : ℚ} (p : 0<P) (order : P≤Q) (balanced : Q^2≤N)
    (rp : 0≤r) :
    |label N m r r B Q-label N m r r B P| = (Q-P)/m^2*r*(N/(P*Q)-1) := by
  have rho := ratio_ge_one p order balanced
  rw [spread p order,abs_of_nonpos (by nlinarith only [mul_le_mul_of_nonneg_left rho rp])]
  ring

/-- An interval containing both rational endpoint labels has at least their
spread in length, for any choice of intercept. -/
theorem envelope {x y lo hi : ℚ} (xlo : lo≤x) (ylo : lo≤y) (xhi : x≤hi) (yhi : y≤hi) :
    |y-x|≤hi-lo := abs_le.mpr ⟨by linarith, by linarith⟩

/-- A real enclosure [lo,hi] contains at least floor(hi-lo) integer slots.
When lo≤hi, the right side is the cardinality of its integer interval. -/
theorem integer_slots (lo hi : ℚ) : ⌊hi-lo⌋≤⌊hi⌋-⌈lo⌉+1 := by
  have h : ((⌊hi-lo⌋+⌈lo⌉-1:ℤ):ℚ)≤hi := by
    push_cast
    linarith only [Int.floor_le (hi-lo),Int.ceil_lt_add_one lo]
  have h' := Int.le_floor.mpr h
  omega

theorem enclosed_slots {lo hi x y w : ℚ} (low : lo≤x ∧ lo≤y) (high : x≤hi ∧ y≤hi)
    (width : w≤|y-x|) : ⌊w⌋≤⌊hi⌋-⌈lo⌉+1 :=
  (Int.floor_mono (width.trans (envelope low.1 low.2 high.1 high.2))).trans (integer_slots lo hi)

private theorem nonzero_parameter {r D c a t : ℤ} (unit : IsCoprime r c) (usable : ¬r ∣ a)
    (row : Row r D c a t) : ∃ h : ℤ, t=a+D*h ∧ r ∣ a*c-h ∧ h≠0 := by
  obtain ⟨h,ht,cong⟩ := parameter.mp row
  refine ⟨h,ht,cong,?_⟩
  rintro rfl
  exact usable (unit.dvd_of_dvd_mul_right (by simpa using cong))

/-- For either sign of a nonzero parameter h, increasing N/(P*Q) above
one can only widen the initial separation |a-t|≥D. -/
theorem usable_score {r D c a t : ℤ} {R : ℚ} (rho : 1≤R)
    (unit : IsCoprime r c) (ap : 0<a) (cap : a<D) (usable : ¬r ∣ a) (row : Row r D c a t) :
    (D:ℚ)≤|(a:ℚ)-t*R| := by
  obtain ⟨h,ht,_,hn⟩ := nonzero_parameter unit usable row
  have dp : 0<D := ap.trans cap
  rcases lt_or_gt_of_ne hn with neg|pos
  · have step := mul_le_mul_of_nonneg_left (show h≤-1 by omega) dp.le
    have low : t≤a-D := by linarith
    have lowQ : (t:ℚ)≤(a:ℚ)-D := by exact_mod_cast low
    have tn : (t:ℚ)≤0 := by exact_mod_cast (show t≤0 by omega)
    exact le_trans (by linarith only [mul_le_mul_of_nonpos_left rho tn,lowQ]) (le_abs_self _)
  · have step := mul_le_mul_of_nonneg_left (show 1≤h by omega) dp.le
    have high : a+D≤t := by linarith
    have highQ : (a:ℚ)+D≤(t:ℚ) := by exact_mod_cast high
    have tp : 0≤(t:ℚ) := by exact_mod_cast (show 0≤t by omega)
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left rho tp,highQ]) (neg_le_abs _)

theorem usable_spread {N m B P Q : ℚ} {r D c a t : ℤ} (p : 0<P) (order : P≤Q)
    (balanced : Q^2≤N) (unit : IsCoprime r c) (ap : 0<a) (cap : a<D) (usable : ¬r ∣ a)
    (row : Row r D c a t) :
    (Q-P)/m^2*D≤|label N m a t B Q-label N m a t B P| := by
  rw [spread p order]
  exact mul_le_mul_of_nonneg_left (usable_score (ratio_ge_one p order balanced) unit ap cap usable row)
    (div_nonneg (sub_nonneg.mpr order) (sq_nonneg m))

/-- On h=-1, take the largest allowed a in the required residue class.
This row minimizes the actual endpoint score for every balanced interval. -/
theorem optimal_score {r D c a t K A : ℤ} {R : ℚ} (rho : 1≤R)
    (unit : IsCoprime r c) (ap : 0<a) (cap : a≤K) (small : K<D)
    (apos : 0<A) (acap : A≤K)
    (last : ∀ b : ℤ, 0<b → b≤K → r ∣ b*c+1 → b≤A)
    (usable : ¬r ∣ a) (row : Row r D c a t) :
    |(A:ℚ)-(A-D)*R| ≤ |(a:ℚ)-t*R| := by
  have aQ : 0≤(a:ℚ) := by exact_mod_cast ap.le
  have dQ : (0:ℚ)≤D := by exact_mod_cast (ap.trans_le cap |>.trans small).le
  have AQ : 0≤(A:ℚ) := by exact_mod_cast apos.le
  have AD : (A:ℚ)≤D := by exact_mod_cast (acap.trans small.le)
  have aD : (a:ℚ)≤D := by exact_mod_cast (cap.trans small.le)
  have rp : 0≤R := by linarith
  have explicitScore : |(A:ℚ)-(A-D)*R|=(D:ℚ)*R-A*(R-1) := by
    rw [abs_of_nonneg (by nlinarith only [AQ,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr AD) rp])]
    ring
  rw [explicitScore]
  have upper : (D:ℚ)*R-A*(R-1)≤D*R := by nlinarith only [mul_nonneg AQ (sub_nonneg.mpr rho)]
  obtain ⟨h,ht,cong,hn⟩ := nonzero_parameter unit usable row
  rcases lt_trichotomy h (-1) with neg|minus|pos
  · have step := mul_le_mul_of_nonneg_left (show h≤-2 by omega) (show 0≤D by omega)
    have negT : (t:ℚ)≤ -(D:ℚ) := by exact_mod_cast (show t≤ -D by linarith)
    apply upper.trans
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right negT rp,aQ]) (le_abs_self _)
  · subst h
    have bound := last a ap cap (by simpa using cong)
    have bQ : (a:ℚ)≤A := by exact_mod_cast bound
    have tQ : (t:ℚ)=a-D := by exact_mod_cast (show t=a-D by linarith)
    rw [tQ]
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right bQ (sub_nonneg.mpr rho)]) (le_abs_self _)
  · have step := mul_le_mul_of_nonneg_left (show 1≤h by omega) (show 0≤D by omega)
    have tQ : (a:ℚ)+D≤(t:ℚ) := by exact_mod_cast (show a+D≤t by linarith)
    apply upper.trans
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right tQ rp,
      mul_le_mul_of_nonneg_left rho aQ]) (neg_le_abs _)

/-- The lower endpoint spread is attained by an actual usable row; intercepts
can vary between rows without affecting the comparison. -/
theorem optimal_usable {r D c K A : ℤ} {N m P Q : ℚ}
    (p : 0<P) (order : P≤Q) (balanced : Q^2≤N)
    (primeSize : 1<r) (small : K<D) (unit : IsCoprime r c)
    (apos : 0<A) (acap : A≤K) (classA : r ∣ A*c+1)
    (last : ∀ b : ℤ, 0<b → b≤K → r ∣ b*c+1 → b≤A) :
    Row r D c A (A-D) ∧ ¬r ∣ A ∧
    ∀ a t : ℤ, 0<a → a≤K → ¬r ∣ a → Row r D c a t → ∀ B C : ℚ,
      |label N m A ((A-D:ℤ):ℚ) C Q-label N m A ((A-D:ℤ):ℚ) C P| ≤
      |label N m a t B Q-label N m a t B P| := by
  obtain ⟨hit,good,_,_⟩ := usable_minimum primeSize small unit apos acap classA last
  refine ⟨hit,good,?_⟩
  intro a t ap cap usable row B C
  rw [spread p order,spread p order,Int.cast_sub]
  exact mul_le_mul_of_nonneg_left (optimal_score (ratio_ge_one p order balanced)
    unit ap cap small apos acap last usable row) (div_nonneg (sub_nonneg.mpr order) (sq_nonneg m))

private theorem ordered {P Q N m a t B : ℚ} (p : 0<P) (order : P≤Q) (balanced : Q^2≤N)
    (apos : 0≤a) : (t≤0 → label N m a t B P≤label N m a t B Q) ∧
      (a≤t → label N m a t B Q≤label N m a t B P) := by
  have rho := ratio_ge_one p order balanced
  have scale := div_nonneg (sub_nonneg.mpr order) (sq_nonneg m)
  constructor
  · intro nonpos
    apply sub_nonneg.mp
    rw [difference p (p.trans_le order)]
    exact mul_nonneg scale (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg nonpos (by linarith)).trans apos))
  · intro high
    apply sub_nonpos.mp
    rw [difference p (p.trans_le order)]
    have t0 := apos.trans high
    exact mul_nonpos_of_nonneg_of_nonpos scale (sub_nonpos.mpr (high.trans (by
      linarith only [mul_le_mul_of_nonneg_left rho t0])))

/-- The endpoints enclose the entire continuous lane. In this parameter
range every row has t<0 or t≥a, so there is no interior turning point. -/
theorem full_envelope {P x Q N m B : ℚ} {r D c a t : ℤ} (p : 0<P) (left : P≤x)
    (right : x≤Q) (balanced : Q^2≤N) (apos : 0<a) (cap : a<D) (row : Row r D c a t) :
    min (label N m a t B P) (label N m a t B Q) ≤ label N m a t B x ∧
    label N m a t B x ≤ max (label N m a t B P) (label N m a t B Q) := by
  have aQ : (0:ℚ)≤a := by exact_mod_cast apos.le
  have xp := p.trans_le left
  have partialBound : x^2≤N := le_trans (pow_le_pow_left₀ xp.le right 2) balanced
  have first := ordered (m:=m) (t:=(t:ℚ)) (B:=B) p left partialBound aQ
  have second := ordered (m:=m) (t:=(t:ℚ)) (B:=B) xp right balanced aQ
  obtain ⟨h,ht,_⟩ := parameter.mp row
  have dp := (apos.trans cap).le
  by_cases hn : h<0
  · have step := mul_le_mul_of_nonneg_left (show h≤-1 by omega) dp
    have low : (t:ℚ)≤0 := by exact_mod_cast (show t≤0 by linarith)
    exact ⟨(min_le_left ..).trans (first.1 low),(second.1 low).trans (le_max_right ..)⟩
  · have step := mul_nonneg dp (le_of_not_gt hn)
    have high : (a:ℚ)≤t := by exact_mod_cast (show a≤t by omega)
    exact ⟨(min_le_right ..).trans (second.2 high),(first.2 high).trans (le_max_left ..)⟩

/-- The first and last integers in the residue-one lane of the public
balanced interval. Both neighboring lane points lie outside the interval. -/
theorem control_endpoints :
    2*(21249034-1:ℕ)^2<903042877286993 ∧ 903042877286993≤2*(21249034:ℕ)^2 ∧
    (30050671:ℕ)^2≤903042877286993 ∧ 903042877286993<(30050671+1:ℕ)^2 ∧
    (21249593:ℕ)%1547=1 ∧ (30050476:ℕ)%1547=1 ∧
    21249593-1547<(21249034:ℕ) ∧ (21249034:ℕ)≤21249593 ∧
    30050476≤(30050671:ℕ) ∧ 30050671<(30050476+1547:ℕ) ∧
    ((30050476-21249593:ℕ)/1547)+1=5690 := by decide +kernel

theorem control_widths (B : ℚ) :
    |label 903042877286993 1547 7 7 B 30050476-label 903042877286993 1547 7 7 B 21249593|=
      6808329872009025/638560384456268 ∧
    |label 903042877286993 1547 36 (-185) B 30050476-label 903042877286993 1547 36 (-185) B 21249593|=
      698901579070482611/638560384456268 ∧
    (30050476-21249593:ℚ)/1547^2*(221-2*39)=62579/119 ∧
    (30050476-21249593:ℚ)/1547^2*221=5689/7 := by
  rw [spread (by norm_num) (by norm_num),spread (by norm_num) (by norm_num)]
  norm_num
  rw [abs_of_nonneg (by norm_num : 0≤(1851377449815075:ℚ)/638560384456268),
    abs_of_nonneg (by norm_num : 0≤(190051106138519353:ℚ)/638560384456268)]
  norm_num

/-- Any contiguous enclosure of both rational endpoint labels for a row usable
at seven contains at least 1,094 integer slots on this lane. -/
theorem control_enclosure {a t : ℤ} (pos : 0<a) (cap : a≤39) (usable : ¬7 ∣ a)
    (row : Row 7 221 6 a t) (lo hi B : ℚ)
    (low : lo≤label 903042877286993 1547 a t B 21249593 ∧ lo≤label 903042877286993 1547 a t B 30050476)
    (high : label 903042877286993 1547 a t B 21249593≤hi ∧ label 903042877286993 1547 a t B 30050476≤hi) :
    1094≤⌊hi⌋-⌈lo⌉+1 := by
  have cmp := (optimal_usable (N:=903042877286993) (m:=1547) (P:=21249593) (Q:=30050476)
    (r:=7) (D:=221) (c:=6) (A:=36) (K:=39) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) ⟨1,-1,by decide⟩ (by decide) (by decide) (by decide)
    (by intro b bp bc h; omega)).2.2 _ _ pos cap usable row B 0
  change |label _ _ 36 (-185) 0 30050476-label _ _ 36 (-185) 0 21249593|≤_ at cmp
  rw [(control_widths 0).2.1] at cmp
  simpa only [show ⌊(698901579070482611:ℚ)/638560384456268⌋=(1094:ℤ) by norm_num] using
    enclosed_slots low high cmp

/-- Genuine row lifts attain the two finite contiguous envelopes. The short
row contains 11 integer slots and the best usable row contains exactly 1,094. -/
theorem control_slots :
    QuadraticCollisionRows.Encodes 903042877286993 1547 1 36 825 (-69807080074) (-185) ∧
    QuadraticCollisionRows.intercept 1547 1 7 320=495026 ∧
    QuadraticCollisionRows.intercept 1547 1 36 825=1276203 ∧
    ⌈label 903042877286993 1547 7 7 495026 30050476⌉=176 ∧
    ⌊label 903042877286993 1547 7 7 495026 21249593⌋=186 ∧
    ⌈label 903042877286993 1547 36 (-185) 1276203 21249593⌉= -2964 ∧
    ⌊label 903042877286993 1547 36 (-185) 1276203 30050476⌋= -1871 := by
  norm_num [label,QuadraticCollisionRows.Encodes,QuadraticCollisionRows.intercept]

end PrimeFactors.SieveSlopeWindow
