import PrimeFactors.QuotientStripMultiplierSupport

/-!
# Two integer radii for all the Lehman windows of a fixed product

A search can compute one integer cutoff per input. It selects the largest
possible integer gap at each multiplier. Start at the ceiling square root
of 4hN, retain the original congruence, and compare the squared trace to
4hN plus the chosen squared radius. The replacement preserves exactly the
square hits. It can eliminate nonsquare labels from the original interval.
-/

namespace PrimeFactors.QuotientStripIntegerRadius

open QuotientStripMultiplierSupport QuotientStripGlobalSquare

/-- Integer part of sqrt(N/(r+1)) at the floor cube root r. -/
def base (N r : ℕ) : ℕ := if r^2*(r+1)≤N then r else r-1

/-- Deficit to the next squared radius; always positive at the genuine r. -/
def deficit (N r : ℕ) : ℕ := (r+1)*(base N r+1)^2-N

def cutoff (N r : ℕ) : ℕ := N/(16*(r+1)*deficit N r)

def radius (N r h : ℕ) : ℕ := if h≤cutoff N r then base N r+1 else base N r

theorem base_bounds {N r : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3) :
    (r+1)*(base N r)^2≤N ∧ N<(r+1)*(base N r+1)^2 ∧ r≤base N r+1 := by
  unfold base
  split_ifs with high
  · exact ⟨by nlinarith only [high],by nlinarith only [top],by omega⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
    simp only [Nat.succ_sub_one]
    refine ⟨?_,?_,by omega⟩
    · nlinarith only [cube,Nat.zero_le t,sq_nonneg (t:ℤ)]
    · exact lt_of_not_ge (by simpa only [Nat.succ_eq_add_one,mul_comm] using high)

private theorem no_larger {N r h d : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3) (hp : 0<h)
    (cap : 16*h*(r+1)^2*d^2≤N*(16*h*(r+1)+1)) : d≤base N r+1 := by
  let s := r+1
  let t := base N r
  obtain ⟨_,above,close⟩ := base_bounds rp cube top
  change N<s*(t+1)^2 at above
  change r≤t+1 at close
  change N<s^3 at top
  change 16*h*s^2*d^2≤N*(16*h*s+1) at cap
  change d≤t+1
  apply le_of_not_gt
  intro big
  have far := Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show t+2≤d from big) 2)
  have bracket : s*(t+1)^2+s^2≤s*(t+2)^2 := by
    have width : s≤2*t+3 := by dsimp [s]; omega
    nlinarith only [Nat.mul_le_mul_left s width]
  have raw : N+s^2≤s*d^2 := (Nat.add_le_add_right above.le _).trans (bracket.trans far)
  have lifted := Nat.mul_le_mul_left (16*h*s) raw
  have bigger := Nat.le_mul_of_pos_left (s^3) (show 0<16*h by positivity)
  nlinarith only [cap,lifted,top,bigger]

theorem border_iff {N r h : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3) :
    16*h*(r+1)^2*(base N r+1)^2≤N*(16*h*(r+1)+1) ↔ h≤cutoff N r := by
  have above := (base_bounds rp cube top).2.1
  have pos : 0<deficit N r := Nat.sub_pos_of_lt above
  have sum : deficit N r+N=(r+1)*(base N r+1)^2 := Nat.sub_add_cancel above.le
  rw [cutoff,Nat.le_div_iff_mul_le (by positivity)]
  have expr : 16*h*(r+1)^2*(base N r+1)^2=h*(16*(r+1)*(deficit N r+N)) := by rw [sum]; ring
  rw [expr]
  constructor <;> intro cap <;> nlinarith only [cap]

/-- Exact integer form of the real gap bound for every positive multiplier.
The larger of the only two possible radii occurs precisely through cutoff. -/
theorem gap_iff {N r h d : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3) (hp : 0<h) :
    16*h*(r+1)^2*d^2≤N*(16*h*(r+1)+1) ↔ d≤radius N r h := by
  have low := (base_bounds rp cube top).1
  have border := border_iff (h:=h) rp cube top
  have pass {d : ℕ} (small : d≤base N r) : 16*h*(r+1)^2*d^2≤N*(16*h*(r+1)+1) := by
    have le := (Nat.mul_le_mul_left (r+1) (Nat.pow_le_pow_left small 2)).trans low
    nlinarith only [Nat.mul_le_mul_left (16*h*(r+1)) le,Nat.zero_le N]
  unfold radius
  split_ifs with early
  · refine ⟨no_larger rp cube top hp,fun dt => ?_⟩
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dt 2)).trans (border.mpr early)
  · refine ⟨fun cap => ?_,pass⟩
    have dt := no_larger rp cube top hp cap
    have ne : d≠base N r+1 := by intro eq; exact early (border.mp (eq ▸ cap))
    omega

private theorem window_of_upper {N r h z d : ℕ} (hp : 0<h) (hr : h≤r)
    (lower : 4*h*N≤z^2) (upper : z^2≤4*h*N+d^2)
    (gap : 16*h*(r+1)^2*d^2≤N*(16*h*(r+1)+1)) : Window N r h z := by
  refine ⟨hp,hr,lower,?_⟩
  rw [mul_pow]
  unfold denominator
  have bound := Nat.mul_le_mul_right ((8*h*(r+1))^2) upper
  nlinarith only [bound,Nat.mul_le_mul_left (4*h) gap]

/-- On exact square rows this radius is equivalent to the full Lehman window. -/
theorem window_iff {N r h z d : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3)
    (hp : 0<h) (hr : h≤r) (row : Row N h z d) :
    Window N r h z ↔ d≤radius N r h := by
  refine ⟨fun win => (gap_iff rp cube top hp).mp (gap_cap win row),fun bound => ?_⟩
  change z^2=d^2+4*h*N at row
  exact window_of_upper hp hr (by omega) (by omega) ((gap_iff rp cube top hp).mpr bound)

/-- For integer labels, [4hN, 4hN+radius²] on the squared sum contains
exactly the square rows of the original narrow window. -/
theorem row_endpoints {N r h z d : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3)
    (hp : 0<h) (hr : h≤r) (row : Row N h z d) :
    Window N r h z ↔ 4*h*N≤z^2 ∧ z^2≤4*h*N+(radius N r h)^2 := by
  rw [window_iff rp cube top hp hr row]
  change z^2=d^2+4*h*N at row
  rw [row]
  constructor
  · intro le
    have sq := Nat.pow_le_pow_left le 2
    omega
  · rintro ⟨_,hi⟩
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (show d^2≤(radius N r h)^2 by omega)

/-- A single endpoint square root finds the first possible sum. The upper
test uses only integer multiplication, addition and comparison. -/
def scanLabel (N r h z : ℕ) : Prop :=
  (4*h*N-1).sqrt+1≤z ∧ z^2≤4*h*N+(radius N r h)^2

private theorem bottom_iff {A z : ℕ} (ap : 0<A) : (A-1).sqrt+1≤z ↔ A≤z^2 := by
  constructor
  · intro small
    have lower := Nat.sqrt_lt'.mp (show (A-1).sqrt<z from small)
    omega
  · intro lower
    exact Nat.sqrt_lt'.mpr (show A-1<z^2 by omega)

/-- Every visited label lies inside the original interval, even when its
discriminant is a nonsquare. -/
theorem scan_subset {N r h z : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3)
    (hp : 0<h) (hr : h≤r) (label : scanLabel N r h z) : Window N r h z := by
  have np := (pow_pos rp 3).trans_le cube
  exact window_of_upper hp hr ((bottom_iff (by positivity)).mp label.1) label.2
    ((gap_iff rp cube top hp).mpr le_rfl)

/-- The one-root label interval, the scan's original congruence, and an
actual integer-square equation characterize exactly the same hits. -/
theorem hit_iff {N r h z d : ℕ} (rp : 0<r) (cube : r^3≤N) (top : N<(r+1)^3)
    (hp : 0<h) (hr : h≤r) :
    Hit N r h z d ↔ scanLabel N r h z ∧ Congruence N h z ∧ Row N h z d := by
  have np := (pow_pos rp 3).trans_le cube
  constructor
  · rintro ⟨win,congruence,row⟩
    obtain ⟨lo,hi⟩ := (row_endpoints rp cube top hp hr row).mp win
    exact ⟨⟨(bottom_iff (by positivity)).mpr lo,hi⟩,congruence,row⟩
  · rintro ⟨label,congruence,row⟩
    exact ⟨scan_subset rp cube top hp hr label,congruence,row⟩

/-- An empty exceptional prefix is possible on an ordinary odd prime product. -/
theorem no_exception_control :
    5*7=35 ∧ base 35 3=2 ∧ cutoff 35 3=0 ∧ radius 35 3 1=2 ∧
      Hit 35 3 1 12 2 ∧ (12+2).gcd 35=7 := by
  unfold Hit Window Congruence Row denominator radius cutoff deficit base
  decide

/-- Equality in the cutoff division is attained by a square exactly at the
original upper endpoint. The next multiplier uses the smaller radius. -/
theorem equality_control :
    17^3≤5184 ∧ 5184<18^3 ∧ base 5184 17=16 ∧ deficit 5184 17=18 ∧
    cutoff 5184 17=1 ∧ 16*1*18*18=5184 ∧ radius 5184 17 1=17 ∧ radius 5184 17 2=16 ∧
    Row 5184 1 145 17 ∧ Window 5184 17 1 145 ∧
    (145*denominator 17 1)^2=4*1*5184*(denominator 17 1+1)^2 := by
  unfold base deficit cutoff radius Row Window denominator
  decide +kernel

/-- A balanced odd semiprime has a genuine proper split at the exceptional
larger radius, with multiplier equal to the final allowed index. -/
theorem semiprime_control :
    Nat.Prime 7069 ∧ Nat.Prime 13679 ∧ 7069*13679=96696851 ∧
    7069<13679 ∧ 13679<2*7069 ∧ 458^3≤96696851 ∧ 96696851<459^3 ∧
    base 96696851 458=458 ∧ cutoff 96696851 458=2 ∧
    radius 96696851 458 2=459 ∧ radius 96696851 458 3=458 ∧
    Hit 96696851 458 2 27817 459 ∧ (27817+459).gcd 96696851=7069 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  unfold Hit Row Window Congruence denominator radius cutoff deficit base
  decide +kernel

end PrimeFactors.QuotientStripIntegerRadius
