import PrimeFactors.FermatRootUpdate

/-! A complementary range where the guarded two-division update always
needs its fallback. It can be bypassed before spending either division. -/
namespace PrimeFactors.FermatEarly
open FermatFrontier

/-- At every relevant offset after the first, the residual is small enough
that the power-of-two cap on the first division is inactive. -/
private theorem window {N j : ℕ} (start : 2 ≤ j) (size : 2^23*j^5 ≤ N.sqrt) :
    let s := N.sqrt
    let a := s+j
    let r := (a^2-N).sqrt
    let R := residual N a
    3 ≤ r ∧ 8*r ≤ s ∧ 2*r^2 ≤ 5*j*s ∧ 2*s ≤ R ∧ R ≤ (2*r+1)*r := by
  let s := N.sqrt
  let a := s+j
  let D := a^2-N
  let r := D.sqrt
  have grow : j ≤ j^5 := Nat.le_self_pow (by decide) j
  have long : 192*j ≤ s := (Nat.mul_le_mul (by decide : 192 ≤ 2^23) grow).trans size
  have lo : s^2 ≤ N := Nat.sqrt_le' _
  have hi : N < (s+1)^2 := Nat.lt_succ_sqrt' _
  have cover : (s+j)^2 ≤ D+N := by dsimp [D,a]; omega
  have near : 2*a ≤ D := by
    have d : 2*s ≤ j*s := Nat.mul_le_mul_right s start
    have e : 2*j ≤ j*j := Nat.mul_le_mul_right j start
    dsimp [a]
    nlinarith only [cover,hi,d,e]
  have high : 2*r^2 ≤ 5*j*s := by
    have jle : 2*j ≤ s := by omega
    have fit : r^2 ≤ D := Nat.sqrt_le' D
    have eq : D+N = (s+j)^2 := Nat.sub_add_cancel (hi.le.trans (Nat.pow_le_pow_left (by omega) _))
    nlinarith only [lo,fit,eq,Nat.mul_le_mul_left j jle]
  have big : 3 ≤ r := by
    apply Nat.le_sqrt'.mpr
    dsimp [a] at near
    omega
  have small : 8*r ≤ s := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith only [high,Nat.mul_le_mul_right s long]
  have gap : D < (r+1)^2 := Nat.lt_succ_sqrt' _
  have rounding : D ≤ r^2+2*r := by nlinarith only [gap]
  have power : 3*r ≤ r^2 := by simpa [pow_two] using Nat.mul_le_mul_right r big
  change 3 ≤ r ∧ 8*r ≤ s ∧ 2*r^2 ≤ 5*j*s ∧ 2*s ≤ D-r^2+2*a ∧
    D-r^2+2*a ≤ (2*r+1)*r
  refine ⟨big,small,high,by dsimp [a]; omega,?_⟩
  have low : r^2 ≤ D := Nat.sqrt_le' _
  have excess : D-r^2 ≤ 2*r := by omega
  nlinarith only [near,rounding,power,excess]

private theorem quotient_bounds {s r R : ℕ} (big : 3 ≤ r) (short : 8*r ≤ s)
    (lo : 2*s ≤ R) (hi : R ≤ (2*r+1)*r) :
    let u := R/(2*r+1)
    let k := jump r R (powerBound R)
    u ≤ powerBound R ∧ k ≤ u ∧ k ≤ r ∧ s ≤ 2*k*r := by
  let u := R/(2*r+1)
  have pay : u*(2*r+1) ≤ R := Nat.div_mul_le_self ..
  have ur : u ≤ r := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<2*r+1)
    exact pay.trans (by simpa only [mul_comm] using hi)
  have uw : u ≤ powerBound R := by
    have lower : u^2 ≤ R := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left u (by omega : u ≤ 2*r+1)).trans pay
    apply Nat.mul_self_le_mul_self_iff.mp
    simpa only [pow_two] using lower.trans (powerBound_sq _)
  have pos : 1 ≤ u := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  let k := R/(2*r+u)
  have eq : jump r R (powerBound R) = k := by
    unfold jump
    rw [min_eq_right uw]
  have upper : k ≤ u :=
    (Nat.le_div_iff_mul_le (by omega : 0<2*r+1)).mpr
      ((Nat.mul_le_mul_left k (by omega : 2*r+1 ≤ 2*r+u)).trans (Nat.div_mul_le_self ..))
  have below : R < (k+1)*(2*r+u) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<2*r+u)).mp (Nat.lt_succ_self _)
  have scale : s ≤ 2*k*r := by
    nlinarith only [short,lo,below,ur,Nat.mul_le_mul_left k ur,Nat.zero_le (k*r)]
  dsimp only
  rw [eq]
  exact ⟨uw,upper,by omega,scale⟩

/-- In the early range the jump is too large for a small cubic error.
Raising the root bound to the fifth power and the lower estimate to the
sixth leaves the coefficient inequality 32² · 5⁵ · 2⁶ ≤ 2²³ · 2⁵. -/
theorem large_jump {s j r k : ℕ} (size : 2^23*j^5 ≤ s) (upper : 2*r^2 ≤ 5*j*s)
    (low : s ≤ 2*k*r) (rp : 0 < r) : 32*r^2 ≤ k^3 := by
  have root := Nat.pow_le_pow_left upper 5
  have scale := Nat.mul_le_mul_right (s^5) size
  have jump := Nat.pow_le_pow_left low 6
  apply Nat.mul_self_le_mul_self_iff.mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos rp 6)
  nlinarith only [root, scale, jump, Nat.zero_le (k^6*r^6)]

/-- A 2,048-bit input has floor root at least 2^1023. -/
theorem large_scale {N j : ℕ} (size : 2^2047 ≤ N) (early : j ≤ 2^200) :
    2^23*j^5 ≤ N.sqrt := by
  have root : 2^1023 ≤ N.sqrt := Nat.le_sqrt'.mpr
    ((by decide +kernel : ((2:ℕ)^1023)^2 ≤ 2^2047).trans size)
  exact (Nat.mul_le_mul_left (2^23) (Nat.pow_le_pow_left early 5)).trans
    ((by decide +kernel : (2:ℕ)^23*(2^200)^5 ≤ 2^1023).trans root)

/-- In the uncapped branch of the jump, the cubic test below forces the
new root to exceed the only trial root. The guarded step must fall back. -/
theorem fallback_of_large_jump {r R u k : ℕ} (first : u = R/(2*r+1))
    (second : k = R/(2*r+u)) (ku : k ≤ u) (kr : k ≤ r) (rp : 3 ≤ r)
    (large : 32*r^2 ≤ k^3) :
    (r+k+2)^2 ≤ r^2+R+1 := by
  have low : k*(2*r+u) ≤ R := by rw [second]; exact Nat.div_mul_le_self _ _
  have high : R < (u+1)*(2*r+1) := by
    rw [first]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
  have overhead : (2*r+1)*(4*r+5*k+3) + k^2 ≤ 32*r^2 := by
    have cmp := Nat.mul_le_mul (by omega : 3*(2*r+1) ≤ 7*r)
      (by omega : 4*r+5*k+3 ≤ 10*r)
    nlinarith only [cmp,Nat.zero_le (r^2),Nat.pow_le_pow_left kr 2]
  have paid : (2*r+1)*(4*r+5*k+3)+k^2 ≤ k^2*u := by
    nlinarith only [overhead,large,Nat.mul_le_mul_left (k^2) ku]
  have gap : k^2+4*r+4*k+3 ≤ k*u := by
    apply Nat.le_of_mul_le_mul_left (c:=2*r+1) _ (by omega)
    nlinarith only [paid,Nat.mul_le_mul_left k (low.trans high.le)]
  nlinarith only [gap,low]

/-- The trial root plus one is still too small. The guard must take the
fallback branch at every such position, regardless of earlier hits. -/
theorem early {N j : ℕ} (start : 2 ≤ j) (size : 2^23*j^5 ≤ N.sqrt) :
    let a := N.sqrt+j
    let D := a^2-N
    let r := D.sqrt
    (FermatRootUpdate.base a D r + 2)^2 ≤ D+2*a+1 := by
  let a := N.sqrt+j
  let D := a^2-N
  let r := D.sqrt
  let R := residual N a
  let u := R/(2*r+1)
  let k := jump r R (powerBound R)
  obtain ⟨big,short,high,lo,hi⟩ := window start size
  obtain ⟨inactive,ku,kr,low⟩ := quotient_bounds big short lo hi
  have large := large_jump size high low (by omega)
  have eq : k=R/(2*r+u) := by
    unfold k jump
    rw [min_eq_right inactive]
  have fail := fallback_of_large_jump rfl eq ku kr big large
  have sq : r^2 ≤ D := Nat.sqrt_le' _
  have identity : r^2+R = D+2*a := by
    change r^2+(D-r^2+2*a)=_
    omega
  change (r+k+2)^2 ≤ D+2*a+1
  change (r+k+2)^2 ≤ r^2+R+1 at fail
  rw [identity] at fail
  exact fail

/-- A one-time bit-length calculation can select one whole block of offsets. -/
theorem dyadic {N j h : ℕ} (start : 2 ≤ j) (stop : j ≤ 2^h)
    (pos : 0 < N.sqrt) (bits : 23+5*h ≤ N.sqrt.log2) :
    let a := N.sqrt+j
    let D := a^2-N
    (FermatRootUpdate.base a D D.sqrt + 2)^2 ≤ D+2*a+1 := by
  apply early start
  calc
    2^23 * j^5 ≤ 2^23 * (2^h)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left stop _)
    _ = 2^(23+5*h) := by rw [←pow_mul,←pow_add,Nat.mul_comm h]
    _ ≤ N.sqrt := (Nat.le_log2 pos.ne').mp bits

private theorem first_estimate {s D r R L : ℕ} (lo : L^2 ≤ 2*s) (hi : s < L^2)
    (wide : 12 ≤ L) (small : D ≤ 2*s+1) (fit : r^2 ≤ D) (gap : D ≤ r^2+2*r)
    (eq : R = D-r^2+2*(s+1)) :
    L^2 ≤ R ∧ 3*R ≤ 7*L^2 ∧ r ≤ 2*L := by
  have bound : r ≤ 2*L := by
    apply Nat.mul_self_le_mul_self_iff.mp
    nlinarith only [fit,small,hi,Nat.zero_le (L^2)]
  have pad : 12*L ≤ L^2 := by simpa [pow_two] using Nat.mul_le_mul_right L wide
  exact ⟨by omega,by omega,bound⟩

private theorem first_power {h R : ℕ} (lo : (2^h)^2 ≤ R) (hi : 3*R ≤ 7*(2^h)^2) :
    powerBound R = 2*2^h := by
  rw [←pow_mul] at lo hi
  have rp : R ≠ 0 := (lt_of_lt_of_le (by positivity) lo).ne'
  have low : h*2 ≤ R.log2 := (Nat.le_log2 rp).mpr lo
  have high : R.log2 < h*2+2 := (Nat.log2_lt rp).mpr (by rw [pow_add]; omega)
  rw [powerBound,show (R.log2+2)/2=h+1 by omega,pow_succ,mul_comm]

/-- At the first midpoint the width fixes the power-of-two cap,
even though the discriminant can be as small as one. -/
private theorem first_data {N : ℕ} (size : 2^2047 ≤ N) (cap : N < 2^2048) :
    let a := N.sqrt+1
    let D := a^2-N
    let r := D.sqrt
    let R := residual N a
    let L : ℕ := 2^512
    2^20 ≤ L ∧ L^2 ≤ R ∧ 3*R ≤ 7*L^2 ∧ r ≤ 2*L ∧ powerBound R = 2*L := by
  let s := N.sqrt
  let D := (s+1)^2-N
  let r := D.sqrt
  let R := residual N (s+1)
  let L : ℕ := 2^512
  have lo : 2^1023 ≤ s := Nat.le_sqrt'.mpr
    ((by decide +kernel : ((2 : ℕ)^1023)^2 ≤ 2^2047).trans size)
  have hi : s < L^2 := Nat.sqrt_lt'.mpr
    (cap.trans_le (by decide +kernel : (2 : ℕ)^2048 ≤ ((2^512)^2)^2))
  have small : D ≤ 2*s+1 := by
    have eq : D+N = (s+1)^2 := Nat.sub_add_cancel (Nat.lt_succ_sqrt' N).le
    nlinarith only [eq,show s^2 ≤ N from Nat.sqrt_le' N]
  have gap : D ≤ r^2+2*r := by
    nlinarith only [show D < (r+1)^2 from Nat.lt_succ_sqrt' D]
  have base : L^2 ≤ 2*s :=
    (by decide +kernel : ((2 : ℕ)^512)^2 ≤ 2*2^1023).trans (Nat.mul_le_mul_left 2 lo)
  obtain ⟨floor,ceiling,bound⟩ := first_estimate (R:=R) base hi
    (by decide +kernel) small (Nat.sqrt_le' D) gap rfl
  exact ⟨by decide +kernel,floor,ceiling,bound,first_power floor ceiling⟩

/-- At the first midpoint the cap may be active. A gap of 128 between
the two quotients already guarantees that the trial is too small. -/
private theorem first_jump {L r R : ℕ} (big : 2^20 ≤ L) (lo : L^2 ≤ R)
    (hi : 3*R ≤ 7*L^2) (small : r ≤ 2*L) :
    (r+jump r R (2*L)+2)^2 ≤ r^2+R+1 := by
  let u := min (2*L) (R/(2*r+1))
  let k := R/(2*r+u)
  have ul : u ≤ 2*L := min_le_left ..
  have lower {d : ℕ} (dp : 0 < d) (ds : d ≤ 6*L) : L ≤ 7*(R/d) := by
    have fit : R < (R/d+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
    apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
    nlinarith only [lo,fit,Nat.mul_le_mul_left (R/d+1) ds,
      Nat.mul_le_mul_left L (show 6 ≤ R/d by
        apply (Nat.le_div_iff_mul_le dp).mpr
        nlinarith only [ds,lo,Nat.mul_le_mul_left L (show 36 ≤ L by omega)])]
  have up : L ≤ 7*u := by
    by_cases active : 2*L ≤ R/(2*r+1)
    · rw [show u = 2*L from min_eq_left active]; omega
    rw [show u = R/(2*r+1) from min_eq_right (le_of_not_ge active)]
    exact lower (by omega) (by omega)
  have kp : L ≤ 7*k := lower (by omega) (by omega)
  have pay : k*(2*r+u) ≤ R := Nat.div_mul_le_self ..
  have gap : k+128 ≤ u := by
    by_cases active : 2*L ≤ R/(2*r+1)
    · have eq : u = 2*L := min_eq_left active
      rw [eq] at pay ⊢
      apply Nat.le_of_mul_le_mul_right _ (show 0<L by omega)
      nlinarith only [hi,pay,Nat.zero_le (k*r),Nat.mul_le_mul_left L (show 256 ≤ L by omega)]
    have eq : u = R/(2*r+1) := min_eq_right (le_of_not_ge active)
    have high : R < (u+1)*(2*r+1) := by
      rw [eq]
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    by_contra h
    have cmp := Nat.mul_le_mul_right r (Nat.succ_le_of_lt (lt_of_not_ge h))
    have low := Nat.mul_le_mul kp up
    have grow := Nat.mul_le_mul_left L big
    nlinarith only [low,grow,small,ul,cmp,pay,high,big]
  change (r+k+2)^2 ≤ r^2+R+1
  nlinarith only [Nat.mul_le_mul_left k gap,pay,kp,small,big]

/-- For exactly 2,048 bits the first transition also has to fall back.
This covers every offset through 2^200, including both endpoints. -/
theorem full_width {N j : ℕ} (size : 2^2047 ≤ N) (cap : N < 2^2048)
    (start : 1 ≤ j) (stop : j ≤ 2^200) :
    let a := N.sqrt+j
    let D := a^2-N
    (FermatRootUpdate.base a D D.sqrt + 2)^2 ≤ D+2*a+1 := by
  by_cases later : 2 ≤ j
  · exact early later (large_scale size stop)
  obtain rfl : j = 1 := by omega
  let a := N.sqrt+1
  let D := a^2-N
  let r := D.sqrt
  let R := residual N a
  obtain ⟨big,lo,hi,small,w⟩ := first_data size cap
  have bound := first_jump big lo hi small
  have sq : r^2 ≤ D := Nat.sqrt_le' _
  have identity : r^2+R = D+2*a := by
    change r^2+(D-r^2+2*a)=_
    omega
  change (r+jump r R (powerBound R)+2)^2 ≤ D+2*a+1
  rw [←identity, w]
  exact bound

end PrimeFactors.FermatEarly
