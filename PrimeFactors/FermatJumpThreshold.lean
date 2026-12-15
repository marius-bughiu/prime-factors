import PrimeFactors.FermatJumpError

/-! A sufficient prefix length for recovering the next Fermat cutoff with
two divisions and a single correction. No search success is assumed. -/
namespace PrimeFactors.FermatJumpThreshold
open FermatFrontier

private theorem fifth_power {s j r : ℕ} (sp : 0 < s) (scale : 4*j*s ≤ 3*r^2)
    (late : 64*s < j^5) : 16*s^3 < r^5 := by
  have size := Nat.pow_le_pow_left scale 5
  have grow := Nat.mul_lt_mul_of_pos_right late (pow_pos sp 5)
  by_contra! short
  have shrink := Nat.pow_le_pow_left short 2
  nlinarith only [size, grow, shrink, Nat.zero_le (s^6)]

private theorem cubic_budget {s r u : ℕ} (size : 16*s^3 < r^5)
    (estimate : u*r ≤ 4*s) :
    u ≤ 2*r+1 ∧ u^3 < (2*r+1)*(2*r+u) := by
  have cubed := Nat.pow_le_pow_left estimate 3
  have small : u^3 < 4*r^2 := by
    by_contra! large
    have cmp := Nat.mul_le_mul_right (r^3) large
    nlinarith only [cmp, cubed, size]
  constructor
  · by_contra! large
    have bound := Nat.pow_le_pow_left large.le 3
    nlinarith only [bound,small,Nat.zero_le (r^3),Nat.zero_le (r^2),Nat.zero_le r]
  · nlinarith only [small,Nat.zero_le (r*u),Nat.zero_le r,Nat.zero_le u]

/-- At the midpoint a = s + j, the discriminant is at least 7js/4.
The floor root r is at least eight, so the discarded fractional part of
the root costs at most a quarter of r² in this estimate. -/
private theorem root_scale {N j : ℕ} (start : 8 ≤ j) (stop : j ≤ N.sqrt) :
    4*j*N.sqrt ≤ 3*((N.sqrt+j)^2-N).sqrt^2 := by
  let s := N.sqrt
  let D := (s+j)^2-N
  let r := D.sqrt
  have bound : N ≤ s^2+2*s := by
    have h := Nat.lt_succ_sqrt' N
    change N < (s+1)^2 at h
    nlinarith only [h]
  have tall : 7*j*s ≤ 4*D := by
    have cover : (s+j)^2 ≤ D+N := by dsimp [D]; omega
    nlinarith only [bound,cover,Nat.mul_le_mul_right s start,Nat.zero_le (j^2)]
  have eight : 8 ≤ r := by
    apply Nat.le_sqrt'.mpr
    have ss : 8 ≤ s := start.trans stop
    have product := Nat.mul_le_mul start ss
    nlinarith only [product,tall]
  have short : 4*D ≤ 5*r^2 := by
    have h : D < (r+1)^2 := Nat.lt_succ_sqrt' _
    nlinarith only [h,Nat.mul_le_mul_right r eight]
  change 4*j*s ≤ 3*r^2
  nlinarith only [tall,short,Nat.zero_le (r^2)]

/-- The two inequalities needed by the one-correction error estimate hold
for every truncation cap w once j⁵ exceeds 64 times the floor root of N. -/
theorem threshold {N j : ℕ} (w : ℕ) (start : 8 ≤ j) (stop : j ≤ N.sqrt)
    (late : 64*N.sqrt < j^5) :
    let a := N.sqrt+j
    let r := (a^2-N).sqrt
    let u := min w (residual N a / (2*r+1))
    u ≤ 2*r+1 ∧ u^3 < (2*r+1)*(2*r+u) := by
  let a := N.sqrt+j
  let D := a^2-N
  let r := D.sqrt
  let u := min w (residual N a / (2*r+1))
  have large := fifth_power (by omega : 0 < N.sqrt) (root_scale start stop) late
  apply cubic_budget large
  have div : u*(2*r+1) ≤ residual N a :=
    (Nat.le_div_iff_mul_le (by omega)).mp (min_le_right ..)
  have bound : r ≤ a := Nat.mul_self_le_mul_self_iff.mp
    (by simpa only [pow_two] using (Nat.sqrt_le' D).trans (Nat.sub_le ..))
  have gap : D < (r+1)^2 := Nat.lt_succ_sqrt' D
  have high : residual N a ≤ 8*N.sqrt := by
    change D-r^2+2*a ≤ 8*N.sqrt
    have small : D ≤ r^2+2*r := by nlinarith only [gap]
    have top : a ≤ 2*N.sqrt := by dsimp [a]; omega
    omega
  change u*r ≤ 4*N.sqrt
  nlinarith only [div,high,Nat.zero_le u]

/-- A single comparison after the jump now recovers the exact next cutoff. -/
theorem corrected_cut {N j : ℕ} (start : 8 ≤ j) (stop : j ≤ N.sqrt)
    (late : 64*N.sqrt < j^5) :
    let a := N.sqrt+j
    let r := (a^2-N).sqrt
    let R := residual N a
    a+1+FermatJumpError.corrected r R (powerBound R) = nextCut N a := by
  let a := N.sqrt+j
  let r := (a^2-N).sqrt
  let R := residual N a
  have positive : 0 < N := Nat.sqrt_pos.mp (by omega)
  have small : r < a := Nat.sqrt_lt'.mpr (by
    have above : N < a^2 := (Nat.lt_succ_sqrt' N).trans_le
      (Nat.pow_le_pow_left (by dsimp [a]; omega) _)
    omega)
  have sq : r^2 ≤ a^2-N := Nat.sqrt_le' _
  have big : 2*r+1 ≤ R := by change 2*r+1 ≤ a^2-N-r^2+2*a; omega
  have bridge : r^2+R = a^2-N+2*a := by
    change r^2+(a^2-N-r^2+2*a) = _
    omega
  obtain ⟨le,lt⟩ := threshold (powerBound R) start stop late
  change a+1+FermatJumpError.corrected r R (powerBound R) = nextCut N a
  rw [FermatJumpError.corrected_eq big (powerBound_sq R) le lt.le, bridge, nextCut]

/-- A fixed sufficient threshold for every product of at most 2,048 bits. -/
theorem full_width {N j : ℕ} (w : ℕ) (size : N < 2^2048)
    (start : 2^206 ≤ j) (stop : j ≤ N.sqrt) :
    let a := N.sqrt+j
    let r := (a^2-N).sqrt
    let u := min w (residual N a / (2*r+1))
    u ≤ 2*r+1 ∧ u^3 < (2*r+1)*(2*r+u) := by
  have root : N.sqrt < 2^1024 := Nat.sqrt_lt'.mpr
    (size.trans_le (by decide +kernel : (2:ℕ)^2048 ≤ (2^1024)^2))
  apply threshold w ((by decide +kernel : 8 ≤ (2:ℕ)^206).trans start) stop
  have power : 64*2^1024 = ((2:ℕ)^206)^5 := by decide +kernel
  exact (Nat.mul_lt_mul_of_pos_left root (by decide : 0 < 64)).trans_le
    (power.le.trans (Nat.pow_le_pow_left start 5))

end PrimeFactors.FermatJumpThreshold
