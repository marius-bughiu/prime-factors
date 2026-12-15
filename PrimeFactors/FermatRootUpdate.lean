import PrimeFactors.FermatJumpThreshold

/-! Recycle a Fermat discriminant root. The same trial square both detects hits
and chooses the next root. A second comparison certifies the unrestricted step. -/
namespace PrimeFactors.FermatRootUpdate
open FermatFrontier FermatJumpError

/-- A root and the result of testing for an exact square. -/
def answer (t : ℕ) := (t.sqrt, decide (t.sqrt^2 = t))

/-- Test x² once, using addition to bound the next square if x is low.
The fallback is needed only if the answer could be larger than x. -/
def step (t x : ℕ) : ℕ × Bool :=
  let sq := x^2
  if t < sq then (x-1, false)
  else if t < sq+2*x+1 then (x, decide (sq = t))
  else answer t

theorem step_exact {t b : ℕ} (low : b^2 < t) :
    step t (b+1) = answer t := by
  let x := b+1
  change step t x = _
  unfold step answer
  dsimp only
  split
  · rename_i high
    have root : b=t.sqrt := Nat.eq_sqrt'.mpr ⟨low.le,high⟩
    rw [←root, show x-1=b by omega]
    simp [low.ne]
  · rename_i high
    split
    · rename_i next
      have root : x=t.sqrt := Nat.eq_sqrt'.mpr
        ⟨le_of_not_gt high,by nlinarith only [next]⟩
      rw [←root]
    · rfl

/-- With the public upper bound, x is already an upper bound on the new
root. One comparison then decides the square and carries the correct root. -/
theorem one_square {t b : ℕ} (low : b^2 < t) (high : t.sqrt ≤ b+1) :
    (if t < (b+1)^2 then b else b+1) = t.sqrt ∧
    ((b+1)^2 = t ↔ ∃ z : ℕ, z^2 = t) := by
  have lower := Nat.le_sqrt'.mpr low.le
  constructor
  · split
    · rename_i h
      have := Nat.sqrt_lt'.mpr h
      omega
    · rename_i h
      exact (Nat.le_sqrt'.mpr (le_of_not_gt h)).antisymm high
  · rw [Nat.exists_mul_self']
    by_cases h : t.sqrt = b+1
    · rw [h]
    · rw [show t.sqrt=b by omega]
      have x := Nat.sqrt_lt'.mp (show t.sqrt < b+1 by omega)
      exact iff_of_false (ne_of_gt x) low.ne

/-- The state consists of the previous midpoint a, its discriminant D and
its integer root r. A transition uses additions, a bit bound and two divisions. -/
def base (a D r : ℕ) :=
  let R := D-r^2+2*a
  r+jump r R (powerBound R)

private theorem data {N a : ℕ} (positive : 0 < N) (above : N ≤ a^2) :
    let r := (a^2-N).sqrt
    let R := residual N a
    2*r+1 ≤ R ∧ (a+1)^2-N = r^2+R+1 := by
  let r := (a^2-N).sqrt
  have lt : r < a := Nat.sqrt_lt'.mpr (by omega)
  have sq : r^2 ≤ a^2-N := Nat.sqrt_le' _
  change 2*r+1 ≤ a^2-N-r^2+2*a ∧ (a+1)^2-N=r^2+(a^2-N-r^2+2*a)+1
  have inc : (a+1)^2=a^2+2*a+1 := by ring
  omega

/-- Valid at every positive midpoint above the square root, including
the early part of the scan where a two-division forecast may be too low. -/
theorem advance {N a : ℕ} (positive : 0 < N) (above : N ≤ a^2) :
    let D := a^2-N
    let b := base a D D.sqrt
    step (D+2*a+1) (b+1) = answer ((a+1)^2-N) := by
  obtain ⟨big,eq⟩ := data positive above
  have lower := jump_le big (powerBound_sq _)
  have inc : (a+1)^2-N = a^2-N+2*a+1 := by
    rw [show (a+1)^2=a^2+2*a+1 by ring]
    omega
  dsimp only
  rw [←inc]
  apply step_exact
  rw [eq]
  exact Nat.lt_succ_of_le lower

/-- A local certificate guarantees one trial square, with no fallback. -/
theorem certified {N a : ℕ} (positive : 0 < N) (above : N ≤ a^2)
    (proof : let r := (a^2-N).sqrt
             let R := residual N a
             let u := upper r R (powerBound R)
             u ≤ 2*r+1 ∧ u^3 ≤ (2*r+1)*(2*r+u)) :
    let D := a^2-N
    let b := base a D D.sqrt
    let t := (a+1)^2-N
    (if t < (b+1)^2 then b else b+1) = t.sqrt ∧
    ((b+1)^2 = t ↔ ∃ z : ℕ, z^2 = t) := by
  obtain ⟨big,eq⟩ := data positive above
  obtain ⟨low,high⟩ := jump_error (B:=1) big (powerBound_sq _) proof.1
    (by simpa only [one_mul] using proof.2)
  apply one_square
  · rw [eq]
    exact Nat.lt_succ_of_le (Nat.le_sqrt'.mp low)
  · rw [eq]
    exact high

/-- For inputs below 2^2048, the one-square transition is guaranteed
throughout this part of the search, independently of preceding hits. -/
theorem full_width {N j : ℕ} (size : N < 2^2048)
    (start : 2^206 ≤ j) (stop : j ≤ N.sqrt) :
    let a := N.sqrt+j
    let D := a^2-N
    let b := base a D D.sqrt
    let t := (a+1)^2-N
    (if t < (b+1)^2 then b else b+1) = t.sqrt ∧
    ((b+1)^2 = t ↔ ∃ z : ℕ, z^2 = t) := by
  have jp : 0<j := (by decide +kernel : 0<(2:ℕ)^206).trans_le start
  have pos := Nat.sqrt_pos.mp (jp.trans_le stop)
  have above := (Nat.lt_succ_sqrt' N).le.trans
    (Nat.pow_le_pow_left (by omega : N.sqrt+1 ≤ N.sqrt+j) 2)
  have h := FermatJumpThreshold.full_width
    (powerBound (residual N (N.sqrt+j))) size start stop
  exact certified pos above ⟨h.1,h.2.le⟩

end PrimeFactors.FermatRootUpdate
