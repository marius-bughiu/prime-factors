import PrimeFactors.PascalWidthFermatFloor

/-! Translate a missed prefix of the Fermat search into an integer cutoff
for the larger factor. Reuse the remainder from the last square test. -/
namespace PrimeFactors.FermatFrontier

/-- The upper root of z² − 2az + N, rounded down. -/
def cut (N a : ℕ) := a + (a^2-N).sqrt

/-- On the larger-factor side of the square root, this cutoff expresses
exactly the strict midpoint inequality, even for trial values not dividing N. -/
theorem cut_iff {N a z : ℕ} (above : N ≤ a^2) (side : N ≤ z^2) :
    cut N a < z ↔ 2*a*z < z^2+N := by
  have diff := Nat.sub_add_cancel above
  by_cases order : a ≤ z
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le order
    rw [cut,Nat.add_lt_add_iff_left,Nat.sqrt_lt']
    constructor <;> intro h <;> nlinarith only [diff,h]
  · have mul := Nat.mul_le_mul_right z (le_of_not_ge order)
    have high : z^2+N ≤ 2*a*z := by nlinarith only [mul,side]
    unfold cut
    omega

/-- The last rejected midpoint and the first untested midpoint delimit
two useful thresholds. The second uses the strict integer predecessor of
the new discriminant, so a square at the next midpoint stays eligible. -/
def nextCut (N a : ℕ) := a + 1 + (a^2-N+2*a).sqrt

theorem nextCut_iff {N a z : ℕ} (above : N ≤ a^2) (side : N < z^2) :
    nextCut N a < z ↔ 2*(a+1)*z ≤ z^2+N := by
  have diff := Nat.sub_add_cancel above
  have next : N+1 ≤ (a+1)^2 := by nlinarith only [above,Nat.zero_le a]
  have eq : (a+1)^2-(N+1) = a^2-N+2*a := by
    apply Nat.sub_eq_of_eq_add
    nlinarith only [diff]
  have bound := cut_iff (z:=z) next side
  rw [cut,eq] at bound
  unfold nextCut
  omega

/-- If the last tested midpoint is s+j, every feasible larger factor
lies strictly above the second cutoff. No primality assumption is needed. -/
theorem after_misses {p q j : ℕ} (op : Odd p) (oq : Odd q) (less : p < q)
    (pos : 0 < j) (miss : fermatWindowMiss (p*q) j = true) :
    nextCut (p*q) ((p*q).sqrt+j) < q := by
  let a := (p*q).sqrt+j
  have above : p*q ≤ a^2 :=
    (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left (by dsimp [a]; omega) _)
  have side : p*q < q^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right less (by omega)
  have identity : ((p+q)/2)^2=p*q+((q-p)/2)^2 := by
    have h : (p+q)/2=p+(q-p)/2 ∧ q=p+2*((q-p)/2) := by
      obtain ⟨x,hx⟩ := op
      obtain ⟨y,hy⟩ := oq
      omega
    rw [h.1]
    nlinarith only [congrArg (p*·) h.2]
  have bp : 0 < (q-p)/2 := by
    obtain ⟨x,hx⟩ := op
    obtain ⟨y,hy⟩ := oq
    omega
  have start := (PascalWidthFermatFloor.midpoint_gap bp identity miss).1
  apply (nextCut_iff above side).mpr
  have order : 2*(a+1) ≤ p+q := by dsimp [a]; omega
  simpa only [add_mul,pow_two,add_comm] using Nat.mul_le_mul_right q order

/-- The unused part of the last discriminant, plus the step to one
below the next discriminant. -/
def residual (N a : ℕ) := a^2-N-((a^2-N).sqrt)^2+2*a

/-- The bit-length bound w is an upper bound on the square root of R.
The first division also bounds the increment, the second rounds it down. -/
def jump (r R w : ℕ) := R / (2*r + min w (R/(2*r+1)))

theorem jump_le {r R w : ℕ} (big : 2*r+1 ≤ R) (cap : R ≤ w^2) :
    (r + jump r R w)^2 ≤ r^2+R := by
  let u := min w (R/(2*r+1))
  have one : 1 ≤ R/(2*r+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa)
  have wp : 0<w := by
    by_contra! h
    have : w=0 := by omega
    simp [this] at cap
    omega
  have up : 1 ≤ u := le_min wp one
  let k := jump r R w
  have prod : k*(2*r+u) ≤ R := Nat.div_mul_le_self _ _
  have ku : k ≤ u := by
    by_cases small : w ≤ R/(2*r+1)
    · have eq : u=w := min_eq_left small
      rw [eq] at prod ⊢
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left k (by omega : w≤2*r+w)).trans (prod.trans (by simpa [pow_two] using cap))) wp
    · have eq : u=R/(2*r+1) := min_eq_right (le_of_not_ge small)
      rw [eq]
      exact (Nat.le_div_iff_mul_le (by omega)).mpr
        ((Nat.mul_le_mul_left _ (by omega : 2*r+1 ≤ 2*r+u)).trans prod)
  change (r+k)^2 ≤ r^2+R
  nlinarith only [prod,Nat.mul_le_mul_left k ku]

theorem jump_cut {N a w : ℕ} (positive : 0 < N) (above : N ≤ a^2)
    (cap : residual N a ≤ w^2) :
    cut N a + 1 + jump (a^2-N).sqrt (residual N a) w ≤ nextCut N a := by
  let r := (a^2-N).sqrt
  have small : r < a := Nat.sqrt_lt'.mpr (by omega)
  have sq : r^2 ≤ a^2-N := Nat.sqrt_le' _
  have big : 2*r+1 ≤ residual N a := by unfold residual; omega
  have step := jump_le big cap
  have eq : r^2+residual N a = a^2-N+2*a := by
    unfold residual
    change r^2+(a^2-N-r^2+2*a) = _
    omega
  rw [eq] at step
  have fit := Nat.le_sqrt'.mpr step
  change a+r+1+jump r (residual N a) w ≤ a+1+_
  omega

/-- A power of two obtained from the bit length, with no further root. -/
def powerBound (R : ℕ) := 2^((R.log2+2)/2)

theorem powerBound_sq (R : ℕ) : R ≤ (powerBound R)^2 := by
  rcases Nat.eq_zero_or_pos R with rfl | pos
  · exact Nat.zero_le _
  rw [powerBound,←pow_mul]
  exact ((Nat.log2_lt pos.ne').mp (by omega)).le

/-- The two divisions use the last test's root and squared remainder. -/
def endpoint (N a : ℕ) :=
  let R := residual N a
  cut N a + 1 + jump (a^2-N).sqrt R (powerBound R)

theorem keeps_factor {p q j : ℕ} (op : Odd p) (oq : Odd q) (less : p < q)
    (pos : 0 < j) (miss : fermatWindowMiss (p*q) j = true) :
    endpoint (p*q) ((p*q).sqrt+j) < q := by
  have pp : 0<p := by obtain ⟨x,hx⟩ := op; omega
  have above : p*q ≤ ((p*q).sqrt+j)^2 :=
    (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left (by omega) _)
  exact (jump_cut (Nat.mul_pos pp (pp.trans less)) above (powerBound_sq _)).trans_lt
    (after_misses op oq less pos miss)

theorem sample :
    fermatWindowMiss 48443 1 = true ∧ endpoint 48443 221 = 250 ∧
    nextCut 48443 221 = 250 ∧ 48443 = 193*251 := by
  have root : ceilSqrt 48443=221 := by
    have high : ceilSqrt 48443 ≤ 221 := ceilSqrt_le_iff.mpr (by decide)
    have low : ¬ ceilSqrt 48443 ≤ 220 := fun h =>
      (by decide : ¬ (48443:ℕ) ≤ 220^2) (ceilSqrt_le_iff.mp h)
    omega
  rw [fermatWindowMiss,root,show List.range 1=[0] from rfl]
  norm_num [endpoint,cut,nextCut,residual,jump,powerBound]
  have lg : Nat.log2 479 = 8 := by
    have lo : 8 ≤ Nat.log2 479 := (Nat.le_log2 (by decide : 479 ≠ 0)).mpr (by decide)
    have hi : Nat.log2 479 < 9 := (Nat.log2_lt (by decide : 479 ≠ 0)).mpr (by decide)
    omega
  rw [lg]
  decide

end PrimeFactors.FermatFrontier
