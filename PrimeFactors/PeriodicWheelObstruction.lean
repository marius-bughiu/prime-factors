import PrimeFactors.WheelCoreCollision
import PrimeFactors.DivisorPrimeGridLimit
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.Ring.Periodic

/-!
# A nonzero sum of periodic wheel columns cannot vanish on a long block

Applying the difference of step m removes an m-periodic summand and shortens
a known zero block by m. Induction in the remaining periods gives a test
depending on their sum. The argument allows arbitrary signed bin weights.
-/

namespace PrimeFactors.PeriodicWheelObstruction
open Finset WheelCoreCollision
open ArithmeticFunction (sigma)
set_option exponentiation.threshold 8192

private theorem periodic_zero {G : Type*} [Zero G] {F : ℕ → G} {a : ℕ} (pos : 0 < a)
    (per : Function.Periodic F a) (t : ℕ) (block : ∀ k < a, F (t+k) = 0) :
    ∀ n, F n = 0 := by
  have fwd (k : ℕ) : F (t+k) = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k < a
      · exact block _ small
      · have step := per (t+(k-a))
        rw [show t+(k-a)+a = t+k by omega] at step
        exact step.trans (ih _ (by omega))
  intro n
  have size : t ≤ t*a := by simpa using Nat.mul_le_mul_left t (show 1 ≤ a from pos)
  have e := fwd (n+t*a-t)
  rw [show t+(n+t*a-t) = n+t*a by omega] at e
  exact (show F (n+t*a) = F n from per.nat_mul t n).symm.trans e

/-- A zero block of length equal to the sum of the distinct periods forces
the sum to vanish at every index, including those before the block. -/
theorem zero_block {G : Type*} [AddCommGroup G] (periods : Finset ℕ)
    (F : ℕ → ℕ → G) (pos : ∀ m ∈ periods, 0 < m)
    (per : ∀ m ∈ periods, Function.Periodic (F m) m) (t : ℕ)
    (block : ∀ k < ∑ m ∈ periods, m, (∑ m ∈ periods, F m (t+k)) = 0) :
    ∀ n, (∑ m ∈ periods, F m n) = 0 := by
  induction periods using Finset.induction_on generalizing F with
  | empty => simp
  | @insert a s fresh ih =>
    let total (n : ℕ) := ∑ m ∈ insert a s, F m n
    let D (m n : ℕ) := F m (n+a) - F m n
    have atA := per a (mem_insert_self ..)
    have delta (n : ℕ) : (∑ m ∈ s, D m n) = total (n+a) - total n := by
      simp only [D, total, sum_sub_distrib, sum_insert fresh, atA n]
      abel
    have dp (m : ℕ) (hm : m ∈ s) : Function.Periodic (D m) m := by
      intro n
      have p := per m (mem_insert_of_mem hm)
      simp only [D, show n+m+a = n+a+m by omega, p (n+a), p n]
    rw [sum_insert fresh] at block
    have db (k : ℕ) (hk : k < ∑ m ∈ s, m) : (∑ m ∈ s, D m (t+k)) = 0 := by
      rw [delta, show t+k+a = t+(k+a) by omega]
      change (∑ m ∈ insert a s, F m (t+(k+a))) - (∑ m ∈ insert a s, F m (t+k)) = 0
      rw [block _ (by omega), block _ (by omega), sub_self]
    have differences := ih D (fun m hm => pos m (mem_insert_of_mem hm)) dp db
    have tp : Function.Periodic total a := fun n => sub_eq_zero.mp ((delta n).symm.trans (differences n))
    exact periodic_zero (pos a (mem_insert_self ..)) tp t (fun k hk => block k (by omega))


/-- Upper bound on the length of a zero block to test, independent of the
least common multiple and the number of times each period was used. -/
theorem span_bound (periods : Finset ℕ) {B : ℕ} (cap : ∀ m ∈ periods, m ≤ B) :
    (∑ m ∈ periods, m) ≤ (B+1)*B/2 := by
  have sub : periods ⊆ range (B+1) := fun m hm => mem_range.mpr (Nat.lt_succ_of_le (cap m hm))
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans_eq
    (by simp [sum_range_id])

/-- Four-multiplier column, extended periodically to indices outside the actual cutoff. -/
private noncomputable def four {R : Type*} [Ring R] (m x : ℕ) (w : ℕ → R) : R :=
  ∑ h ∈ Icc 1 4, w ((h*x)%m) * (sigma 1 h : ℕ)

private theorem actual {R : Type*} [Ring R] {N x m : ℕ} (lo : 4*N < 5*x) (hi : x ≤ N)
    (w : ℕ → R) : four m x w = column N m x w := by
  simp only [four, column, four_multipliers lo hi]

private theorem same_four {R : Type*} [Ring R] {m x y : ℕ} (same : Nat.ModEq m x y)
    (w : ℕ → R) : four m x w = four m y w := by
  apply Finset.sum_congr rfl
  intro h _
  rw [show (h*x)%m = (h*y)%m from same.mul_left h]

/-- Aggregate score for the unknown divisor sum of x in all selected periods. -/
noncomputable def score {R : Type*} [Ring R] (N x : ℕ) (periods : Finset ℕ)
    (weights : ℕ → ℕ → R) : R := ∑ m ∈ periods, column N m x (weights m)

/-- Cofactors in a single class modulo six, scaled by the prime a. -/
def point (a r k : ℕ) := a*(r+6*k)

/-- Each grid contributes a periodic sequence along the progression. A public
CRT anchor reproduces the target's aggregate; the anchor may be outside the
cutoff, where only the periodic extension is used. -/
theorem periodic_presentation {R : Type*} [Ring R] {N a r : ℕ} (periods : Finset ℕ)
    (weights : ℕ → ℕ → R) (np : 0 < N) (prime : a.Prime) (six : 6 < a)
    (small : ∀ m ∈ periods, 0 < m ∧ m < a) (res : Nat.ModEq 6 (a*r) N) (rcap : r < 6) :
    ∃ (F : ℕ → ℕ → R) (ref : ℕ),
      (∀ m ∈ periods, Function.Periodic (F m) m) ∧
      (∑ m ∈ periods, F m ref) = score N N periods weights ∧
      ∀ k, 4*N < 5*point a r k → point a r k ≤ N →
        (∑ m ∈ periods, F m k) = score N (point a r k) periods weights := by
  let F (m k : ℕ) := four m (point a r k) (weights m)
  have cyc (m : ℕ) (hm : m ∈ periods) : Function.Periodic (F m) m := by
    intro k
    apply same_four
    change point a r (k+m)%m = point a r k%m
    rw [show point a r (k+m) = point a r k + a*6*m by unfold point; ring]
    simp
  have bridge {x : ℕ} (lo : 4*N < 5*x) (hi : x ≤ N) :
      (∑ m ∈ periods, four m x (weights m)) = score N x periods weights :=
    sum_congr rfl (fun _ _ => actual lo hi _)
  let P := periods.prod id
  have pp : 0 < P := prod_pos (fun m hm => (small m hm).1)
  have sc : Nat.Coprime 6 a := (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) six)).symm
  have pc : P.Coprime a := Nat.coprime_prod_left_iff.mpr (fun m hm =>
    (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (small m hm).1 (small m hm).2)).symm)
  obtain ⟨v, _, _, same, dv⟩ := DivisorPrimeGridLimit.in_block (show 0 < 6*P by positivity)
    (show 0 < N from np) prime (Nat.coprime_mul_iff_left.mpr ⟨sc, pc⟩)
  obtain ⟨b, rfl⟩ := dv
  have sixD : 6 ∣ 6*P := dvd_mul_right _ _
  have brMod : b%6 = r%6 := Nat.ModEq.cancel_left_of_coprime sc ((same.of_dvd sixD).trans res.symm)
  have br : b%6 = r := brMod.trans (Nat.mod_eq_of_lt rcap)
  have point_anchor : point a r (b/6) = a*b := by rw [point, ←br, Nat.mod_add_div]
  have truth : (∑ m ∈ periods, F m (b/6)) = score N N periods weights := by
    rw [←bridge (by omega : 4*N < 5*N) le_rfl]
    apply sum_congr rfl
    intro m hm
    dsimp only [F]
    rw [point_anchor]
    exact same_four (same.of_dvd (dvd_mul_of_dvd_right (dvd_prod_of_mem id hm) 6)) _
  exact ⟨F, b/6, cyc, truth, fun _ lo hi => bridge lo hi⟩

/-- In the top fifth the progression consists of composites coprime to six. -/
theorem unresolved {N a r k : ℕ} (prime : a.Prime) (wheel : N.Coprime 6)
    (res : Nat.ModEq 6 (a*r) N) (large : 5*a ≤ 4*N) (lo : 4*N < 5*point a r k) :
    1 < point a r k ∧ ¬(point a r k).Prime ∧ (point a r k).Coprime 6 := by
  let x := point a r k
  have proper : a < x := by change a < point a r k; omega
  have dvx : a ∣ x := dvd_mul_right _ _
  have w : Nat.ModEq 6 x (a*r) := by
    change a*(r+6*k)%6 = (a*r)%6
    rw [show a*(r+6*k) = a*r + (a*k)*6 by ring]
    simp
  exact ⟨prime.one_lt.trans proper, fun xp => proper.ne' ((xp.dvd_iff_eq prime.ne_one).mp dvx),
    (w.trans res).gcd_eq.trans wheel⟩

/-- Every block of the stated length lying in the top fifth contains an
unresolved composite with nonzero aggregate score whenever the target score is
nonzero. Individual period columns at this composite can differ from the target. -/
theorem surviving_block {R : Type*} [Ring R] {N a r : ℕ} (periods : Finset ℕ)
    (weights : ℕ → ℕ → R) (target : score N N periods weights ≠ 0)
    (prime : a.Prime) (six : 6 < a) (small : ∀ m ∈ periods, 0 < m ∧ m < a)
    (wheel : N.Coprime 6) (res : Nat.ModEq 6 (a*r) N) (rcap : r < 6)
    (large : 5*a ≤ 4*N) (t : ℕ)
    (window : ∀ k < ∑ m ∈ periods, m, 4*N < 5*point a r (t+k) ∧ point a r (t+k) < N) :
    ∃ k < ∑ m ∈ periods, m, let x := point a r (t+k)
      4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧ score N x periods weights ≠ 0 := by
  obtain ⟨F, ref, cyc, truth, bridge⟩ := periodic_presentation periods weights (by omega)
    prime six small res rcap
  have hit : ∃ k < ∑ m ∈ periods, m, (∑ m ∈ periods, F m (t+k)) ≠ 0 := by
    by_contra noHit
    have zeros (k : ℕ) (hk : k < ∑ m ∈ periods, m) : (∑ m ∈ periods, F m (t+k)) = 0 :=
      by_contradiction (fun h => noHit ⟨k, hk, h⟩)
    exact target (truth.symm.trans (zero_block periods F (fun m hm => (small m hm).1) cyc t zeros _))
  obtain ⟨k, hk, yes⟩ := hit
  obtain ⟨lo, hi⟩ := window k hk
  obtain ⟨proper, composite, cop⟩ := unresolved prime wheel res large lo
  exact ⟨k, hk, lo, hi, proper, composite, cop, fun zero => yes ((bridge _ lo hi.le).trans zero)⟩

private theorem fits {N a r D : ℕ} (ap : 0 < a) (rcap : r < 6)
    (room : 5*((6*a)*(D+2)) < N) :
    ∃ t, ∀ k < D, 4*N < 5*point a r (t+k) ∧ point a r (t+k) < N := by
  let Q := 4*N/5
  let step := 6*a
  let t := Q/step+1
  have sp : 0 < step := by dsimp [step]; omega
  have start : Q < step*t := Nat.lt_mul_div_succ _ sp
  have endStart : step*t ≤ Q+step := by
    dsimp only [t]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le Q step) _
  have offset : a*r < step := by
    dsimp [step]
    simpa only [Nat.mul_comm a r] using Nat.mul_lt_mul_of_pos_right rcap ap
  refine ⟨t, fun k hk => ?_⟩
  have point_eq : point a r (t+k) = a*r+step*t+step*k := by unfold point step; ring
  have slice := Nat.mul_le_mul_left step hk.le
  change 5*(step*(D+2)) < N at room
  rw [Nat.mul_add] at room
  dsimp only [Q] at start endStart
  rw [point_eq]
  omega

/-- Pack disjoint windows of D progression entries in the top fifth.
Any property selected at least once per window has K distinct witnesses. -/
theorem disjoint_blocks {N B D K : ℕ} (base : 6 ≤ B)
    (room : 5*((6*(2*B))*(K*D+2)) < N) (W : ℕ → Prop)
    (pick : ∀ a r, a.Prime → B < a → a ≤ 2*B → Nat.ModEq 6 (a*r) N → r < 6 →
      5*a ≤ 4*N → ∀ t, (∀ k < D, 4*N < 5*point a r (t+k) ∧ point a r (t+k) < N) →
        ∃ k < D, W (point a r (t+k))) :
    ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ i, W (f i) := by
  obtain ⟨a, prime, bigger, upper⟩ := Nat.exists_prime_lt_and_le_two_mul B (by omega)
  have six : 6 < a := base.trans_lt bigger
  have np : 0 < N := by omega
  have sc : Nat.Coprime 6 a := (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) six)).symm
  obtain ⟨v, _, _, same, dv⟩ := DivisorPrimeGridLimit.in_block (by decide : 0 < 6) np prime sc
  obtain ⟨b, rfl⟩ := dv
  let r := b%6
  have res : Nat.ModEq 6 (a*r) N := ((Nat.mod_modEq b 6).mul_left a).trans same
  have rcap : r < 6 := Nat.mod_lt _ (by decide)
  have room' : 5*((6*a)*(K*D+2)) < N := lt_of_le_of_lt (by gcongr) room
  have large : 5*a ≤ 4*N := by
    have lower : 6*a ≤ (6*a)*(K*D+2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨t, window⟩ := fits prime.pos rcap room'
  have block (i : Fin K) (k : ℕ) (hk : k < D) :
      4*N < 5*point a r (t+i.val*D+k) ∧ point a r (t+i.val*D+k) < N := by
    have next := Nat.mul_le_mul_right D (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at next
    simpa only [Nat.add_assoc] using window (i.val*D+k) (by omega)
  have each (i : Fin K) := pick a r prime bigger upper res rcap large (t+i.val*D) (block i)
  choose k selected facts using each
  let f (i : Fin K) := point a r (t+i.val*D+k i)
  have strict : StrictMono f := by
    intro i j hij
    have gap := Nat.mul_le_mul_right D (Nat.succ_le_of_lt (show i.val < j.val from hij))
    rw [Nat.succ_mul] at gap
    have small : k i < D := selected i
    have before : t+i.val*D+k i < t+j.val*D+k j := by omega
    exact Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left before (by decide : 0 < 6)) r) prime.pos
  exact ⟨f, strict.injective, facts⟩

/-- Each disjoint block supplies a different surviving composite. A 2,048-bit
input has room for at least 2^1922 such blocks for all periods up to 2^40.
The surviving composites can depend on the chosen weights. -/
theorem full_size_population {R : Type*} [Ring R] {N : ℕ} (periods : Finset ℕ) (weights : ℕ → ℕ → R)
    (bits : 2^2047 ≤ N) (wheel : N.Coprime 6)
    (cap : ∀ m ∈ periods, 0 < m ∧ m ≤ 2^40) (target : score N N periods weights ≠ 0) :
    ∃ f : Fin (2^1922) → ℕ, Function.Injective f ∧ ∀ i,
      4*N < 5*f i ∧ f i < N ∧ 1 < f i ∧ ¬(f i).Prime ∧ (f i).Coprime 6 ∧
      score N (f i) periods weights ≠ 0 := by
  let D := ∑ m ∈ periods, m
  have size : D ≤ (2^40+1)*2^40/2 := span_bound periods (fun m hm => (cap m hm).2)
  have room : 5*((6*(2*2^40))*(2^1922*D+2)) < N := calc
    5*((6*(2*2^40))*(2^1922*D+2)) ≤ 5*((6*(2*2^40))*(2^1922*((2^40+1)*2^40/2)+2)) := by gcongr
    _ < 2^2047 := by decide +kernel
    _ ≤ N := bits
  apply disjoint_blocks (by decide : 6 ≤ 2^40) room (fun x =>
    4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧ score N x periods weights ≠ 0)
  intro a r prime bigger _ res rcap large t window
  exact surviving_block periods weights target prime ((by decide : 6 < 2^40).trans bigger)
    (fun m hm => ⟨(cap m hm).1, (cap m hm).2.trans_lt bigger⟩) wheel res rcap large t window

/-- Consequently no signed linear mixture can cancel every unresolved
composite while keeping the target under the stated period and wheel bounds. -/
theorem full_size {R : Type*} [Ring R] {N : ℕ} (periods : Finset ℕ) (weights : ℕ → ℕ → R)
    (bits : 2^2047 ≤ N) (wheel : N.Coprime 6)
    (cap : ∀ m ∈ periods, 0 < m ∧ m ≤ 2^40) (target : score N N periods weights ≠ 0) :
    ∃ x, 4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧ score N x periods weights ≠ 0 := by
  obtain ⟨f, _, facts⟩ := full_size_population periods weights bits wheel cap target
  let i : Fin (2^1922) := ⟨0, by positivity⟩
  exact ⟨f i, facts i⟩

end PrimeFactors.PeriodicWheelObstruction
