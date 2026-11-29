import PrimeFactors.GroupedPrefixCertificate

/-! # Complete certificates for the grouped divisor prefix

Each record gives its start, its length, and either a direct sum or a checked
quadratic run. A caller-supplied cap bounds the number of row visits per direct
record. The checker verifies the claimed start against its cursor and reaches
the end of the folded divisor table before returning the exact ordinary prefix.
-/

namespace PrimeFactors.GroupedPrefixTrace

open Finset ReciprocalFloorMoments GroupedPrefixCertificate

inductive Method where
  | scalar
  | run (p q K : ℕ)

structure Segment where
  left : ℕ
  length : ℕ
  method : Method

def rowTerm (D x : ℕ) : ℤ := twiceRow x (D/x : ℕ)

/-- Sum exactly n direct rows, in decreasing order, with an integer accumulator. -/
def scalar (D left : ℕ) : (n : ℕ) → ℤ → ℤ
  | 0, acc => acc
  | n+1, acc => scalar D left n (acc+rowTerm D (left+n))

theorem scalar_correct (D left n : ℕ) (acc : ℤ) :
    scalar D left n acc = acc + ∑ j ∈ range n, rowTerm D (left+j) := by
  induction n generalizing acc with
  | zero => simp [scalar]
  | succ n ih => rw [scalar,ih,sum_range_succ]; abel

/-- Recompute a scalar subtotal within the cap, or evaluate all three moments
after verifying a constant level. Subtotals are doubled to keep each formula integral. -/
def subtotal (D cap : ℕ) (b : Segment) : Option ℤ :=
  match b.method with
  | .scalar => if b.length≤cap then some (scalar D b.left b.length 0) else none
  | .run p q K =>
      if 0<q ∧ checkRun D p q K b.left b.length=true then
        some (blockMass b.left b.length (evaluate b.length (-(p:ℤ)) ((K:ℤ)-p*b.left) q))
      else none

theorem subtotal_correct {D cap : ℕ} {b : Segment} {s : ℤ} (pass : subtotal D cap b=some s) :
    s = ∑ x ∈ Ico b.left (b.left+b.length), rowTerm D x := by
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  rcases b with ⟨left,n,method⟩
  cases method with
  | scalar =>
    simp only [subtotal] at pass
    split at pass <;> simp_all [scalar_correct]
  | run p q K =>
    simp only [subtotal] at pass
    split at pass
    · rename_i ok
      obtain rfl := Option.some.inj pass
      simpa only [rowTerm,Nat.cast_add] using certified_mass ok.1 ok.2
    · contradiction

/-- Verify consecutive records in a single pass, rejecting a gap, overlap,
empty record or overshoot before computing its subtotal. -/
def replay (D cap stop : ℕ) : (next : ℕ) → ℤ → List Segment → Option ℤ
  | next, acc, [] => if next=stop then some acc else none
  | next, acc, b::bs =>
      if b.left=next ∧ 0<b.length ∧ b.left+b.length≤stop then
        match subtotal D cap b with
        | none => none
        | some s => replay D cap stop (b.left+b.length) (acc+s) bs
      else none

/-- Each accepted suffix covers exactly the half-open interval from its cursor
through the final endpoint, independently of the initial accumulator. -/
theorem replay_correct {D cap stop next : ℕ} {acc out : ℤ} {bs : List Segment}
    (pass : replay D cap stop next acc bs=some out) :
    next≤stop ∧ out=acc+∑ x ∈ Ico next stop, rowTerm D x := by
  induction bs generalizing next acc with
  | nil =>
    rw [replay] at pass
    split at pass
    · rename_i eq
      subst next
      simp_all
    · contradiction
  | cons b bs ih =>
    rw [replay] at pass
    split at pass
    · rename_i bounds
      rcases bounds with ⟨rfl,_,endBound⟩
      cases val : subtotal D cap b with
      | none => simp [val] at pass
      | some s =>
        simp only [val] at pass
        have tail := (ih pass).2
        have splitSum := sum_Ico_consecutive (rowTerm D) (Nat.le_add_right b.left b.length) endBound
        exact ⟨(Nat.le_add_right ..).trans endBound, by rw [←splitSum,←subtotal_correct val,tail]; abel⟩
    · contradiction

/-- Return the undoubled prefix. For D below four the folded table is empty. -/
def verify (D cap : ℕ) (bs : List Segment) : Option ℕ :=
  (replay D cap (max 2 (D.sqrt+1)) 2 0 bs).map (fun s => (s/2).toNat)

theorem verify_correct {D cap v : ℕ} {bs : List Segment} (pass : verify D cap bs=some v) :
    v=ModularDivisorPrefix.prefixValue D := by
  unfold verify at pass
  cases h : replay D cap (max 2 (D.sqrt+1)) 2 0 bs with
  | none => simp [h] at pass
  | some s =>
    rw [h] at pass
    replace pass : (s/2).toNat=v := Option.some.inj pass
    have mass := (replay_correct h).2
    have iv : Ico 2 (max 2 (D.sqrt+1)) = Icc 2 D.sqrt := by
      ext x
      simp only [mem_Ico,mem_Icc]
      omega
    simp only [zero_add,iv,rowTerm,←GroupedDivisorPrefix.prefix_rows D] at mass
    rw [mass,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_ofNat] at pass
    exact pass.symm

/-- A full prefix control with 61 direct rows and two checked runs of 8 and
7 rows. The first run has a nontrivial rational slope and a one-unit lower
discriminant whose strict band contains no integer. -/
def control : List Segment :=
  [⟨2,61,.scalar⟩, ⟨63,8,.run 4 3 535⟩, ⟨71,7,.run 1 1 154⟩]

private theorem control_direct : subtotal 5963 64 ⟨2,61,.scalar⟩ = some 22842616 := by
  decide +kernel

private theorem control_first : subtotal 5963 64 ⟨63,8,.run 4 3 535⟩ = some 53948 := by
  have root : (1071:ℤ).toNat.sqrt=32 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have pass : checkRun 5963 4 3 535 63 8 = true := by norm_num [checkRun,band,root]
  simp only [subtotal, pass, show 0<3 by decide, and_self, if_true, Option.some.injEq]
  iterate 3
    rw [evaluate_step _ _ _ (by decide)]
    norm_num [height,intercept,Int.toNat]
  decide +kernel

private theorem control_last : subtotal 5963 64 ⟨71,7,.run 1 1 154⟩ = some 13650 := by
  have root : (172:ℤ).toNat.sqrt=13 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have pass : checkRun 5963 1 1 154 71 7 = true := by norm_num [checkRun,band,root]
  simp only [subtotal, pass, show 0<1 by decide, and_self, if_true, Option.some.injEq]
  rw [evaluate_step _ _ _ (by decide)]
  norm_num [height,intercept,Int.toNat]
  decide +kernel

theorem control_verified : verify 5963 64 control = some 11455107 := by
  have root : (5963:ℕ).sqrt=77 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  norm_num [verify,control,replay,root,control_direct,control_first,control_last,Int.toNat]

theorem control_prefix : ModularDivisorPrefix.prefixValue 5963 = 11455107 :=
  (verify_correct control_verified).symm

/-- The same row data cannot be used past a smaller direct work cap.
Small controls also test a gap, an overlap and an incomplete trace. -/
theorem rejected :
    verify 5963 60 control=none ∧
    verify 100 16 [⟨2,4,.scalar⟩, ⟨7,4,.scalar⟩]=none ∧
    verify 100 16 [⟨2,4,.scalar⟩, ⟨5,6,.scalar⟩]=none ∧
    verify 100 16 [⟨2,8,.scalar⟩]=none := by
  have r₁ : (5963:ℕ).sqrt=77 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have r₂ : (100:ℕ).sqrt=10 := by decide +kernel
  norm_num [verify,control,replay,subtotal,r₁,r₂]

end PrimeFactors.GroupedPrefixTrace
