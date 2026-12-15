import PrimeFactors.TiltedPrimitive
import PrimeFactors.TiltedPivot
import PrimeFactors.TiltedPivotScores
import PrimeFactors.TiltedPivotExchange

/-! Evaluate the two suffix recurrences on the selected primes. -/
namespace PrimeFactors.TiltedPivotBudget
open TiltedPrefix
open TiltedSliceMass (duration)
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Descending priority among the eligible primes. -/
noncomputable def selected : List ℕ := [
  307,293,283,281,277,271,269,263,257,251,241,239,233,229,
  227,223,211,199,197,193,191,181,179,173,167,163,157,151,
  149,139,137,131,127,113,109,107,103,101,97,89,83,79,
  73,71,67,61,59,53,47,43,41,37,31,29,23,19]

/-- At a 3 mod 4 prime, a square ends the search for a pivot. -/
noncomputable def profiles (X : ℕ) : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | p::ps =>
    let (o,a) := profiles X ps
    let misses := (p+1)/4
    let u := p-misses+misses*X
    (u*o, if p%4 = 3 then (p+1)/2*o + (p-1)/2*X*a else u*a)

/-- The total number of residues is below the radix, so there is no
carry between the coefficients of the polynomial evaluated here. -/
abbrev base : ℕ := 2^390

noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(4, 212818, 6488092489237, 1),
   (5, 599179, 152579056082, 5),
   (6, 1741441, 12565372152, 28),
   (7, 4259194, 864633233, 163),
   (8, 8946504, 53534950, 943),
   (9, 16391253, 2811781, 5562),
   (10, 26514705, 142717, 31973),
   (11, 38241300, 10802, 154049),
   (12, 49573377, 2822, 508361),
   (14, 120232290, 1777, 847269),
   (16, 114975378, 968, 1016722),
   (19, 103756643, 412, 1270903),
   (23, 34938148, 69, 1694537),
   (27, 2840725, 3, 2541805),
   (56, 99998, 1, 5083610)]
  -- END GROUPS

open Finset

/-- One high-precision integer suffices to read every cumulative count.
There are fewer than B-1 words, so the low terms cannot carry into B^k. -/
theorem readPrefix {α : Type*} (S : Finset α) (f : α → ℕ) {B k : ℕ}
    (size : S.card < B-1) (kp : 0 < k) :
    (∑ i ∈ S, B^(f i)) % (B^k) % (B-1) = (S.filter fun i => f i < k).card := by
  let L := S.filter fun i => f i < k
  have sz : L.card < B-1 := lt_of_le_of_lt (card_filter_le _ _) size
  have bp : 0 < B := by omega
  have small : ∑ i ∈ L, B^(f i) < B^k := by
    calc
      _ ≤ ∑ _i ∈ L, B^(k-1) := by
        apply sum_le_sum
        intro i hi
        have h := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right bp (by omega)
      _ = L.card * B^(k-1) := by simp
      _ < B * B^(k-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = B^k := by rw [←pow_succ',Nat.sub_add_cancel kp]
  have high : B^k ∣ ∑ i ∈ S.filter (fun i => ¬f i < k), B^(f i) := by
    apply dvd_sum
    intro i hi
    exact pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hi).2)
  have unit : B ≡ 1 [MOD B-1] := by
    change B % (B-1) = 1 % (B-1)
    exact (congrArg (fun x => x%(B-1)) (show B = 1+(B-1) by omega)).trans
      (Nat.add_mod_right 1 (B-1))
  have total (T : Finset α) : ∑ i ∈ T, B^(f i) ≡ T.card [MOD B-1] := by
    classical
    induction T using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a T h ih =>
      rw [sum_insert h, card_insert_of_not_mem h, Nat.add_comm T.card]
      simpa only [one_pow] using (unit.pow (f a)).add ih
  rw [←sum_filter_add_sum_filter_not S (fun i => f i < k), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd high, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt small]
  exact Eq.trans (total L) (Nat.mod_eq_of_lt sz)

noncomputable def checkCellsFor (B M n prior : ℕ) : List Block → Bool
  | [] => prior == M
  | (last,A,_,_)::rest =>
    let cumulative := n%(B^(last+1))%(B-1)
    let cells := cumulative-prior
    decide ((A-1)*2^360 < cells ∧ cells ≤ A*2^360) &&
      checkCellsFor B M n cumulative rest

noncomputable abbrev checkCells := checkCellsFor base period

theorem cells :
    selected.prod = period ∧ period < base-1 ∧
    profiles 1 selected = (period,period) ∧
    checkCells (profiles base selected).2 0 plan = true := by
  decide +kernel

theorem price :
    validAt duration 0 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 22961639497096066107514894573004934569325302441653903768191124605075543063139629899073369885750092455023924218750186815488 ∧
    12*(chargeAt duration 0 plan * 2^360) < previous ∧
    1000*chargeAt duration 0 plan < 926*chargeAt duration 0 TiltedPrimitive.plan := by
  decide +kernel

theorem control :
    50500001*51600037 = 2605801920100037 ∧
    110*(50500001+51600037) = 10405687380+24*385^2*232 ∧
    110%11 = 0 ∧ 110%7 ≠ 0 ∧ (48*10405687380)%7 = 3 ∧
    (∀ x : Fin 7, (x.val^2)%7 ≠ 3) ∧ 350-232 = 118 ∧
    profiles 100 [11,7] = (40+31*100+6*100^2,30+32*100+15*100^2) := by
  decide +kernel

end PrimeFactors.TiltedPivotBudget
