import PrimeFactors.DivisorSignPlateau
import PrimeFactors.SampledSieve
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Factorial

/-! Counting public multipliers at one candidate prime. -/
namespace PrimeFactors.DivisorSignMultiplierRuns

open Finset ZMod
open DivisorSignPlateau
open private PrimeFactors.ReciprocalSumCharacter.reciprocity from PrimeFactors.ReciprocalSumCharacter

variable {r : ℕ} [Fact r.Prime]

/-- At a prime candidate the original public Jacobi test is a single
quadratic character in the multiplier. Positive integer representatives
include all residue classes, including zero modulo the candidate. -/
theorem public_sign {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (odd : Odd r) (i : ℕ) :
    jacobiSym (r : ℤ) (modulus N L i) =
      quadraticChar (ZMod r) (1 - (4*N*L : ℕ)*(i+1 : ℕ) : ZMod r) := by
  let d := modulus N L i
  have hd : d % 4 = 3 := three hn hl i
  have rec := PrimeFactors.ReciprocalSumCharacter.reciprocity hd odd
  rw [← jacobiSym.legendreSym.to_jacobiSym r (-(d : ℤ))] at rec
  have eq : d+1 = 4*N*L*(i+1) :=
    Nat.sub_add_cancel (show 0 < 4*N*L*(i+1) by positivity)
  have coord := congrArg (fun m : ℕ => (m : ZMod r)) eq
  push_cast at coord
  change _ = quadraticChar (ZMod r) _
  convert rec using 1
  change quadraticChar (ZMod r) _ = quadraticChar (ZMod r) _
  congr 1
  push_cast
  linear_combination coord

/-- All k public signs at the normalized parameter z. -/
def Passes (k : ℕ) (z : ZMod r) : Prop :=
  ∀ i : Fin k, quadraticChar (ZMod r) (1-z*((i.val : ZMod r)+1)) = 1

/-- A nonzero end point and the previous k positions have a single sign.
A zero anywhere breaks the run. -/
def ConstantRun (k : ℕ) (t : ZMod r) : Prop :=
  t ≠ 0 ∧ ∀ i : Fin k, quadraticChar (ZMod r) (t-((i.val : ZMod r)+1)) =
    quadraticChar (ZMod r) t

theorem public_passes {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (odd : Odd r) (k : ℕ) :
    (∀ i : Fin k, jacobiSym (r : ℤ) (modulus N L i.val) = 1) ↔
      Passes k ((4*N*L : ℕ) : ZMod r) := by
  unfold Passes
  apply forall_congr'
  intro i
  rw [public_sign hn hl odd]
  push_cast
  rfl

/-- The nonzero-scale hypothesis holds for any candidate prime above k and
2 that does not divide the input. -/
theorem false_scale {N k : ℕ} (odd_prime : 2 < r) (large : k < r) (false_prime : ¬r ∣ N) :
    ((4*N*k.factorial : ℕ) : ZMod r) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd]
  have prime := (Fact.out : r.Prime)
  intro dv
  rcases prime.dvd_mul.mp dv with dvN | dvk
  · rcases prime.dvd_mul.mp dvN with dv4 | dvN
    · have dv2 : r ∣ 2 := (prime.dvd_mul.mp (show r ∣ 2*2 from dv4)).elim id id
      exact (not_le_of_gt odd_prime) (Nat.le_of_dvd (by decide) dv2)
    · exact false_prime dvN
  · exact (not_le_of_gt large) (prime.dvd_factorial.mp dvk)

/-- The finite positive seed count uses exactly the original integer
tests, with seed u+1 for zero-based u. -/
theorem public_seed_count {N : ℕ} (hn : 0 < N) (odd : Odd r) (k H : ℕ) :
    Nat.card {u : Fin H // ∀ i : Fin k, jacobiSym (r : ℤ)
      (modulus N (k.factorial*(u.val+1)) i.val) = 1} =
    Nat.card {u : Fin H // Passes k (((4*N*k.factorial : ℕ) : ZMod r) *
      ((u.val : ZMod r)+1))} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro u
  rw [public_passes hn (Nat.mul_pos (Nat.factorial_pos k) (Nat.succ_pos u.val)) odd]
  have step : ((4*N*(k.factorial*(u.val+1)) : ℕ) : ZMod r) =
      ((4*N*k.factorial : ℕ) : ZMod r)*((u.val : ZMod r)+1) := by
    push_cast
    ring
  rw [step]

theorem passes_zero (k : ℕ) : Passes k (0 : ZMod r) := by
  intro i
  simp

/-- Inverting z turns the evenly spaced affine forms into consecutive
positions in the ordinary Legendre sequence. -/
theorem passes_iff_run (k : ℕ) {z : ZMod r} (hz : z ≠ 0) :
    Passes k z ↔ ConstantRun k z⁻¹ := by
  have zi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have prod : quadraticChar (ZMod r) z * quadraticChar (ZMod r) z⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hz, map_one]
  have cancel : quadraticChar (ZMod r) z ≠ 0 := mt quadraticChar_eq_zero_iff.mp hz
  have eq (i : Fin k) : 1-z*((i.val : ZMod r)+1) =
      z*(z⁻¹-((i.val : ZMod r)+1)) := by rw [mul_sub, mul_inv_cancel₀ hz]
  constructor
  · intro h
    refine ⟨zi, fun i => mul_left_cancel₀ cancel ?_⟩
    rw [prod, ← map_mul, ← eq]
    exact h i
  · rintro ⟨_,h⟩ i
    rw [eq, map_mul, h, prod]

/-- There is one automatic multiplier, plus exactly one for every
length-(k+1) constant-sign window. This holds for every nonzero scale a. -/
theorem complete_count (k : ℕ) {a : ZMod r} (ha : a ≠ 0) :
    Nat.card {h : ZMod r // Passes k (a*h)} =
      1 + Nat.card {t : ZMod r // ConstantRun k t} := by
  classical
  let e := (Equiv.mulLeft₀ a ha).subtypeEquiv
    (p := fun h : ZMod r => Passes k (a*h)) (q := Passes (r:=r) k) (fun _ => Iff.rfl)
  let A := univ.filter (Passes (r:=r) k)
  let R := univ.filter (ConstantRun (r:=r) k)
  have zero_mem : (0 : ZMod r) ∈ A := mem_filter.mpr ⟨mem_univ _, passes_zero k⟩
  have nonzero : (A.erase 0).card = R.card := by
    refine card_bij' (fun z _ => z⁻¹) (fun t _ => t⁻¹) ?_ ?_ (fun _ _ => inv_inv _) (fun _ _ => inv_inv _)
    · intro z hz
      obtain ⟨ne,mem⟩ := mem_erase.mp hz
      exact mem_filter.mpr ⟨mem_univ _, (passes_iff_run k ne).mp (mem_filter.mp mem).2⟩
    · intro t ht
      have run := (mem_filter.mp ht).2
      have ne := inv_ne_zero run.1
      refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_univ _, (passes_iff_run k ne).mpr ?_⟩⟩
      simpa only [inv_inv] using run
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  change A.card = 1 + R.card
  have remove := card_erase_add_one zero_mem
  omega

/-- The incomplete positive multiplier range 1 through H contains at most b
copies of any residue when H ≤ b*r. The scale may be zero for this bound. -/
theorem positive_seed_bound {H b : ℕ} (fit : H ≤ b*r) (k : ℕ) (a : ZMod r) :
    Nat.card {u : Fin H // Passes k (a*((u.val : ZMod r)+1))} ≤
      b * Nat.card {h : ZMod r // Passes k (a*h)} := by
  let f (u : {u : Fin H // Passes k (a*((u.val : ZMod r)+1))}) :
      Fin b × {h : ZMod r // Passes k (a*h)} :=
    (⟨u.val.val/r, (Nat.div_lt_iff_lt_mul (Fact.out : r.Prime).pos).mpr (u.val.isLt.trans_le fit)⟩,
      ⟨(u.val.val : ZMod r)+1, u.property⟩)
  have inject : Function.Injective f := by
    intro x y heq
    have q := congrArg (fun p => (p.1 : Fin b).val) heq
    have h := congrArg (fun p => (p.2 : {h : ZMod r // Passes k (a*h)}).val) heq
    change x.val.val / r = y.val.val / r at q
    change (x.val.val : ZMod r)+1 = (y.val.val : ZMod r)+1 at h
    have same := congrArg ZMod.val (add_right_cancel h)
    simp only [ZMod.val_natCast] at same
    apply Subtype.ext
    apply Fin.ext
    calc
      _ = x.val.val % r + r*(x.val.val / r) := (Nat.mod_add_div ..).symm
      _ = y.val.val % r + r*(y.val.val / r) := by rw [q, same]
      _ = _ := Nat.mod_add_div ..
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_fin] using Nat.card_le_card_of_injective f inject

private theorem twice_card_sum {ι : Type*} (J : Finset ι) :
    2 * ∑ S ∈ J.powerset, (S.card : ℝ) = J.card * (2:ℝ)^J.card := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [sum_powerset_insert hi]
    have shift : (∑ S ∈ J.powerset, ((insert i S).card : ℝ)) =
        ∑ S ∈ J.powerset, ((S.card : ℝ)+1) := by
      apply sum_congr rfl
      intro S hS
      rw [card_insert_of_not_mem (fun mem => hi ((mem_powerset.mp hS) mem))]
      push_cast
      rfl
    rw [shift, sum_add_distrib, card_insert_of_not_mem hi, pow_succ]
    simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one]
    linarith

/-- Twice the sum of (degree − 1) over nonempty subsets, including the
vanishing singleton contribution. -/
theorem twice_weil_coefficient {ι : Type*} [DecidableEq ι] (J : Finset ι) :
    2 * ∑ S ∈ J.powerset.erase ∅, ((S.card : ℝ)-1) =
      ((J.card : ℝ)-2)*2^J.card+2 := by
  classical
  have empty_mem : ∅ ∈ J.powerset := by simp
  have restore := sum_erase_add J.powerset (fun S : Finset ι => (S.card : ℝ)-1) empty_mem
  simp only [card_empty, Nat.cast_zero, zero_sub] at restore
  conv_rhs at restore => rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat] at restore
  linarith [twice_card_sum J]

noncomputable def signValue {k : ℕ} (i : Fin k) (z : ZMod r) : ℝ :=
  quadraticChar (ZMod r) (1-z*((i.val : ZMod r)+1))

/-- The finite deduction from the one-sided complete character estimates.
For odd r and k < r the products have distinct roots, so the published
Weil estimate supplies E = √r. Zero signs contribute a nonnegative amount
to the upper bound even though the corresponding multiplier fails. -/
theorem complete_weil_bound (k : ℕ) (E : ℝ)
    (weil : ∀ S : Finset (Fin k), S.Nonempty →
      (∑ z : ZMod r, ∏ i ∈ S, signValue i z) ≤ ((S.card : ℝ)-1)*E) :
    2 * (2:ℝ)^k * (Nat.card {z : ZMod r // Passes k z} : ℝ) ≤
      2*r + (((k:ℝ)-2)*2^k+2)*E := by
  classical
  let J := (univ : Finset (Fin k))
  let C := (univ : Finset (ZMod r)).filter (Passes k)
  let W := fun z : ZMod r => ∏ i ∈ J, (1+signValue i z)
  have nonneg (i : Fin k) (z : ZMod r) : 0 ≤ 1+signValue i z := by
    unfold signValue
    by_cases hz : 1-z*((i.val : ZMod r)+1) = 0
    · simp [hz]
    · rcases quadraticChar_dichotomy hz with s | s <;> simp [s]
  have major : ∀ z : ZMod r, (if z ∈ C then (2:ℝ)^k else 0) ≤ W z := by
    intro z
    by_cases hz : z ∈ C
    · have h := (mem_filter.mp hz).2
      have eq (i : Fin k) : signValue i z = 1 := by unfold signValue; rw [h i]; norm_num
      norm_num [hz, W, eq, J]
    · simpa only [if_neg hz] using (prod_nonneg (fun i _ => nonneg i z) : 0 ≤ W z)
  let M := fun S : Finset (Fin k) => ∑ z : ZMod r, ∏ i ∈ S, signValue i z
  have expansion : (∑ z : ZMod r, W z) = ∑ S ∈ J.powerset, M S := by
    simp only [W, prod_one_add]
    rw [sum_comm]
  have first : (2:ℝ)^k * (C.card : ℝ) ≤ ∑ S ∈ J.powerset, M S := by
    rw [← expansion]
    convert sum_le_sum (fun z (_ : z ∈ (univ : Finset (ZMod r))) => major z) using 1
    simp [mul_comm]
  have empty_mem : ∅ ∈ J.powerset := by simp
  have M0 : M ∅ = r := by simp [M, ZMod.card]
  have rest : (∑ S ∈ J.powerset.erase ∅, M S) ≤
      (∑ S ∈ J.powerset.erase ∅, ((S.card : ℝ)-1))*E := by
    rw [sum_mul]
    exact sum_le_sum fun S hS => weil S (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1)
  have combined := sum_erase_add J.powerset M empty_mem
  rw [M0] at combined
  have coeff := congrArg (fun x : ℝ => x*E) (twice_weil_coefficient J)
  simp only [J, card_univ, Fintype.card_fin] at coeff
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change 2 * 2^k * (C.card : ℝ) ≤ _
  linarith

/-- For a false 1024-bit candidate the complete estimate (with √r rounded
upward to r/2^511) bounds the count among 2^1024 positive seeds. -/
theorem one_family_width_bound {a : ZMod r} (ha : a ≠ 0)
    (low : 2^1023 ≤ r) (high : r < 2^1024)
    (weil : ∀ S : Finset (Fin 400), S.Nonempty →
      (∑ z : ZMod r, ∏ i ∈ S, signValue i z) ≤ ((S.card : ℝ)-1)*(r/2^511)) :
    Nat.card {u : Fin (2^1024) // Passes 400 (a*((u.val : ZMod r)+1))} ≤ 2^626 := by
  let C := Nat.card {z : ZMod r // Passes 400 z}
  have bound := complete_weil_bound 400 ((r:ℝ)/2^511) weil
  change 2 * 2^400 * (C : ℝ) ≤ _ at bound
  have tight : 2^399 * C ≤ r := by
    have nonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
    have hr : (2:ℝ)^399 * C ≤ r := by
      norm_num1 at bound ⊢
      linarith only [bound, nonneg]
    exact_mod_cast hr
  let e := (Equiv.mulLeft₀ a ha).subtypeEquiv
    (p := fun h : ZMod r => Passes 400 (a*h)) (q := Passes (r:=r) 400) (fun _ => Iff.rfl)
  have fit : 2^1024 ≤ 2*r := by
    calc 2^1024 = 2*2^1023 := by rw [show 1024 = 1023+1 by rfl, pow_succ, Nat.mul_comm]
         _ ≤ 2*r := Nat.mul_le_mul_left 2 low
  have short := positive_seed_bound fit 400 a
  rw [Nat.card_congr e] at short
  change _ ≤ 2*C at short
  apply short.trans
  norm_num1 at tight high ⊢
  omega

/-- Count ordered triples for which some false candidate survives. The
finite candidate set may include every prime of the specified bit width. -/
theorem three_family_width_bound {δ : Type*} (C : Finset δ)
    (small : C.card ≤ 2^1023) (seeds : δ → Finset (Fin (2^1024)))
    (per_case : ∀ d ∈ C, (seeds d).card ≤ 2^626) :
    (C.biUnion (fun d => Fintype.piFinset (fun _ : Fin 3 => seeds d))).card * 2^171 ≤
      (2^1024)^3 := by
  have count := PrimeFactors.surviving_sample_count C seeds (2^626) 3 per_case
  calc
    _ ≤ (2^1023 * (2^626)^3) * 2^171 :=
      Nat.mul_le_mul_right _ (count.trans (Nat.mul_le_mul_right _ small))
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul]

end PrimeFactors.DivisorSignMultiplierRuns
