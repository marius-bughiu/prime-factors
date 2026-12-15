import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Divisors

/-! A union bound for simultaneous low-order exceptions. CRT transfers the
count to uniform draws modulo the product, including nonunits. We charge
zero separately and prove that every other nonunit gives a proper divisor. -/

namespace PrimeFactors.TiltedExceptions
open Finset Polynomial
open scoped Classical
set_option exponentiation.threshold 2050

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

/-- A common positive exponent has the form h*f with a bounded multiplier
and a small divisor of L. -/
noncomputable def exceptional (H L : ℕ) : Finset (ZMod p × ZMod q) :=
  univ.filter fun z => ∃ h ∈ Icc 1 (2*H), ∃ f ∈ L.divisors, f < 2^310 ∧
    z.1^(h*f) = 1 ∧ z.2^(h*f) = 1

private theorem roots_bound (n : ℕ) :
    (nthRootsFinset n (1 : ZMod p)).card ≤ n := by
  rw [nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots n _)

/-- The union bound also holds when one of the two index sets is empty. -/
theorem exceptional_count (H L : ℕ) :
    (exceptional p q H L).card ≤ 2*H * L.divisors.card * (2*H*2^310)^2 := by
  let indices := Icc 1 (2*H) ×ˢ (L.divisors.filter fun f => f < 2^310)
  let pairs := fun i : ℕ × ℕ =>
    nthRootsFinset (i.1*i.2) (1 : ZMod p) ×ˢ nthRootsFinset (i.1*i.2) (1 : ZMod q)
  have covers : exceptional p q H L ⊆ indices.biUnion pairs := by
    intro z hz
    obtain ⟨h,hh,f,hf,small,hx,hy⟩ := (mem_filter.mp hz).2
    have pos : 0 < h*f := Nat.mul_pos (mem_Icc.mp hh).1 (Nat.pos_of_mem_divisors hf)
    exact mem_biUnion.mpr ⟨(h,f), mem_product.mpr ⟨hh,mem_filter.mpr ⟨hf,small⟩⟩,
      mem_product.mpr ⟨(mem_nthRootsFinset pos _).mpr hx, (mem_nthRootsFinset pos _).mpr hy⟩⟩
  have one : ∀ i ∈ indices, (pairs i).card ≤ (2*H*2^310)^2 := by
    intro i hi
    obtain ⟨hh,hf⟩ := mem_product.mp hi
    have bound := Nat.mul_le_mul (mem_Icc.mp hh).2 (mem_filter.mp hf).2.le
    dsimp only [pairs]
    rw [card_product, pow_two]
    exact Nat.mul_le_mul ((roots_bound p _).trans bound) ((roots_bound q _).trans bound)
  have count : indices.card ≤ 2*H * L.divisors.card := by
    unfold indices
    rw [card_product,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  exact (card_le_card covers).trans ((card_biUnion_le_card_mul _ _ _ one).trans
    (Nat.mul_le_mul_right _ count))

/-- This event is defined modulo the public product alone. -/
noncomputable def lowOrder (N H L : ℕ) [NeZero N] : Finset (ZMod N) :=
  univ.filter fun z => ∃ h ∈ Icc 1 (2*H), ∃ f ∈ L.divisors, f < 2^310 ∧ z^(h*f) = 1

/-- CRT preserves the simultaneous test in both directions. -/
theorem crt_iff (ne : p ≠ q) (H L : ℕ) (z : ZMod (p*q)) :
    z ∈ lowOrder (p*q) H L ↔
      ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr ne) z ∈
        exceptional p q H L := by
  let crt := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr ne)
  simp only [lowOrder, exceptional, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h,hh,f,hf,small,hz⟩
    have eq := congrArg crt hz
    rw [map_pow,map_one] at eq
    exact ⟨h,hh,f,hf,small,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · rintro ⟨h,hh,f,hf,small,hx,hy⟩
    refine ⟨h,hh,f,hf,small,crt.injective ?_⟩
    rw [map_pow,map_one]
    exact Prod.ext hx hy

theorem lowOrder_count (ne : p ≠ q) (H L : ℕ) :
    (lowOrder (p*q) H L).card = (exceptional p q H L).card := by
  let crt := ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr ne)
  have im : (lowOrder (p*q) H L).image crt = exceptional p q H L := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (crt_iff p q ne H L z).mp hz
    · intro hx
      obtain ⟨z,rfl⟩ := crt.surjective x
      exact ⟨z,(crt_iff p q ne H L z).mpr hx,rfl⟩
  rw [← im,card_image_of_injective _ crt.injective]

/-- Zero is the only nonunit charged as a failed draw. -/
noncomputable def rejected (N H L : ℕ) [NeZero N] : Finset (ZMod N) :=
  insert 0 (lowOrder N H L)

theorem lowOrder_unit {N H L : ℕ} [NeZero N] {z : ZMod N} (hz : z ∈ lowOrder N H L) :
    IsUnit z := by
  obtain ⟨h,hh,f,hf,_,eq⟩ := (mem_filter.mp hz).2
  have pos : 0 < h*f := Nat.mul_pos (mem_Icc.mp hh).1 (Nat.pos_of_mem_divisors hf)
  exact IsUnit.of_pow_eq_one eq pos.ne'

theorem nonunit_rejected_iff {N H L : ℕ} [NeZero N] {z : ZMod N} (nu : ¬ IsUnit z) :
    z ∈ rejected N H L ↔ z = 0 := by
  rw [rejected, mem_insert, or_iff_left (fun h => nu (lowOrder_unit h))]

theorem rejected_count (ne : p ≠ q) (H L : ℕ) :
    (rejected (p*q) H L).card = (exceptional p q H L).card + 1 := by
  letI : Fact (1 < p*q) := ⟨(Fact.out : p.Prime).one_lt.trans_le
    (Nat.le_mul_of_pos_right p (Fact.out : q.Prime).pos)⟩
  have nz : (0 : ZMod (p*q)) ∉ lowOrder (p*q) H L :=
    fun h => (lowOrder_unit h).ne_zero rfl
  rw [rejected,card_insert_of_not_mem nz,lowOrder_count p q ne]

/-- For every nonzero nonunit one gcd gives a proper divisor. -/
theorem nonunit_split {N : ℕ} [NeZero N] (z : ZMod N) (nz : z ≠ 0) (nu : ¬ IsUnit z) :
    1 < z.val.gcd N ∧ z.val.gcd N < N ∧ z.val.gcd N ∣ N := by
  have pos := Nat.pos_of_ne_zero ((ZMod.val_eq_zero z).not.mpr nz)
  have bad : z.val.gcd N ≠ 1 := by
    intro eq
    have unit := (ZMod.isUnit_iff_coprime z.val N).mpr eq
    rw [ZMod.natCast_zmod_val] at unit
    exact nu unit
  exact ⟨lt_of_le_of_ne (Nat.gcd_pos_of_pos_left N pos) (Ne.symm bad),
    lt_of_le_of_lt (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _)) (ZMod.val_lt z),
    Nat.gcd_dvd_right _ _⟩

/-- Includes the extra rejected draw at zero. -/
theorem rejected_scaled (ne : p ≠ q) {L : ℕ} (size : 2^2047 ≤ p*q)
    (divs : L.divisors.card ≤ 2^101) :
    (rejected (p*q) (11*2^402) L).card * 2^106 < p*q := by
  rw [rejected_count p q ne]
  have bound := (exceptional_count p q (11*2^402) L).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ divs))
  exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right (2^106) (Nat.add_le_add_right bound 1))
    (by decide +kernel : _ < 2^2047)) size

/-- The probability for a uniform draw from all residues modulo the product. -/
theorem rejected_probability (ne : p ≠ q) {L : ℕ} (size : 2^2047 ≤ p*q)
    (divs : L.divisors.card ≤ 2^101) :
    ((rejected (p*q) (11*2^402) L).card : ℚ) / Fintype.card (ZMod (p*q)) <
      1 / (2:ℚ)^106 := by
  rw [ZMod.card]
  have den : (0:ℚ) < ↑(p*q) := by
    exact_mod_cast lt_of_lt_of_le (by decide +kernel : 0 < 2^2047) size
  rw [div_lt_div_iff₀ den (pow_pos (by decide : (0:ℚ) < 2) 106),one_mul]
  exact_mod_cast rejected_scaled p q ne size divs

end PrimeFactors.TiltedExceptions
