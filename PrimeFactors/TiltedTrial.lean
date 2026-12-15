import PrimeFactors.TiltedBatch
import PrimeFactors.TiltedStripping
import PrimeFactors.TiltedExceptions
import PrimeFactors.TiltedTraceScale
import Mathlib.NumberTheory.ArithmeticFunction

namespace PrimeFactors.TiltedTraceBand
open ArithmeticFunction

private theorem count_powers {n : ℕ} (s : Finset ℕ) (e : ℕ → ℕ)
    (pr : ∀ p ∈ s, p.Prime) (fac : n = ∏ p ∈ s, p^(e p)) :
    n.divisors.card = ∏ p ∈ s, (e p+1) := by
  rw [fac, ← sigma_zero_apply, isMultiplicative_sigma.map_prod (fun p => p^(e p)) s]
  · exact Finset.prod_congr rfl fun p hp => sigma_zero_apply_prime_pow (pr p hp)
  · intro p hp q hq ne
    exact (((Nat.coprime_primes (pr p hp) (pr q hq)).mpr ne).pow_left _).pow_right _

private noncomputable def strideExponent (p : ℕ) : ℕ :=
  if p = 2 then 3 else if p = 3 then 1 else if p ∣ 1705 then 4 else 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
/-- In the stride, 2 and 3 have exponents 3 and 1, the three primes in
1705 have exponent 4, and the remaining 57 primes have exponent 2. -/
theorem stride_divisors_exact :
    (24*modulus^2).divisors.card = 4*2*5^3*3^57 := by
  refine (count_powers ((Finset.range 294).filter Nat.Prime) strideExponent
    (fun p hp => (Finset.mem_filter.mp hp).2) ?_).trans ?_
  · decide +kernel
  · decide +kernel

theorem stride_divisors : (24*modulus^2).divisors.card ≤ 2^101 :=
  stride_divisors_exact.trans_le (by decide +kernel)

/-- The order scan uses the known factors of the stride, with repetitions.
It does not factor the input or factor a new large integer. -/
noncomputable def stridePrimes : List ℕ :=
  ((List.range 294).filter Nat.Prime).flatMap (fun p => List.replicate (strideExponent p) p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
theorem stridePrimes_spec : stridePrimes.prod = 24*modulus^2 ∧
    (∀ r ∈ stridePrimes, Nat.Prime r) ∧ stridePrimes.length = 130 := by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  intro r hr
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hr
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp mem
  exact of_decide_eq_true (List.mem_filter.mp hp).2

end PrimeFactors.TiltedTraceBand

namespace PrimeFactors.TiltedTrial
open TiltedStripping TiltedExceptions TiltedTraceBand

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- A draw is from all residues, so even zero is charged. -/
theorem rare (distinct : p ≠ q) (size : 2^2047 ≤ p*q) :
    ((rejected (p*q) height (24*modulus^2)).card : ℚ) / Fintype.card (ZMod (p*q)) <
      1 / (2:ℚ)^106 :=
  rejected_probability p q distinct size stride_divisors

/-- If the short-return test at h vanishes at both primes, perform the
130-step scan. Outside the counted event it either splits the input or
gives a list of at most 2^405 possible sums containing the true sum. -/
theorem fallback (distinct : p ≠ q) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : (ZMod (p*q))ˣ) (ok : (u : ZMod (p*q)) ∉ rejected (p*q) height (24*modulus^2))
    {h : ℕ} (pos : 0 < h) (bound : h ≤ 2*height) (kill : u^((24*modulus^2)*h) = 1) :
    match scan (u^h) (24*modulus^2) stridePrimes with
    | .inl g => 1 < g ∧ g < p*q ∧ g ∣ p*q
    | .inr d => p+q ∈ sums (p*q) d (2^1025) ∧ (sums (p*q) d (2^1025)).card ≤ 2^405 := by
  have spec := strip_or_split Fact.out Fact.out u kill stridePrimes
    stridePrimes_spec.1 stridePrimes_spec.2.1
  cases e : scan (u^h) (24*modulus^2) stridePrimes with
  | inl g => rw [e] at spec; exact spec
  | inr d =>
    rw [e] at spec
    obtain ⟨_,div,_,_,_,_,_,same⟩ := spec
    refine bounded_sums distinct bp bq ?_ same
    by_contra! small
    apply ok
    apply Finset.mem_insert_of_mem
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,Finset.mem_Icc.mpr ⟨pos,bound⟩,
      d,Nat.mem_divisors.mpr ⟨div,by decide +kernel⟩,small,?_⟩
    rw [←Units.val_pow_eq_pow_val,scan_kills e kill,Units.val_one]

/-- Every nonzero nonunit encountered in preflight gives a factor. A zero
is a common return, so fallback applies. The remaining branch is precisely
the hypothesis used by TiltedBatch.lookup. -/
theorem preflight (u : (ZMod (p*q))ˣ) (L H : ℕ) :
    (∀ h : ℕ, 0 < h → h ≤ 2*H → IsUnit ((((u^L)^h : (ZMod (p*q))ˣ):ZMod (p*q))-1)) ∨
    ∃ h : ℕ, 0 < h ∧ h ≤ 2*H ∧
      (u^(L*h) = 1 ∨ (1 < probe (u^L) h ∧ probe (u^L) h < p*q ∧ probe (u^L) h ∣ p*q)) := by
  by_cases clear : ∀ h : ℕ, 0 < h → h ≤ 2*H →
      IsUnit ((((u^L)^h : (ZMod (p*q))ˣ):ZMod (p*q))-1)
  · exact Or.inl clear
  push_neg at clear
  obtain ⟨h,hh,le,bad⟩ := clear
  refine Or.inr ⟨h,hh,le,?_⟩
  by_cases zero : (((u^L)^h : (ZMod (p*q))ˣ):ZMod (p*q))-1 = 0
  · left
    rw [pow_mul]
    exact Units.ext (sub_eq_zero.mp zero)
  · right
    simpa only [probe,Units.val_pow_eq_pow_val] using nonunit_split _ zero bad

open TraceFoldedRight TiltedBatch

/-- Apply the polynomial test to the genuine signed index. A whole-product
equality picks exactly its absolute value. In the other branch at least
one evaluation flags, and any flagged evaluation gives a proper divisor
after a single scan by refine_once. -/
theorem clear_lookup {L H : ℕ} (u : (ZMod (p*q))ˣ)
    (clear : ∀ h : ℕ, 0 < h → h ≤ 2*H →
      IsUnit ((((u^L)^h : (ZMod (p*q))ˣ):ZMod (p*q))-1))
    {a t C i : ℤ} (label : a*p+t*q = C+L*i) (inside : |i| < H)
    {A : Finset (ZMod (p*q))} (row : trace 1 (u^(a+t*(p*q:ℕ)-C)) ∈ A) :
    let g := trace 1 (u^(a+t*(p*q:ℕ)-C))
    let B := (Finset.range H).image (baby (u^L))
    (g = baby (u^L) i.natAbs ∧ ∀ j < H, g = baby (u^L) j → j=i.natAbs) ∨
      ∃ x ∈ B, ¬IsUnit ((batch A B).eval x) ∧
        ∃ y ∈ A \ B, 1 < (x-y).val.gcd (p*q) ∧ (x-y).val.gcd (p*q) < p*q := by
  intro g B
  let f := ZMod.castHom (dvd_mul_right p q) (ZMod p)
  let w := Units.map f.toMonoidHom u
  have hp := (Fact.out : p.Prime)
  have period : w^((p:ℤ)-1)=1 := by
    rw [show (p:ℤ)-1=((p-1:ℕ):ℤ) by exact_mod_cast (Int.natCast_sub hp.one_le).symm,
      zpow_natCast,←(Nat.prime_iff_card_units _).mp hp]
    exact pow_card_eq_one
  have eq := collision w period (Nat.cast_mul p q) label
  rw [←Int.natCast_natAbs,←Nat.cast_mul,zpow_natCast,pow_mul] at eq
  have commute (z : (ZMod (p*q))ˣ) :
      f (trace 1 z) = trace 1 (Units.map f.toMonoidHom z) := by simp [trace]
  have hit : f g = f (baby (u^L) i.natAbs) := by
    dsimp only [g,baby]
    rw [commute,commute,map_zpow,map_pow,map_pow]
    exact eq
  have lt : i.natAbs < H := by
    rw [←Int.natCast_natAbs] at inside
    exact_mod_cast inside
  have mem : baby (u^L) i.natAbs ∈ B :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr lt)
  rcases TiltedBatch.lookup f clear lt row hit with matched|bad
  · exact Or.inl matched
  · exact Or.inr ⟨_,mem,bad,refine_once mem bad⟩

/-- Independent checks of the special cases used to exercise the scan.
The benchmark and the cohort have separate certificates. -/
theorem branch_pairs :
    ∀ x ∈ ([(8633,89,97),(14351,113,127),(141877,337,421),(40576891,6367,6373),
      (159493,349,457),(8680802329,70877,122477),(8722829831,68087,128113)] :
      List (ℕ × ℕ × ℕ)),
      x.2.1 * x.2.2 = x.1 ∧ x.2.1.Prime ∧ x.2.2.Prime := by
  intro x mem
  simp at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end PrimeFactors.TiltedTrial
