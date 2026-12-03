import PrimeFactors.PascalCandidateCount
import PrimeFactors.PascalHarmonicLifts
import Mathlib.Data.Nat.Factorial.Basic

/-! A finite budget on the full-width primes dividing short harmonic interval numerators. -/
namespace PrimeFactors.HarmonicIntervalPopulation
open Finset
open private bits from PrimeFactors.PascalCandidateCount

/-- K! is a common denominator for every nonempty harmonic interval ending by K. -/
noncomputable def label (K u v : ℕ) := ∑ j ∈ Ico u v, K.factorial/(j+1)

theorem bounds {K u v : ℕ} (uv : u<v) (vK : v≤K) :
    0<label K u v ∧ label K u v≤K*K.factorial := by
  have one : u ∈ Ico u v := mem_Ico.mpr ⟨le_rfl,uv⟩
  have divisor := Nat.dvd_factorial (Nat.succ_pos u) (show u+1≤K by omega)
  constructor
  · have fit := Nat.le_of_dvd (Nat.factorial_pos K) divisor
    exact (Nat.div_pos fit (Nat.succ_pos u)).trans_le (single_le_sum (f:=fun j=>K.factorial/(j+1))
      (fun _ _=>Nat.zero_le _) one)
  · calc
      _ ≤ ∑ _j ∈ Ico u v, K.factorial := sum_le_sum (fun j _=>Nat.div_le_self _ _)
      _ = (v-u)*K.factorial := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem label_bits {K d u v : ℕ} (uv : u<v) (vK : v≤K) (width : K≤2^d) :
    1023*(PascalCandidateCount.large (label K u v)).card ≤ d*(K+1) := by
  have ⟨pos,size⟩ := bounds uv vK
  have hi : label K u v ≤ 2^(d*(K+1)) := calc
    _ ≤ K*K.factorial := size
    _ ≤ K*K^K := Nat.mul_le_mul_left _ (Nat.factorial_le_pow K)
    _ = K^(K+1) := by rw [pow_succ,Nat.mul_comm]
    _ ≤ (2^d)^(K+1) := Nat.pow_le_pow_left width _
    _ = _ := (pow_mul ..).symm
  have upper : (label K u v).log2 < d*(K+1)+1 :=
    (Nat.log2_lt pos.ne').mpr (hi.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  exact (bits pos).trans (by omega)

noncomputable def exceptional (K : ℕ) :=
  ((range K) ×ˢ (range K)).biUnion fun a =>
    if a.1≤a.2 then PascalCandidateCount.large (label K a.1 (a.2+1)) else ∅

/-- A prime dividing one nonempty scaled harmonic interval is in the counted family. -/
theorem member {K u v p : ℕ} (uv : u<v) (vK : v≤K) (hp : p.Prime)
    (lo : 2^1023≤p) (hi : p<2^1024) (hit : p∣label K u v) : p∈exceptional K := by
  apply mem_biUnion.mpr
  refine ⟨(u,v-1),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,?_⟩
  simp only [show u≤v-1 by omega,if_true,show v-1+1=v by omega,PascalCandidateCount.large,mem_filter]
  exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hit,(bounds uv vK).1.ne'⟩,lo,hi⟩

/-- Clearing a common unit denominator identifies the public integer tested by a lift. -/
theorem clear_denominators {K u v N : ℕ} (vK : v≤K)
    (units : ∀ i∈Ico u v, (i+1).Coprime N) :
    (label K u v : ZMod N)=(K.factorial : ZMod N)*PascalHarmonicLifts.harmonic N u v := by
  simp only [label,Nat.cast_sum,PascalHarmonicLifts.harmonic,mul_sum]
  apply sum_congr rfl
  intro i hi
  have div := Nat.dvd_factorial (Nat.succ_pos i) (show i+1≤K by have := (mem_Ico.mp hi).2;omega)
  have eq := congrArg (Nat.cast : ℕ → ZMod N) (Nat.div_mul_cancel div)
  simp only [Nat.cast_mul] at eq
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr (units i hi)
  rw [←eq,mul_assoc,ZMod.mul_inv_of_unit _ unit,mul_one]

/-- Every smaller prime revealed by this normalized comparison occurs in the
finite family of public numerators. Its partner obeys the same inclusion. -/
theorem caught {K u v p q : ℕ} (hp : p.Prime) (hq : q.Prime) (below : K<min p q)
    (uv : u<v) (vK : v≤K) (lo : 2^1023≤p) (hi : p<2^1024)
    (hit : (p:ℤ) ∣ (PascalHarmonicLifts.signed (p*q) v-PascalHarmonicLifts.signed (p*q) u)/((p*q:ℕ):ℤ)) :
    p∈exceptional K := by
  have ps := lt_of_lt_of_le below (min_le_left _ _)
  have qs := lt_of_lt_of_le below (min_le_right _ _)
  have units (i : ℕ) (si : i<v) : (i+1).Coprime (p*q) := by
    exact Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm⟩
  let z := (PascalHarmonicLifts.signed (p*q) v-PascalHarmonicLifts.signed (p*q) u)/((p*q:ℕ):ℤ)
  have digit : (z : ZMod (p*q)) = -PascalHarmonicLifts.harmonic (p*q) u v :=
    (PascalHarmonicLifts.before_nonunit (Nat.mul_pos hp.pos hq.pos) uv.le units).2
  have clear := clear_denominators (u:=u) vK (fun i h=>units i (mem_Ico.mp h).2)
  have zero : ((((K.factorial:ℕ):ℤ)*z+(label K u v:ℕ):ℤ):ZMod (p*q))=0 := by
    push_cast
    rw [digit,clear]
    ring
  have div := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have prime : (p:ℤ) ∣ ((p*q:ℕ):ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_right _ _)
  have divided := (dvd_add_right (dvd_mul_of_dvd_right hit (K.factorial:ℤ))).mp (prime.trans div)
  exact member uv vK hp lo hi (Int.natCast_dvd_natCast.mp divided)

theorem union_bound {K d : ℕ} (width : K≤2^d) :
    (exceptional K).card≤K*K*(d*(K+1)/1023) := by
  unfold exceptional
  have each (a : ℕ × ℕ) (ha : a ∈ (range K) ×ˢ (range K)) :
      (if a.1≤a.2 then PascalCandidateCount.large (label K a.1 (a.2+1)) else ∅).card≤d*(K+1)/1023 := by
    split_ifs with h
    · have hh := (mem_range.mp (mem_product.mp ha).2)
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      simpa only [Nat.mul_comm _ 1023] using label_bits (by omega : a.1<a.2+1) (by omega) width
    · simp
  simpa only [card_product,card_range] using
    card_biUnion_le_card_mul ((range K) ×ˢ (range K)) _ _ each

/-- This covers every pair in the first billion columns, even an adaptive choice. -/
theorem billion : (exceptional (2^30)).card<2^86 :=
  (union_bound (le_refl ((2:ℕ)^30))).trans_lt (by norm_num)

end PrimeFactors.HarmonicIntervalPopulation
