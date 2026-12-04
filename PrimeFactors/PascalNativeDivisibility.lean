import PrimeFactors.ChebyshevPrimePowers
import Mathlib.Data.Nat.Choose.Factorization

/-! Finite certificates for divisors of an unreduced binomial coefficient.
The checker reads low base-p digits of the two lower summands and stops once
it has witnessed the requested number of carries. -/
namespace PrimeFactors.PascalNativeDivisibility
open Finset

/-- Starting with the boundary at modulus `z`, test up to `fuel` boundaries. -/
def enough (x y p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, wanted => wanted == 0
  | fuel+1, z, wanted =>
    if wanted = 0 then true
    else enough x y p fuel (z*p) (if z ≤ x%z + y%z then wanted-1 else wanted)

private theorem enough_iff (x y p wanted i fuel : ℕ) :
    enough x y p fuel (p^i) wanted = true ↔
      wanted ≤ ((Ico i (i+fuel)).filter fun j => p^j ≤ x%p^j + y%p^j).card := by
  induction fuel generalizing i wanted with
  | zero => simp [enough]
  | succ fuel ih =>
    rw [enough]
    by_cases zero : wanted=0
    · simp [zero]
    rw [if_neg zero,←pow_succ,ih]
    rw [←Nat.Ico_insert_succ_left (show i < i+(fuel+1) by omega)]
    have hi : i ∉ (Ico (i+1) (i+(fuel+1))).filter
        (fun j => p^j ≤ x%p^j + y%p^j) := by simp
    rw [filter_insert]
    by_cases yes : p^i ≤ x%p^i + y%p^i
    · simp only [yes,if_true,Finset.card_insert_of_not_mem hi]
      rw [show i+1+fuel=i+(fuel+1) by omega]
      omega
    · simp [yes,show i+1+fuel=i+(fuel+1) by omega]

/-- A partial digit check at any depth is a lower bound. -/
theorem valuation_ge {x y p fuel wanted : ℕ} (prime : p.Prime)
    (test : enough x y p fuel p wanted = true) :
    wanted ≤ padicValNat p ((x+y).choose x) := by
  letI : Fact p.Prime := ⟨prime⟩
  let endAt := max (1+fuel) (Nat.log p (x+y)+1)
  have room : 1+fuel ≤ endAt := le_max_left ..
  have width : Nat.log p (x+y)<endAt :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
  rw [padicValNat_choose (Nat.le_add_right x y) width,Nat.add_sub_cancel_left]
  apply ((enough_iff x y p wanted 1 fuel).mp (by simpa only [pow_one] using test)).trans
  apply card_le_card
  exact filter_subset_filter _ (fun j h => mem_Ico.mpr
    ⟨(mem_Ico.mp h).1,lt_of_lt_of_le (mem_Ico.mp h).2 room⟩)

/-- At full width a failed request is a strict upper bound. -/
theorem valuation_lt {x y p fuel wanted : ℕ} (prime : p.Prime)
    (width : x+y < p^(1+fuel)) (test : enough x y p fuel p wanted = false) :
    padicValNat p ((x+y).choose x) < wanted := by
  letI : Fact p.Prime := ⟨prime⟩
  have lg : Nat.log p (x+y)<1+fuel := by
    rcases Nat.eq_zero_or_pos (x+y) with h|h
    · simp [h]
    · exact (Nat.lt_pow_iff_log_lt prime.one_lt h.ne').mp width
  rw [padicValNat_choose (Nat.le_add_right x y) lg,Nat.add_sub_cancel_left]
  apply lt_of_not_ge
  intro le
  have := (enough_iff x y p wanted 1 fuel).mpr le
  simp [test] at this

/-- Balanced computation tree to check a consecutive block of bases. -/
def block (test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => test lo
  | depth+1, lo => block test depth lo && block test depth (lo+2^depth)

/-- Smaller separately checked blocks compose without expanding their proofs. -/
theorem block_pair {test : ℕ → Bool} {depth lo : ℕ}
    (left : block test depth lo=true)
    (right : block test depth (lo+2^depth)=true) :
    block test (depth+1) lo=true := by simp [block,left,right]

theorem in_block {test : ℕ → Bool} {depth lo p : ℕ} (lower : lo≤p)
    (upper : p<lo+2^depth) (h : block test depth lo = true) : test p = true := by
  induction depth generalizing lo with
  | zero =>
    rw [pow_zero] at upper
    have he : p=lo := by omega
    simpa [he,block] using h
  | succ d ih =>
    rw [block,Bool.and_eq_true] at h
    rw [pow_succ] at upper
    by_cases first : p<lo+2^d
    · exact ih lower first h.1
    · exact ih (by omega : lo+2^d≤p) (by omega) h.2

/-- The number of powers of a base that fit a fixed cap. Structural fuel
keeps the finite certificate reducible by the kernel. -/
def logDemand (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => if m<p then 0 else logDemand p f (m/p)+1

theorem logDemand_eq {p : ℕ} (big : 1<p) (m fuel : ℕ) (width : m<p^fuel) :
    logDemand p fuel m=Nat.log p m := by
  induction fuel generalizing m with
  | zero =>
    rw [pow_zero] at width
    simp [logDemand, Nat.log_of_lt (by omega : m<p)]
  | succ f ih =>
    rw [logDemand]
    split <;> rename_i h
    · exact (Nat.log_of_lt h).symm
    · rw [Nat.log_of_one_lt_of_le big (by omega),ih]
      exact (Nat.div_lt_iff_lt_mul (by omega : 0<p)).mpr (by simpa [pow_succ] using width)

theorem lcm_dvd {x y m fuel : ℕ}
    (tested : ∀ p, 2≤p → p≤m → enough x y p fuel p (Nat.log p m) = true) :
    ChebyshevPrimePowers.L m ∣ (x+y).choose x := by
  apply (Nat.factorization_le_iff_dvd (ChebyshevPrimePowers.L_pos _).ne'
    (Nat.choose_pos (Nat.le_add_right x y)).ne').mp
  intro p
  by_cases pr : p.Prime
  · rw [ChebyshevPrimePowers.valuation_L pr,Nat.factorization_def _ pr]
    by_cases inside : p≤m
    · exact valuation_ge pr (tested p pr.two_le inside)
    · simp [Nat.log_of_lt (by omega : m<p)]
  · simp [Nat.factorization_eq_zero_of_non_prime _ pr]

/-- Each positive modulus through the same endpoint divides the LCM. -/
theorem dvd_lcm {d m : ℕ} (pos : 0<d) (small : d≤m) : d ∣ ChebyshevPrimePowers.L m := by
  apply (Nat.factorization_le_iff_dvd pos.ne' (ChebyshevPrimePowers.L_pos _).ne').mp
  intro p
  by_cases pr : p.Prime
  · rw [ChebyshevPrimePowers.valuation_L pr]
    exact (Nat.pow_le_iff_le_log pr.one_lt (pos.trans_le small).ne').mp
      ((Nat.le_of_dvd pos (Nat.ordProj_dvd d p)).trans small)
  · simp [Nat.factorization_eq_zero_of_non_prime _ pr]

theorem lcm_of_block {x y m fuel depth : ℕ} (size : m ≤ 2^depth)
    (h : block (fun p=>enough x y p fuel p (logDemand p (depth+1) m)) depth 2=true) :
    ChebyshevPrimePowers.L m ∣ (x+y).choose x := by
  apply lcm_dvd (fuel:=fuel)
  intro p hp small
  have two : m < 2^(depth+1) := by
    have : 0<2^depth := pow_pos (by decide) _
    rw [pow_succ]; omega
  have width := two.trans_le (Nat.pow_le_pow_left hp _)
  rw [←logDemand_eq (by omega : 1<p) _ _ width]
  have point := @in_block _ depth 2 p hp (by omega) h
  exact point

/-- Legendre demand using all powers below the supplied endpoint. -/
noncomputable def factorialDemand (m p endAt : ℕ) : ℕ := ∑ i ∈ Ico 1 endAt, m/p^i

theorem factorial_demand {m p endAt : ℕ} (pr : p.Prime) (width : m<2^endAt)
    (pos : 0<endAt) : padicValNat p m.factorial=factorialDemand m p endAt := by
  letI : Fact p.Prime := ⟨pr⟩
  apply padicValNat_factorial
  rcases Nat.eq_zero_or_pos m with h|h
  · simpa [h] using pos
  · exact (Nat.lt_pow_iff_log_lt pr.one_lt h.ne').mp
      (width.trans_le (Nat.pow_le_pow_left pr.two_le _))

theorem factorial_dvd {x y m fuel endAt : ℕ} (width : m<2^endAt) (pos : 0<endAt)
    (tested : ∀ p, 2≤p → p≤m → enough x y p fuel p (factorialDemand m p endAt) = true) :
    m.factorial ∣ (x+y).choose x := by
  apply (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_pos (Nat.le_add_right x y)).ne').mp
  intro p
  by_cases pr : p.Prime
  · by_cases inside : p≤m
    · rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr,factorial_demand pr width pos]
      exact valuation_ge pr (tested p pr.two_le inside)
    · simp [Nat.factorization_factorial_eq_zero_of_lt (by omega : m<p)]
  · simp [Nat.factorization_eq_zero_of_non_prime _ pr]

theorem factorial_not_dvd {x y p m endAt : ℕ} (pr : p.Prime)
    (width : m<2^endAt) (pos : 0<endAt)
    (short : padicValNat p ((x+y).choose x) < factorialDemand m p endAt) :
    ¬m.factorial ∣ (x+y).choose x := by
  intro divides
  have h := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.choose_pos (Nat.le_add_right x y)).ne').mpr divides p
  rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr,factorial_demand pr width pos] at h
  omega

/-- Euclidean division in any observation modulus. -/
theorem quotient_residue (B N m : ℕ) :
    (B%N : ZMod m) = (B : ZMod m) - (N : ZMod m)*((B/N)%m : ℕ) := by
  rw [ZMod.natCast_mod]
  have h := congrArg (fun z : ℕ => (z : ZMod m)) (Nat.mod_add_div B N)
  push_cast at h
  exact eq_sub_of_add_eq h

/-- A supplied quotient modulo a large enough known divisor of the entry
recovers the complete canonical remainder. -/
theorem quotient_readout {B N m : ℕ} (pos : 0<N) (wide : N≤m) (divisor : m∣B) :
    (-(N : ZMod m)*((B/N)%m : ℕ)).val=B%N := by
  have h := quotient_residue B N m
  rw [(ZMod.natCast_zmod_eq_zero_iff_dvd B m).mpr divisor,zero_sub,←neg_mul] at h
  rw [←h,ZMod.val_natCast_of_lt ((Nat.mod_lt B pos).trans_le wide)]

end PrimeFactors.PascalNativeDivisibility
