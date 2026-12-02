import PrimeFactors.AffinePowerLocalPopulation
import PrimeFactors.DivisorWeightedTail
import PrimeFactors.NegativeSquareRootMean
import Mathlib.Tactic.ReduceModChar

/-! Population limits for coincidences between two modular powers whose
public exponent is the square of the product plus or minus one. -/
namespace PrimeFactors.QuadraticPowerMenuPopulation

open Finset MixedPrefixSample AffinePowerLocalPopulation

set_option exponentiation.threshold 8192

def exponent (plus : Bool) (n : ℕ) := if plus then n^2+1 else n^2-1

/-- The two signs and all positive arguments up to the stated bit budget. -/
noncomputable def both (B : ℕ) := hitProducts (exponent true) B ∪ hitProducts (exponent false) B

theorem residue_budget (plus : Bool) :
    PartnerBound (exponent plus) (fun d => d.divisors.card) := by
  apply of_residues (fun d => QuadraticPartnerRoots.lanes d plus)
  · intro p q d pm qm dp d1 d2
    exact QuadraticPartnerRoots.partner (mem_filter.mp pm).2.pos (mem_filter.mp qm).2.pos dp plus d1 d2
  · intro d dp
    exact QuadraticPartnerRoots.lanes_card dp plus

def price (B k H D : ℕ) :=
  2*((2^B)^2*H*(2^k)^2*(2*(B*(2*X)/1023)) + 2*D*(2*X)^2)

theorem minus_budget {B k : ℕ} (small : 2^B≤X) (cutoff : 2^k≤2*X) :
    2^k*(hitProducts (exponent false) B).card ≤ price B k (k+1) (k+5) := by
  simpa only [one_mul,mul_one,price] using weighted_cutoff_budget (exponent false) _
    (residue_budget false) (t:=1) (by decide) small cutoff (DivisorWeightedTail.head k)
    (DivisorWeightedTail.floor_square_sharp k (2*X))

/-- The positive exponent requires roots of minus one. Their total count has a
linear bound, including discriminant factors and repeated prime factors of d. -/
theorem plus_budget {B k : ℕ} (small : 2^B≤X) (cutoff : 2^k≤2*X) :
    2^k*(hitProducts (exponent true) B).card ≤ price B k 1 2 := by
  let w (d : ℕ) := (QuadraticPartnerRoots.lanes d true).card
  have weights : PartnerBound (exponent true) w := by
    apply of_residues (fun d => QuadraticPartnerRoots.lanes d true)
    · intro p q d pm qm dp d1 d2
      exact QuadraticPartnerRoots.partner (mem_filter.mp pm).2.pos (mem_filter.mp qm).2.pos dp true d1 d2
    · intro d _; exact le_rfl
  have head : (∑ d∈Icc 1 (2^k), w d) ≤ 1*2^k := by simpa using NegativeSquareRootMean.head (2^k)
  simpa only [one_mul,mul_one,price] using weighted_cutoff_budget (exponent true) w weights
    (t:=1) (by decide) small cutoff head (NegativeSquareRootMean.floor_square k (2*X))

theorem combined {B k : ℕ} (small : 2^B≤X) (cutoff : 2^k≤2*X) :
    2^k*(both B).card ≤ price B k 1 2 + price B k (k+1) (k+5) := by
  apply (Nat.mul_le_mul_left (2^k) (card_union_le (hitProducts (exponent true) B)
    (hitProducts (exponent false) B))).trans
  rw [Nat.mul_add]; exact Nat.add_le_add (plus_budget small cutoff) (minus_budget small cutoff)

attribute [local irreducible] eligible both hitProducts

private theorem normalize {s k V cap : ℕ} (budget : 2^k*s≤cap)
    (cost : (21000000*2^V)*cap ≤ 2^k*2^2046) : 2^V*s < eligible.card := by
  have h := ((Nat.mul_le_mul_left (21000000*2^V) budget).trans cost).trans_lt
    (Nat.mul_lt_mul_of_pos_left ChebyshevPrimeSample.eligible_count (by positivity : 0<2^k))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k*21000000)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- Both signs at base height 2^256. -/
theorem height256 : 2^219*(both 256).card < eligible.card :=
  normalize (combined (k:=257) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The positive exponent alone at the same height. -/
theorem plus_height256 : 2^227*(hitProducts (exponent true) 256).card < eligible.card :=
  normalize (plus_budget (k:=257) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- Both signs at base height 2^16. -/
theorem height16 : 2^460*(both 16).card < eligible.card :=
  normalize (combined (k:=499) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The positive exponent alone at the same height. -/
theorem plus_height16 : 2^469*(hitProducts (exponent true) 16).card < eligible.card :=
  normalize (plus_budget (k:=499) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- Both signs at base height 2^384. -/
theorem height384 : 2^92*(both 384).card < eligible.card :=
  normalize (combined (k:=129) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- The positive exponent alone at the same height. -/
theorem plus_height384 : 2^98*(hitProducts (exponent true) 384).card < eligible.card :=
  normalize (plus_budget (k:=129) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- A small product where a single positive quadratic exponent has a proper match. -/
theorem classroom : Nat.Prime 523 ∧ Nat.Prime 1021 ∧ 523*1021=533983 ∧
    exponent true 533983=285137844290 ∧ (3:ZMod 533983)^285137844290=159277 ∧
    Nat.gcd (159277-1) 533983=1021 := by
  refine ⟨by decide +kernel,by decide +kernel,by decide,by decide,?_,by decide⟩
  reduce_mod_char

end PrimeFactors.QuadraticPowerMenuPopulation
