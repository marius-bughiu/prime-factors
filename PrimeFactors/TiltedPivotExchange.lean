import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! Compare two adjacent eligible pivot primes before summing over any
suffix. We write the primes as 4a+3 and 4b+3 to avoid truncated subtraction
in the multiplicities. An ineligible coordinate has the same ordinary
score in both states, so its score can be included in the offset. -/
namespace PrimeFactors.TiltedPivotExchange

/-- Cost when the first two eligible primes are 4a+3 then 4b+3 and the
pivot is still being sought. The remaining digits have ordinary score t
and adaptive score u, both including any score already paid. -/
def pair (w : ℕ → ℕ) (a b t u : ℕ) : ℕ :=
  (2*a+2)*((3*b+2)*w t + (b+1)*w (t+1)) +
  (2*a+1)*((2*b+2)*w (t+1) + (2*b+1)*w (u+2))

/-- The two orders have identical contributions when neither digit is
square. All dependence on the adaptive suffix cancels. -/
theorem identity (w : ℕ → ℕ) (a b t u : ℕ) :
    pair w a b t u + 2*a*w t + 2*b*w (t+1) =
    pair w b a t u + 2*b*w t + 2*a*w (t+1) := by
  unfold pair
  ring

/-- Exact saving from testing the larger eligible prime first. -/
theorem saving {w : ℕ → ℕ} (mono : Antitone w) {a b : ℕ} (order : b ≤ a) (t u : ℕ) :
    pair w a b t u + 2*(a-b)*(w t-w (t+1)) = pair w b a t u := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le order
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (mono (Nat.le_succ t))
  unfold pair
  rw [hd,he,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  ring

/-- Every nonincreasing table width profile weakly prefers descending
order, even for an arbitrary fixed tuple of all other coordinates. -/
theorem exchange {w : ℕ → ℕ} (mono : Antitone w) {a b : ℕ} (order : b ≤ a) (t u : ℕ) :
    pair w a b t u ≤ pair w b a t u := by
  exact Nat.le.intro (saving mono order t u)

/-- Summation over suffixes, earlier misses and their multiplicities
preserves the comparison. Terms for an earlier successful pivot are the
same in both orders and can be added as a common charge. -/
theorem total {ι : Type*} (S : Finset ι) (mass ordinary adaptive : ι → ℕ)
    (common : ℕ) {w : ℕ → ℕ} (mono : Antitone w) {a b : ℕ} (order : b ≤ a) :
    common + ∑ i ∈ S, mass i * pair w a b (ordinary i) (adaptive i) ≤
    common + ∑ i ∈ S, mass i * pair w b a (ordinary i) (adaptive i) := by
  exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul_left _ (exchange mono order (ordinary i) (adaptive i))) common

end PrimeFactors.TiltedPivotExchange
