import PrimeFactors.WedgeParitySupport
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The contribution of pairs of split primes to the next wedge bit

The first-order prime-power sum captures the parity. One more bit needs the
second-order contribution in the product of local representation counts.
-/

namespace PrimeFactors.WedgeSecondOrder
open Finset DivisorPrefixModFour WedgeParitySupport
open private PrimeFactors.WedgeParitySupport.local_expand
  PrimeFactors.WedgeParitySupport.gate_product_le from PrimeFactors.WedgeParitySupport

/-- Exactly k primes contribute their split-prime coefficient. All other
primes contribute the square or twice-square indicator. -/
private def layer {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι→ℕ) (k : ℕ) : ℕ :=
  ∑ T∈S.powersetCard k, (∏ i∈T,b i)*(∏ i∈S \ T,a i)

private theorem total {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι→ℕ) :
    (∏ i∈S,(a i+2*b i)) = ∑ k∈range (S.card+1),2^k*layer S a b k := by
  simp_rw [add_comm (a _) (2*b _)]
  rw [prod_add,sum_powerset]
  apply sum_congr rfl
  intro k _
  rw [layer,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [←pow_card_mul_prod,(mem_powersetCard.mp hT).2]
  ring

private theorem initial {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι→ℕ) :
    layer S a b 0=∏ i∈S,a i := by simp [layer]

private theorem single {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι→ℕ) :
    layer S a b 1=∑ i∈S,b i*∏ j∈S.erase i,a j := by
  simp [layer,powersetCard_one,sdiff_singleton_eq_erase]

private theorem three_terms {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ι→ℕ) :
    ∃ t : ℕ, (∏ i∈S,(a i+2*b i)) = (∏ i∈S,a i)+
      2*(∑ i∈S,b i*∏ j∈S.erase i,a j)+4*layer S a b 2+8*t := by
  let f := fun k => 2^k * layer S a b k
  have extra : (∑ k∈range (S.card+1), f k) = ∑ k∈range (3+(S.card+1)), f k := by
    apply sum_subset (range_mono (by omega : S.card+1≤3+(S.card+1)))
    intro k _ outside
    have high : S.card<k := by simpa [mem_range] using outside
    simp only [f,layer,powersetCard_eq_empty.mpr high,sum_empty,mul_zero]
  have front : (∑ k∈range 3,f k) = (∏ i∈S,a i)+
      2*(∑ i∈S,b i*∏ j∈S.erase i,a j)+4*layer S a b 2 := by
    simp only [sum_range_succ,sum_range_zero,zero_add,f,pow_zero,one_mul,pow_one,initial,single]
    ring
  have tail : (∑ k∈range (S.card+1),f (3+k)) =
      8*∑ k∈range (S.card+1),2^k*layer S a b (3+k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [f,pow_add]
    ring
  refine ⟨∑ k∈range (S.card+1),2^k*layer S a b (3+k),?_⟩
  rw [total,extra,sum_range_add,front,tail]

/-- The second layer is over distinct unordered primes, so it keeps one
copy of a split pair when both individual contributions vanish. -/
noncomputable def pairSupport (n : ℕ) : ℕ :=
  layer n.primeFactors (fun p => gate p (n.factorization p))
    (fun p => coefficient p (n.factorization p)) 2

/-- On each positive boundary the integer surplus over the first-order
expression is nonnegative and even. The next bit is its pair contribution. -/
theorem boundary (jacobi : JacobiTwoSquares) {n : ℕ} (pos : 0<n) :
    ∃ t : ℕ, (wedge n).card = (wedge (n-1)).card + shellSupport n
      + 2*pairSupport n + 4*t := by
  let S := n.primeFactors
  let a := fun p => gate p (n.factorization p)
  let b := fun p => coefficient p (n.factorization p)
  obtain ⟨t,expansion⟩ := three_terms S a b
  have tiny : (∏ p∈S,a p)≤1 :=
    PrimeFactors.WedgeParitySupport.gate_product_le _ _ (by intro p _; simp [a,gate]; split <;> omega)
  have half := shell_half jacobi pos
  rw [character_product pos] at half
  have exactProduct : (∏ p∈n.primeFactors,localCount p (n.factorization p)) =
      ∏ p∈S,(a p+2*b p) := prod_congr rfl fun p _ =>
        PrimeFactors.WedgeParitySupport.local_expand p _
  rw [exactProduct,expansion] at half
  change _ = (((∏ p∈S,a p)+2*shellSupport n+4*pairSupport n+8*t:ℕ):ℤ)/2 at half
  exact ⟨t,by omega⟩

/-- The surplus in the summed first-order formula is monotone. Its value
modulo four is twice the parity of a two-prime prefix. -/
theorem prefix_layers (jacobi : JacobiTwoSquares) (D : ℕ) :
    ∃ t : ℕ, (wedge D).card =
      (∑ n∈Icc 1 D,shellSupport n) + 2*(∑ n∈Icc 1 D,pairSupport n)+4*t := by
  induction D with
  | zero => exact ⟨0,by decide +kernel⟩
  | succ d ih =>
    obtain ⟨u,old⟩ := ih
    obtain ⟨v,step⟩ := boundary jacobi (Nat.zero_lt_succ d)
    change (wedge (d+1)).card = (wedge d).card + shellSupport (d+1)
      + 2*pairSupport (d+1) + 4*v at step
    simp only [sum_Icc_succ_top (by omega : 1≤d+1)]
    exact ⟨u+v,by omega⟩

end PrimeFactors.WedgeSecondOrder
