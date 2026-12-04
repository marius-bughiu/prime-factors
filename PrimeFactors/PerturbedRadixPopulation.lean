import PrimeFactors.RoundedRadixNeighborhoodPopulation
import PrimeFactors.RadixMidpointErrorPopulation

/-! Simultaneous perturbations of the raw radix root across both signs of
the discriminant, with the candidate middle coefficient in [0,S]. -/
namespace PrimeFactors.PerturbedRadixPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def Admits (J p q : ℕ) : Prop := ∃ k u : ℕ,
  let B := 2^k
  let n := p*q
  0<k ∧ 0<high B n ∧ u≤middle B n ∧
  u≤cross B n+J ∧ cross B n≤u+J ∧ (p∣high B n*B+u ∨ q∣high B n*B+u)

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) := eligible.filter fun z => Admits J z.1 z.2

theorem branches {J p q : ℕ} (hit : Admits J p q) :
    RoundedRadixNeighborhoodPopulation.Admits J p q ∨ RadixMidpointErrorPopulation.Admits p q J := by
  obtain ⟨k,u,kp,ap,inside,below,above,pq⟩ := hit
  let B := 2^k
  let n := p*q
  by_cases pos : 4*high B n*low B n≤(middle B n)^2
  · exact Or.inl ⟨k,u,kp,ap,pos,inside,above,pq⟩
  have neg := Nat.le_of_lt (lt_of_not_ge pos)
  have mid : cross (2^k) (p*q)=middle (2^k) (p*q)/2 := by
    change cross B n=middle B n/2
    simp only [cross,Nat.sub_eq_zero_of_le neg,Nat.sqrt_zero,Nat.add_zero]
  rw [mid] at below above
  refine Or.inr ⟨k,kp,ap,?_⟩
  rcases pq with h|h
  · exact Or.inl ⟨u,inside,below,above,h⟩
  · apply Or.inr
    unfold RadixMidpointErrorPopulation.Separates
    rw [Nat.mul_comm q p]
    exact ⟨u,inside,below,above,h⟩

attribute [local irreducible] hits RoundedRadixNeighborhoodPopulation.hits
  RadixMidpointErrorPopulation.hits eligible

theorem capacity {J : ℕ} (budget : J≤2^682) :
    (hits J).card≤2^1718+2^1537*(2*J+1) := by
  have sub : hits J ⊆ RoundedRadixNeighborhoodPopulation.hits J ∪ RadixMidpointErrorPopulation.hits J := by
    intro z hz
    rw [hits,mem_filter] at hz
    obtain ⟨el,h⟩ := hz
    rcases branches h with a|b
    · apply mem_union_left
      rw [RoundedRadixNeighborhoodPopulation.hits,mem_filter]
      exact ⟨el,a⟩
    · apply mem_union_right
      rw [RadixMidpointErrorPopulation.hits,mem_filter]
      exact ⟨el,b⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    (RoundedRadixNeighborhoodPopulation.capacity budget) (RadixMidpointErrorPopulation.capacity J)))

theorem fraction : 2^303*(hits (2^128)).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^303) (capacity
    (by decide +kernel : 2^128≤2^682)))).trans_lt
    ((by decide +kernel : 21000000*(2^303*(2^1718+2^1537*(2*2^128+1)))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.PerturbedRadixPopulation
