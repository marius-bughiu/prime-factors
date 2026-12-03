import PrimeFactors.CubicHasseRandomCurvesPopulation
import PrimeFactors.SumResiduePrimePairs
import Mathlib.Data.Fintype.Pigeonhole

/-! Any fixed list of binary local tests leaves a full-size pair unseparated.
The three-state version also records bad reduction for arbitrary integral models. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurvesFixed
open Finset CubicHasseRandomCurves MixedPrefixSample
open scoped Classical
open private upper_data from PrimeFactors.FirstSumMenuPopulation
open private product_lower from PrimeFactors.MixedPrefixSample

set_option exponentiation.threshold 8192
attribute [local irreducible] upperPrimes

private theorem collision {m k : ℕ} (size : k^m<upperPrimes.card)
    (test : (p : ℕ) → p.Prime → Fin m → Fin k) :
    ∃ (p q : ℕ) (pp : p.Prime) (qp : q.Prime), p≠q ∧
      2^1023≤p ∧ p<2^1024 ∧ 2^1023≤q ∧ q<2^1024 ∧
      2^2047≤p*q ∧ p*q<2^2048 ∧ ∀ i, test p pp i=test q qp i := by
  let signature (r : ↑upperPrimes) := test r.val (upper_data r.property).2.2.2.1
  obtain ⟨p,q,diff,same⟩:=Fintype.exists_ne_map_eq_of_card_lt signature (by simpa using size)
  obtain ⟨_,pl,pu,pp,_,px⟩:=upper_data p.property
  obtain ⟨_,ql,qu,qp,_,qx⟩:=upper_data q.property
  have lower:=product_lower px qx
  have upper:=Nat.mul_lt_mul_of_lt_of_le pu qu.le (show 0<2*X by omega)
  refine ⟨p,q,pp,qp,fun e=>diff (Subtype.ext e),pl,pu,ql,qu,?_,?_,congrFun same⟩
  · convert lower using 1
  · convert upper using 1

noncomputable def coeff (p : ℕ) (pp : p.Prime) (r : ℤ×ℤ) : ZMod p :=
  letI : Fact p.Prime := ⟨pp⟩
  own ((p-1)/2) ((r.1:ZMod p),(r.2:ZMod p))

noncomputable def disc (p : ℕ) (pp : p.Prime) (r : ℤ×ℤ) : ZMod p :=
  letI : Fact p.Prime := ⟨pp⟩
  delta ((r.1:ZMod p),(r.2:ZMod p))

/-- The selected primes agree in every own-prime Hasse zero, whether or
not a particular model is smooth. On smooth models this is the content test. -/
theorem binary {m : ℕ} (models : Fin m→ℤ×ℤ) (small : m≤1011) :
    ∃ (p q : ℕ) (pp : p.Prime) (qp : q.Prime), p≠q ∧
      2^1023≤p ∧ p<2^1024 ∧ 2^1023≤q ∧ q<2^1024 ∧
      2^2047≤p*q ∧ p*q<2^2048 ∧ ∀ i, coeff p pp (models i)=0 ↔ coeff q qp (models i)=0 := by
  have cap:=Nat.pow_le_pow_right (by decide : 0<2) small
  have size:=SumResiduePrimePairs.supply
  obtain ⟨p,q,pp,qp,d,pl,pu,ql,qu,l,u,s⟩:=collision
    (show 2^m<upperPrimes.card by omega)
    (fun p pp i=>if coeff p pp (models i)=0 then (0:Fin 2) else 1)
  refine ⟨p,q,pp,qp,d,pl,pu,ql,qu,l,u,?_⟩
  intro i
  have e:=s i
  split_ifs at e <;> simp_all

private noncomputable def state (p : ℕ) (pp : p.Prime) (r : ℤ×ℤ) : Fin 3 :=
  if disc p pp r=0 then 0 else if coeff p pp r=0 then 1 else 2

/-- Bad reduction is a distinct state. On the missed product, every fixed
discriminant is either a unit or zero modulo the product, and good models
have the same Hasse-vanishing behavior at both primes. -/
theorem ternary {m : ℕ} (models : Fin m→ℤ×ℤ) (small : m≤638) :
    ∃ (p q : ℕ) (pp : p.Prime) (qp : q.Prime), p≠q ∧
      2^1023≤p ∧ p<2^1024 ∧ 2^1023≤q ∧ q<2^1024 ∧ 2^2047≤p*q ∧ p*q<2^2048 ∧
      ∀ i, (disc p pp (models i)=0 ↔ disc q qp (models i)=0) ∧
        (disc p pp (models i)≠0 → (coeff p pp (models i)=0 ↔ coeff q qp (models i)=0)) := by
  have cap:=Nat.pow_le_pow_right (by decide : 0<3) small
  have fit : 3^638<5*2^1009:=by decide +kernel
  have size:=SumResiduePrimePairs.supply
  obtain ⟨p,q,pp,qp,d,pl,pu,ql,qu,l,u,s⟩:=collision
    (show 3^m<upperPrimes.card by omega) (fun p pp i=>state p pp (models i))
  refine ⟨p,q,pp,qp,d,pl,pu,ql,qu,l,u,?_⟩
  intro i
  have e:=s i
  unfold state at e
  split_ifs at e <;> simp_all

end PrimeFactors.CubicHasseRandomCurvesFixed
