import PrimeFactors.ShortPrefixFifthBit

/-! # What randomized early stopping can guarantee before one ninth

An early query has a denominator coprime to three and an endpoint below
one ninth. The next early query may depend on every previous parity.
A leaf can either return a sum residue or request unrestricted further work. -/

namespace PrimeFactors.NinthPrefixAdaptiveLimit

open JacobiEighthParity Finset

structure Query where
  numerator : ℕ
  denominator : ℕ
  early : 9*numerator<denominator
  unit : Nat.Coprime 3 denominator

inductive Rule where
  | finish (guess : Option ℕ)
  | ask (query : Query) (even odd : Rule)

/-- Only the denominators along the all-even branch are needed. -/
noncomputable def Rule.denominators : Rule → Finset ℕ
  | .finish _ => ∅
  | .ask x e _ => insert x.denominator e.denominators

def Rule.evenAnswer : Rule → Option ℕ
  | .finish s => s
  | .ask _ e _ => e.evenAnswer

noncomputable def Rule.run (N : ℕ) : Rule → Option ℕ
  | .finish s => s
  | .ask x e o => if (characterSum N (x.numerator*N/x.denominator):ZMod 2)=0
    then e.run N else o.run N

private theorem permitted (r : Rule) (d : ℕ) (hit : d∈r.denominators) : Nat.Coprime 3 d := by
  induction r with
  | finish s => simp [Rule.denominators] at hit
  | ask x e o ih _ =>
    cases Finset.mem_insert.mp hit with
    | inl eq => exact eq ▸ x.unit
    | inr rest => exact ih rest

private theorem replay (r : Rule) (N : ℕ)
    (zero : ∀ d∈r.denominators,∀ j, 9*j<d → (characterSum N (j*N/d):ZMod 2)=0) :
    r.run N=r.evenAnswer := by
  induction r with
  | finish s => rfl
  | ask x e o ih _ =>
    have first := zero _ (mem_insert_self ..) _ x.early
    simp only [Rule.run,Rule.evenAnswer,first,↓reduceIte]
    exact ih (fun d h=>zero d (mem_insert_of_mem h))

/-- A common hard pair for every seed, even when the rule uses the known
low product bits in addition to the signed prefix parities. -/
theorem same_early_results {ι : Type*} [DecidableEq ι] (seeds : Finset ι) (k B : ℕ)
    (rules : ℕ → ι → Rule) : ∃ p q a b : ℕ,
    B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
    p*q≡9 [MOD 2^(k+5)] ∧ a*b≡9 [MOD 2^(k+5)] ∧ (p+q)%32=10 ∧ (a+b)%32=6 ∧
    ∀ i∈seeds, (rules ((p*q)%2^(k+5)) i).run (p*q)=(rules 9 i).evenAnswer ∧
               (rules ((a*b)%2^(k+5)) i).run (a*b)=(rules 9 i).evenAnswer := by
  let D:=seeds.biUnion fun i=>(rules 9 i).denominators
  have units d (hit : d∈D) : Nat.Coprime 3 d := by
    obtain ⟨i,_,h⟩:=mem_biUnion.mp hit
    exact permitted _ _ h
  obtain ⟨p,q,a,b,pa,pb,aa,ab,pp,qp,ap,bp,pc,ac,sp,sa,words⟩:=ShortPrefixFifthBit.short D units k B
  refine ⟨p,q,a,b,pa,pb,aa,ab,pp,qp,ap,bp,pc,ac,sp,sa,?_⟩
  have large : 9<2^(k+5) := by rw [pow_add]; have:=Nat.two_pow_pos k; omega
  rw [show p*q%2^(k+5)=9 from Eq.trans pc (Nat.mod_eq_of_lt large),
      show a*b%2^(k+5)=9 from Eq.trans ac (Nat.mod_eq_of_lt large)]
  intro i hi
  constructor
  · exact replay _ _ (fun d hd j h=>(words d (mem_biUnion.mpr ⟨i,hi,hd⟩) j h).1)
  · exact replay _ _ (fun d hd j h=>(words d (mem_biUnion.mpr ⟨i,hi,hd⟩) j h).2)

/-- A deferred decision may be finished by any further computation.
Across the two different answers, total correct weight is bounded by the
weight of all seeds plus the weight of seeds requesting further work. -/
theorem success_bound {ι : Type*} (seeds : Finset ι) (weight : ι → ℕ) (early : ι → Option ℕ)
    (finish₁ finish₂ : ι → ℕ) {x y : ℕ} (different : x≠y) :
    (∑ i∈seeds, if (early i).getD (finish₁ i)=x then weight i else 0) +
    (∑ i∈seeds, if (early i).getD (finish₂ i)=y then weight i else 0) ≤
    (∑ i∈seeds, weight i)+(∑ i∈seeds, if (early i).isNone then weight i else 0) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases h : early i with
  | none => simp only [Option.getD_none,Option.isNone_none,↓reduceIte]; split <;> split <;> omega
  | some z =>
    simp only [Option.getD_some,Option.isNone_some,Bool.false_eq_true,↓reduceIte,add_zero]
    split <;> split <;> omega

/-- If each of the two answers is recovered with probability at least
three quarters, at least half of the seed weight must leave the early phase. -/
theorem three_quarters {ι : Type*} (seeds : Finset ι) (weight : ι → ℕ) (early : ι → Option ℕ)
    (finish₁ finish₂ : ι → ℕ)
    (left : 3*(∑ i∈seeds,weight i) ≤ 4*(∑ i∈seeds,
      if (early i).getD (finish₁ i)=10 then weight i else 0))
    (right : 3*(∑ i∈seeds,weight i) ≤ 4*(∑ i∈seeds,
      if (early i).getD (finish₂ i)=26 then weight i else 0)) :
    (∑ i∈seeds,weight i) ≤ 2*(∑ i∈seeds, if (early i).isNone then weight i else 0) := by
  have bound:=success_bound seeds weight early finish₁ finish₂ (by decide : 10≠26)
  omega

end PrimeFactors.NinthPrefixAdaptiveLimit
