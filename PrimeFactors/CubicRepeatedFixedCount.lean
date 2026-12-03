import PrimeFactors.CubicReciprocalPopulation

/-! Exact number of singular rows among all local two-moment matches. -/
namespace PrimeFactors.CubicRepeatedFixedCount

open Finset CubicFixedSpectra CubicRegularCoefficientCount CubicMixedPermutationCount
open scoped Classical
open private PrimeFactors.CubicRegularCoefficientCount.bag PrimeFactors.CubicRegularCoefficientCount.square_unique
  PrimeFactors.CubicRegularCoefficientCount.not_regular_iff PrimeFactors.CubicRegularCoefficientCount.repeated_bag
  from PrimeFactors.CubicRegularCoefficientCount
open private PrimeFactors.CubicReciprocalPopulation.pool_iff from PrimeFactors.CubicReciprocalPopulation

variable {p q : ℕ} [Fact p.Prime]

/-- At every repeated cubic, fixing the sole repeated root suffices,
including the case where all three roots coincide. -/
theorem repeated_fixed (u : (ZMod p)ˣ) :
    Fixed q (spectrum (repeated u)) ↔ u^q=u := by
  let f:=algebraMap (ZMod p) (CubicIrreducibleFamily.Ext p)
  let a:=f (u:ZMod p)
  change Fixed q (PrimeFactors.CubicRegularCoefficientCount.bag (repeated u)) ↔ _
  rw [PrimeFactors.CubicRegularCoefficientCount.repeated_bag]
  change Fixed q (CubicRootPermutation.roots a a ((a*a)⁻¹)) ↔ _
  have reduced : a^q=a ↔ u^q=u := by
    change (f (u:ZMod p))^q=f (u:ZMod p) ↔ _
    rw [←map_pow,f.injective.eq_iff]
    exact ⟨fun h=>Units.ext h,fun h=>congrArg (fun x : (ZMod p)ˣ=>x.val) h⟩
  have eq : (CubicRootPermutation.roots a a ((a*a)⁻¹)).map (·^q) =
      CubicRootPermutation.roots (a^q) (a^q) (((a*a)⁻¹)^q) := by
    simp [CubicRootPermutation.roots]
  change _=_ ↔ _
  rw [eq]
  constructor
  · intro h;exact reduced.mp (PrimeFactors.CubicRegularCoefficientCount.square_unique h)
  · intro h;rw [inv_pow,mul_pow,reduced.mpr h]

/-- A cyclic kernel on the p−1 base units accounts for every singular
match, one per unit satisfying u^(q−1)=1. Primality of q is unnecessary. -/
theorem difference (qp : 0<q) :
    (localRows p q false).card=(localRows p q true).card+(p-1).gcd (q-1) := by
  classical
  let A:=localRows p q false;let B:=localRows p q true
  let S:=kernel (ZMod p)ˣ (q-1)
  have incl : B⊆A:=by
    intro r hr
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hr).2.1,by simp⟩
  have good (r : CubicIrreducibleFamily.Row p) : r∈regular p ↔ (spectrum r).Nodup:=by
    simpa [CubicCoefficientPopulation.pool] using PrimeFactors.CubicReciprocalPopulation.pool_iff true r
  have unit (u : (ZMod p)ˣ) : u∈S ↔ Fixed q (spectrum (repeated u)):=by
    rw [repeated_fixed]
    simp only [S,kernel,mem_filter,mem_univ,true_and]
    have eq : u^(q-1)*u=u^q:=by rw [←pow_succ,Nat.sub_add_cancel qp]
    rw [←eq];exact mul_eq_right.symm
  have equal : A\B=S.image repeated:=by
    ext r
    simp only [A,B,localRows,mem_sdiff,mem_filter,mem_univ,true_and,Bool.false_eq_true,
      false_implies,implies_true,and_true,forall_const,mem_image]
    constructor
    · rintro ⟨fix,neg⟩
      obtain ⟨u,ur⟩:=(PrimeFactors.CubicRegularCoefficientCount.not_regular_iff r).mp
        (fun hr=>neg ⟨fix,(good r).mp hr⟩)
      exact ⟨u,(unit u).mpr (ur ▸ fix),ur⟩
    · rintro ⟨u,hu,rfl⟩
      refine ⟨(unit u).mp hu,fun h=>?_⟩
      exact (PrimeFactors.CubicRegularCoefficientCount.not_regular_iff _).mpr ⟨u,rfl⟩ ((good _).mpr h.2)
  have c:=card_sdiff_add_card_eq_card incl
  rw [equal,card_image_of_injective _ repeated_injective] at c
  have s : S.card=(q-1).gcd (p-1):=by
    change (kernel (ZMod p)ˣ (q-1)).card=_
    rw [←ZMod.card_units p]
    exact @FrobeniusFixedCounts.cyclic_count (ZMod p)ˣ _ _ _ (Classical.decEq _) (q-1)
  rw [s,Nat.gcd_comm] at c
  change A.card=B.card+_
  omega

end PrimeFactors.CubicRepeatedFixedCount
