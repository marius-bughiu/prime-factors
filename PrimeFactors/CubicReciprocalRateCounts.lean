import PrimeFactors.CubicSplitExactFixed
import PrimeFactors.CubicRepeatedFixedCount

/-! A pointwise two-sided count for the native local cubic coefficient rows. -/
namespace PrimeFactors.CubicReciprocalRateCounts

open Finset CubicFixedSpectra CubicIrreducibleFamily CubicSplitExactFixed
open private PrimeFactors.CubicPermutationTypeCoverage.embedBase from PrimeFactors.CubicPermutationTypeCoverage
open private PrimeFactors.LucasNormExactCount.frobBase from PrimeFactors.LucasNormExactCount
open private PrimeFactors.CubicReciprocalPopulation.pool_iff from PrimeFactors.CubicReciprocalPopulation
open scoped Classical

variable {p q : ℕ} [Fact p.Prime]

private theorem represent {S : Finset (ZMod p)ˣ} (hs : S∈stationary (ZMod p)ˣ q) (qp : 0<q) :
    ∃ r∈localRows p q true, spectrum r=S.val.map (PrimeFactors.CubicPermutationTypeCoverage.embedBase p) := by
  let f:=PrimeFactors.CubicPermutationTypeCoverage.embedBase p
  have inj : Function.Injective f:=(algebraMap (ZMod p) (Ext p)).injective.comp (fun _ _ h=>Units.ext h)
  obtain ⟨split,sub⟩:=spec_stationary hs
  obtain ⟨size,norm,_⟩:=(mem_filter.mp split).2
  obtain ⟨u,v,w,uv,uw,vw,E⟩:=card_eq_three.mp size
  have shape : S.val.map f=CubicRootPermutation.roots (f u) (f v) (f w) := by
    rw [E,Finset.insert_val_of_not_mem (by simp [uv,uw]),Finset.insert_val_of_not_mem (by simp [vw])]
    simp [CubicRootPermutation.roots,add_assoc,Multiset.singleton_add]
  have C : f u*f v*f w=1 := by
    rw [E] at norm
    simp [uv,uw,vw,←mul_assoc] at norm
    rw [←map_mul,←map_mul,norm,map_one]
  have fixedBag (k : ℕ) (pointwise : ∀z∈S,(f z)^k=f z) : Fixed k (S.val.map f) := by
    unfold Fixed
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun z hz=>pointwise z hz
  have base : Fixed p (S.val.map f):=fixedBag p fun z _=>PrimeFactors.LucasNormExactCount.frobBase z.val
  obtain ⟨r,R⟩:=realize C (shape ▸ base)
  have spec : spectrum r=S.val.map f := R.trans shape.symm
  refine ⟨r,mem_filter.mpr ⟨mem_univ _,spec ▸ ?_,fun _=>spec ▸ ?_⟩,spec⟩
  · exact fixedBag q fun z hz=>by rw [←map_pow,(mem_fixed qp z).mp (sub hz)]
  · exact (Multiset.nodup_map_iff_of_injective inj).mpr S.nodup

/-- Each stationary three-point spectrum gives a different native squarefree row. -/
theorem stationary_subcount (qp : 0<q) :
    (stationary (ZMod p)ˣ q).card ≤ (localRows p q true).card := by
  let A:=stationary (ZMod p)ˣ q
  let F (S : Finset (ZMod p)ˣ) : Row p := if h:S∈A then (represent h qp).choose else (0,0)
  have spec (S : Finset (ZMod p)ˣ) (h : S∈A) :
      F S∈localRows p q true ∧ spectrum (F S)=S.val.map (PrimeFactors.CubicPermutationTypeCoverage.embedBase p) := by
    simpa only [F,dif_pos h] using (represent h qp).choose_spec
  apply card_le_card_of_injOn F
  · intro S h;exact (spec S h).1
  · intro S hs T ht e
    apply Finset.val_injective
    apply Multiset.map_injective (f:=PrimeFactors.CubicPermutationTypeCoverage.embedBase p)
      ((algebraMap (ZMod p) (Ext p)).injective.comp (fun _ _ h=>Units.ext h))
    exact (spec S hs).2.symm.trans ((congrArg spectrum e).trans (spec T ht).2)

/-- The leading contribution is g²/6 under both sampling conventions. -/
theorem bounds (lt : p<q) (b : Bool) :
    let g:=(p-1).gcd (q-1)
    g^2 ≤ 6*(localRows p q b).card+3*g ∧
    6*(localRows p q b).card ≤ g^2+3*p+12*q+6*g := by
  have qp : 0<q:=by omega
  have sub:=stationary_subcount (p:=p) qp
  have exactCount:=stationary_count (G:=(ZMod p)ˣ) qp
  simp only [ZMod.card_units,Nat.gcd_comm (q-1) (p-1)] at exactCount
  have upper:=CubicCoefficientPopulation.local_bound (p:=p) lt
  have inc : localRows p q true⊆CubicPermutationTypeCoverage.regularRows p q := by
    intro r hr
    obtain ⟨fixed,nodup⟩:=(mem_filter.mp hr).2
    have reg:=(PrimeFactors.CubicReciprocalPopulation.pool_iff true r).2 nodup
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp reg).2,?_⟩
    change (spectrum r).toFinset.image (·^q)=(spectrum r).toFinset
    rw [←Multiset.toFinset_map,fixed]
  have cap:=card_le_card inc
  have d:=CubicRepeatedFixedCount.difference (p:=p) qp
  dsimp only
  cases b <;> omega

end PrimeFactors.CubicReciprocalRateCounts
