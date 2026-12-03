import PrimeFactors.CubicStationaryTransposition
import PrimeFactors.CubicReciprocalPopulation

/-! CRT count of squarefree stationary rows on which the product-power
action transposes a pair on just one side of the product. -/
namespace PrimeFactors.CubicStationaryTranspositionCRT

open Finset CubicFixedSpectra CubicStationaryTransposition CubicStationaryTranspositionSeeds
open CubicIrreducibleFamily CubicCoefficientPopulation CubicCoefficientSampling
open CubicReciprocalPopulation
open private mem_sample from PrimeFactors.CubicReciprocalPopulation
open scoped Classical

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem reciprocity : (rows p q).card=(rows q p).card := by
  have a:=twice_count (p:=p) (Fact.out : q.Prime).one_lt
  have b:=twice_count (p:=q) (Fact.out : p.Prime).one_lt
  rw [show common q p=common p q from Nat.gcd_comm ..] at b
  omega

/-- Different local cycle parity, among actual regular fixed-point rows
of the product-index two-coefficient map. -/
noncomputable def mismatch (co : p.Coprime q) : Finset (Row (p*q)) :=
  ((sample co (pool true p) (pool true q)) ∩ tested (p*q)).filter (fun u=>
    ¬ (Transposes (p*q) (spectrum (rowCRT co u).1) ↔ Transposes (p*q) (spectrum (rowCRT co u).2)))

theorem count (co : p.Coprime q) :
    (mismatch co).card = 2*(rows p q).card*((localRows p q true).card-(rows p q).card) := by
  let L:=localRows p q true
  let R:=localRows q p true
  let A:=rows p q
  let B:=rows q p
  have subA : A⊆L:=filter_subset _ _
  have subB : B⊆R:=filter_subset _ _
  have part : mismatch co = sample co A (R\B) ∪ sample co (L\A) B := by
    ext u
    rw [mismatch,draws]
    simp only [A,B,L,R,mem_filter,rows,mem_union,mem_sdiff,mem_sample]
    rw [Nat.mul_comm q p]
    tauto
  have dis : Disjoint (sample co A (R\B)) (sample co (L\A) B) := by
    apply disjoint_left.mpr
    intro u l r
    exact (mem_sdiff.mp ((mem_sample ..).mp r).1).2 ((mem_sample ..).mp l).1
  have h : R.card=L.card:=(CubicRootTransport.reciprocity true).symm
  have t : B.card=A.card:=reciprocity.symm
  rw [part,card_union_of_disjoint dis,sample_card,sample_card,card_sdiff subB,card_sdiff subA,h,t]
  change A.card*(L.card-A.card)+(L.card-A.card)*A.card = 2*A.card*(L.card-A.card)
  ring

end PrimeFactors.CubicStationaryTranspositionCRT
