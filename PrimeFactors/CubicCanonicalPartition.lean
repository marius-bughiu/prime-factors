import PrimeFactors.CubicSplitCanonical
import PrimeFactors.CubicRepeatedFixedCount

/-! A disjoint partition of the observed squarefree coefficient rows into
split, mixed and irreducible cases at one prime. -/
namespace PrimeFactors.CubicCanonicalPartition

open Finset CubicIrreducibleFamily CubicPermutationTypeCoverage CubicDiscriminantGate
open CubicSplitCanonical CubicFixedSpectra CubicRegularCoefficientCount
open scoped Classical

open private pool_iff from PrimeFactors.CubicReciprocalPopulation
open private eval_mem base_free from PrimeFactors.CubicIrreducibleFamily
open private data from PrimeFactors.CubicPermutationTypeCoverage
open private descent frobBase from PrimeFactors.LucasNormExactCount
variable {p q : ℕ} [Fact p.Prime]

theorem local_eq : localRows p q true=regularRows p q := by
  ext r
  let S:=spectrum r
  have length : S.card=3 := by
    obtain ⟨a,b,c,h,_⟩:=CubicFixedSpectra.triple r
    simp [S,h,CubicRootPermutation.roots]
  change ((r∈localRows p q true) ↔ r∈regularRows p q)
  simp only [localRows,regularRows,mem_filter,mem_univ,true_and,forall_const]
  change (Fixed q S ∧ S.Nodup) ↔ (S.toFinset.card=3 ∧ S.toFinset.image (·^q)=S.toFinset)
  rw [←length,Multiset.toFinset_card_eq_card_iff_nodup,←Multiset.toFinset_map]
  constructor
  · intro ⟨fx,nd⟩;exact ⟨nd,congrArg Multiset.toFinset fx⟩
  · rintro ⟨nd,eq⟩
    have ndMap : (S.map (·^q)).Nodup:=by
      apply Multiset.toFinset_card_eq_card_iff_nodup.mp
      rw [eq,Multiset.card_map,Multiset.toFinset_card_of_nodup nd]
    have vals:=congrArg Finset.val eq
    change (S.map (·^q)).dedup=S.dedup at vals
    exact ⟨by simpa only [Multiset.dedup_eq_self.mpr nd,Multiset.dedup_eq_self.mpr ndMap] using vals,nd⟩

private theorem base_iff {r : Row p} (sz : (roots r).card=3) :
    (∀x∈roots r,x^p=x) ↔ FullySplit r := by
  let f:=algebraMap (ZMod p) (Ext p)
  constructor
  · intro all
    obtain ⟨x,y,z,xy,xz,yz,shape⟩:=card_eq_three.mp sz
    have xr : x∈roots r:=by rw [shape];simp
    have yr : y∈roots r:=by rw [shape];simp
    have zr : z∈roots r:=by rw [shape];simp
    obtain ⟨a,A⟩:=descent x (all _ xr)
    obtain ⟨b,B⟩:=descent y (all _ yr)
    obtain ⟨c,C⟩:=descent z (all _ zr)
    obtain ⟨R,T,U⟩:=data xy xz yz xr yr zr
    refine ⟨a,b,c,f.injective ?_,f.injective ?_,f.injective ?_⟩
    · simpa only [map_add,A,B,C,f] using R
    · simpa only [map_add,map_mul,A,B,C,f] using T
    · simpa only [map_mul,map_one,A,B,C,f] using U
  · rintro ⟨a,b,c,R,T,U⟩ x hx
    have m:=congrArg f U
    simp only [map_mul,map_one] at m
    have root:=(eval_mem _ _).mp hx
    rw [R,T] at root
    simp only [map_add,map_mul] at root
    have poly : (x-f a)*(x-f b)*(x-f c)=0 := by
      change x^3-(f a+f b+f c)*x^2+(f a*f b+f a*f c+f b*f c)*x-1=0 at root
      linear_combination root-m
    rcases mul_eq_zero.mp poly with ab|xc
    · rcases mul_eq_zero.mp ab with xa|xb <;> first | rw [sub_eq_zero.mp xa];exact frobBase _ | rw [sub_eq_zero.mp xb];exact frobBase _
    · rw [sub_eq_zero.mp xc];exact frobBase _

theorem partition (odd : p≠2) :
    (baseRows p q).card+((regularRows p q).filter Mixed).card+(matching p q).card=(localRows p q true).card := by
  classical
  let T:=regularRows p q;let A:=baseRows p q;let B:=T.filter Mixed;let C:=matching p q
  have aspec {r : Row p} : r∈A ↔ r∈T ∧ FullySplit r := by
    change (r∈baseRows p q) ↔ _
    rw [baseRows,mem_filter]
    exact and_congr_right (fun hr=>base_iff (mem_filter.mp hr).2.1)
  have bspec {r : Row p} : r∈B ↔ r∈T ∧ ¬IsSquare (disc r.1 r.2) := by
    rw [show B=T.filter Mixed from rfl,mem_filter,mixed_iff odd]
  have cspec {r : Row p} : r∈C ↔ r∈T ∧ r∈family p := by
    constructor
    · intro h
      have irr := (mem_filter.mp h).1
      exact ⟨mem_filter.mpr ⟨mem_univ _,three irr,(match_image_iff irr).mp h⟩,irr⟩
    · rintro ⟨ok,irr⟩;exact (match_image_iff irr).mpr (mem_filter.mp ok).2.2
  have not_split {r : Row p} (irr : r∈family p) : ¬FullySplit r := by
    intro split
    have all:=(base_iff (three irr)).mpr split
    obtain ⟨x,hx⟩:=card_pos.mp (by rw [three irr];decide)
    exact base_free irr hx (all x hx)
  have ab : Disjoint A B := by
    apply disjoint_left.mpr;intro r ha hb
    exact (bspec.mp hb).2 ((square_iff odd _).mpr (Or.inr (aspec.mp ha).2))
  have abc : Disjoint (A∪B) C := by
    apply disjoint_left.mpr;intro r h hc
    have irr:=(cspec.mp hc).2
    rcases mem_union.mp h with ha|hb
    · exact not_split irr (aspec.mp ha).2
    · exact (bspec.mp hb).2 (irreducible_square irr)
  have cover : A∪B∪C=T := by
    ext r;simp only [mem_union,aspec,bspec,cspec,square_iff odd];tauto
  have size:=congrArg card cover
  rw [card_union_of_disjoint abc,card_union_of_disjoint ab] at size
  rw [local_eq];exact size

end PrimeFactors.CubicCanonicalPartition
