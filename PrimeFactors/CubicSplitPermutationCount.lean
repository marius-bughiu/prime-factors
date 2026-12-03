import PrimeFactors.CubicMixedPermutationCount

/-! Squarefree split cubic spectra preserved by a power map. Ordered pairs
of fixed roots and moved-root witnesses have disjoint ownership. -/
namespace PrimeFactors.CubicSplitPermutationCount

open Finset CubicMixedPermutationCount
open scoped Classical
open private mem_kernel from PrimeFactors.CubicMixedPermutationCount

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- Three distinct roots, product one, preserved as a set by the exponent. -/
noncomputable def split (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (q : ℕ) :=
  univ.filter fun S : Finset G=>S.card=3 ∧ (∏x∈S,x)=1 ∧ S.image (·^q)=S

private theorem spec {S : Finset G} {q : ℕ} (h : S∈split G q) :
    S.card=3 ∧ (∏x∈S,x)=1 ∧ S.image (·^q)=S := (mem_filter.mp h).2

omit [Fintype G] in
private theorem complete {S : Finset G} {x y : G} (three : S.card=3) (prod : (∏z∈S,z)=1)
    (xy : x≠y) (xm : x∈S) (ym : y∈S) : S={x,y,(x*y)⁻¹} := by
  have sub : {x,y}⊆S:=insert_subset xm (singleton_subset_iff.mpr ym)
  have size : (S\{x,y}).card=1:=by rw [card_sdiff sub,three,card_pair xy]
  obtain ⟨z,hz⟩:=card_eq_one.mp size
  have all := sdiff_union_of_subset sub
  have mul := prod_union (s₁:=S\{x,y}) (s₂:={x,y}) (f:=fun a:G=>a) sdiff_disjoint
  rw [all,prod,hz] at mul
  simp [xy] at mul
  have forced : z=(x*y)⁻¹:=eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using mul.symm)
  rw [hz,forced] at all
  rw [←all];ext a;simp [or_comm,or_left_comm]

private theorem maps {q : ℕ} {S : Finset G} (h : S∈split G q) {x : G} (hx : x∈S) : x^q∈S := by
  rw [←(spec h).2.2];exact mem_image_of_mem _ hx

private theorem unique {q : ℕ} {S T : Finset G} (hs : S∈split G q) (ht : T∈split G q)
    {x y : G} (xy : x≠y) (xs : x∈S) (ys : y∈S) (xt : x∈T) (yt : y∈T) : S=T :=
  (complete (spec hs).1 (spec hs).2.1 xy xs ys).trans (complete (spec ht).1 (spec ht).2.1 xy xt yt).symm

/-- Six ordered fixed pairs belong to each completely fixed triple. Every
other triple owns at least two moved elements and no two triples own the
same moved element. The bound holds in any finite cyclic group. -/
theorem bound [IsCyclic G] {q : ℕ} (qp : 0<q) :
    let g:=(q-1).gcd (Fintype.card G)
    6*(split G q).card≤g*g-g+3*(Fintype.card G-g) := by
  classical
  let K:=kernel G (q-1)
  have kc : K.card=(q-1).gcd (Fintype.card G) := by
    have eq : K=univ.filter (fun x : G=>x^(q-1)=1) := by ext x; exact mem_kernel.trans (by simp)
    rw [eq]; exact FrobeniusFixedCounts.cyclic_count G _
  have fixed (x : G) : x∈K ↔ x^q=x := by
    rw [show x∈K ↔ x^(q-1)=1 from mem_kernel]
    have eq : x^(q-1)*x=x^q:=by rw [←pow_succ,Nat.sub_add_cancel qp]
    rw [←eq];exact mul_eq_right.symm
  let A:=(split G q).filter (·⊆K)
  let B:=(split G q)\A
  have aok {S} (hs : S∈A) := (mem_filter.mp hs).1
  have bok {S} (hs : S∈B) := (mem_sdiff.mp hs).1
  have fixdis : (A:Set (Finset G)).PairwiseDisjoint offDiag := by
    intro S hs T ht ne;apply disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    obtain ⟨xs,ys,xy⟩:=mem_offDiag.mp h1
    obtain ⟨xt,yt,_⟩:=mem_offDiag.mp h2
    exact ne (unique (aok hs) (aok ht) xy xs ys xt yt)
  have take : A.biUnion offDiag⊆K.offDiag:=by
    intro z hz;obtain ⟨S,hs,sz⟩:=mem_biUnion.mp hz
    exact offDiag_mono (mem_filter.mp hs).2 sz
  have each (S) (hs : S∈A) : S.offDiag.card=6:=by rw [offDiag_card,(spec (aok hs)).1]
  have ac:=card_le_card take
  rw [card_biUnion fixdis,sum_congr rfl each,sum_const,Nat.nsmul_eq_mul,offDiag_card] at ac
  let moved (S : Finset G):=S\K
  have twomove (S) (hs : S∈B) : 2≤(moved S).card := by
    have ok:=bok hs
    obtain ⟨u,us,uk⟩:=not_subset.mp (show ¬S⊆K from fun w=>(mem_sdiff.mp hs).2 (mem_filter.mpr ⟨ok,w⟩))
    have us' := maps ok us
    have neq : u^q≠u:=fun h=>uk ((fixed u).mpr h)
    have inj : (S:Set G).InjOn (·^q):=injOn_of_card_image_eq (congrArg card (spec ok).2.2)
    have out : u^q∉K:=fun hin=>neq (inj us' us ((fixed _).mp hin))
    rw [←card_pair neq]
    apply card_le_card
    exact insert_subset (mem_sdiff.mpr ⟨us',out⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨us,uk⟩))
  have mvdis : (B:Set (Finset G)).PairwiseDisjoint moved := by
    intro S hs T ht ne;apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨xs,xn⟩:=mem_sdiff.mp h1
    obtain ⟨xt,_⟩:=mem_sdiff.mp h2
    have neq : x≠x^q:=fun h=>xn ((fixed x).mpr h.symm)
    exact ne (unique (bok hs) (bok ht) neq xs (maps (bok hs) xs) xt (maps (bok ht) xt))
  have sub : B.biUnion moved⊆univ\K:=by
    intro x hx;obtain ⟨S,_,xs⟩:=mem_biUnion.mp hx
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp xs).2⟩
  have bc:=card_le_card sub
  have lb:=sum_le_sum (s:=B) twomove
  rw [card_biUnion mvdis,card_sdiff (subset_univ _),card_univ] at bc
  rw [sum_const,Nat.nsmul_eq_mul] at lb
  have tot:=card_sdiff_add_card_eq_card (filter_subset (·⊆K) (split G q))
  change B.card+A.card=(split G q).card at tot
  dsimp only
  rw [←kc]
  omega

end PrimeFactors.CubicSplitPermutationCount
