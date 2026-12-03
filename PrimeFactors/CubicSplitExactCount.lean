import PrimeFactors.CubicSplitExactOrbits

/-! Exact split cubic count from completely fixed roots, transpositions and
three-cycles of powering. The overlap correction disappears in the total. -/
namespace PrimeFactors.CubicSplitExactCount

open Finset CubicSplitExactFixed CubicSplitExactOrbits CubicSplitPermutationCount CubicMixedPermutationCount
open scoped Classical
open private twice_iff three_iff separate from PrimeFactors.CubicSplitExactOrbits
open private spec maps unique from PrimeFactors.CubicSplitPermutationCount
open private mem_kernel from PrimeFactors.CubicMixedPermutationCount
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

noncomputable def lane (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (q n : ℕ) :=
  (split G q).filter fun S=>(moved q S).card=n

private theorem exclusive {q : ℕ} (qp : 0<q) {x : G} (nf : x∉fixed G q) :
    ¬(x∈kernel G (q^2-1) ∧ x∈kernel G (q^2+q+1)) := by
  rintro ⟨two,three⟩
  have hs:=realize qp nf (Or.inl two)
  have size:=(spec hs).1
  have ne:=(separate size).2.1
  exact ne (((three_iff x q).mpr three).symm.trans ((twice_iff x qp).mpr two))

private theorem lane_card {q : ℕ} (qp : 0<q) (cycle : Bool) :
    let n:=if cycle then 3 else 2
    let e:=if cycle then q^2+q+1 else q^2-1
    n*(lane G q n).card=(kernel G e\fixed G q).card := by
  classical
  let n:=if cycle then 3 else 2
  let e:=if cycle then q^2+q+1 else q^2-1
  let B:=lane G q n
  have bh {S : Finset G} (h : S∈B) : S∈split G q ∧ (moved q S).card=n:=mem_filter.mp h
  have joined : B.biUnion (moved q)=kernel G e\fixed G q := by
    ext x;constructor
    · intro h
      obtain ⟨S,hs,hx⟩:=mem_biUnion.mp h
      obtain ⟨ok,sz⟩:=bh hs
      have tag:=classify qp ok hx
      refine mem_sdiff.mpr ⟨?_,(mem_sdiff.mp hx).2⟩
      cases cycle <;> simp only [e,n,if_false,if_true,Bool.false_eq_true] at sz ⊢
      all_goals rcases tag with h|h <;> first | exact h.1 | omega
    · intro h
      obtain ⟨hx,nf⟩:=mem_sdiff.mp h
      have any : x∈kernel G (q^2-1) ∨ x∈kernel G (q^2+q+1) := by
        cases cycle <;> simp only [e,if_false,if_true,Bool.false_eq_true] at hx <;> tauto
      have ok:=realize qp nf any
      have moved_x : x∈moved q (fiber x q):=mem_sdiff.mpr ⟨by simp [fiber],nf⟩
      have tag:=classify qp ok moved_x
      refine mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨ok,?_⟩,moved_x⟩
      have ex:=exclusive qp nf
      cases cycle <;> simp only [e,n,if_false,if_true,Bool.false_eq_true] at hx ⊢ <;> tauto
  have dis : (B:Set (Finset G)).PairwiseDisjoint (moved q) := by
    intro S hs T ht ne;apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨xs,nf⟩:=mem_sdiff.mp h1
    obtain ⟨xt,_⟩:=mem_sdiff.mp h2
    have neq : x≠x^q:=fun h=>nf ((mem_fixed qp x).mpr h.symm)
    exact ne (unique (bh hs).1 (bh ht).1 neq xs (maps (bh hs).1 xs) xt (maps (bh ht).1 xt))
  have count:=congrArg card joined
  rw [card_biUnion dis,sum_congr rfl fun S hs=>(bh hs).2,sum_const,Nat.nsmul_eq_mul] at count
  exact (Nat.mul_comm ..).trans count

private theorem covers {q : ℕ} (qp : 0<q) :
    (stationary G q).card+(lane G q 2).card+(lane G q 3).card=(split G q).card := by
  classical
  let all:=split G q
  let A:=stationary G q;let B:=lane G q 2;let C:=lane G q 3
  have aspec (S : Finset G) : S∈A ↔ S∈all ∧ (moved q S).card=0 := by
    simp only [A,stationary,mem_filter,card_eq_zero,moved,sdiff_eq_empty_iff_subset];rfl
  have bspec (S : Finset G) : S∈B ↔ S∈all ∧ (moved q S).card=2 := mem_filter
  have cspec (S : Finset G) : S∈C ↔ S∈all ∧ (moved q S).card=3 := mem_filter
  have union : A∪B∪C=all := by
    ext S;simp only [mem_union,aspec,bspec,cspec]
    constructor
    · tauto
    · intro ok
      by_cases empty : (moved q S).Nonempty
      · obtain ⟨x,hx⟩:=empty
        rcases classify qp ok hx with h|h <;> tauto
      · have zero:=(not_nonempty_iff_eq_empty.mp empty)
        simp [zero,ok]
  have dab : Disjoint A B:=disjoint_left.mpr (fun x ha hb=>by have a:=(aspec x).mp ha;have b:=(bspec x).mp hb;omega)
  have dabc : Disjoint (A∪B) C:=by
    apply disjoint_left.mpr;intro S h hc
    have c:=(cspec S).mp hc
    rcases mem_union.mp h with ha|hb
    · have a:=(aspec S).mp ha;omega
    · have b:=(bspec S).mp hb;omega
  have h:=congrArg card union
  rw [card_union_of_disjoint dabc,card_union_of_disjoint dab] at h
  exact h

/-- With g=gcd(m,q−1), h=gcd(m,q²−1) and j=gcd(m,q²+q+1), the
number of distinct preserved norm-one triples is (g²+3h+2j−6g)/6. -/
theorem exact_count [IsCyclic G] {q : ℕ} (qp : 0<q) :
    let m:=Fintype.card G
    let g:=(q-1).gcd m
    6*(split G q).card+6*g=g^2+3*((q^2-1).gcd m)+2*((q^2+q+1).gcd m) := by
  classical
  let K:=fixed G q;let H:=kernel G (q^2-1);let J:=kernel G (q^2+q+1)
  have kh : K⊆H := by
    intro x hx
    apply (twice_iff x qp).mp
    have f:=(mem_fixed qp x).mp hx
    rw [f,f]
  have jk : J∩K=K∩kernel G 3 := by
    ext x;simp only [J,K,mem_inter]
    by_cases h : x∈fixed G q
    · have f:=(mem_fixed qp x).mp h
      simp only [h,and_true,true_and,←three_iff,mem_kernel]
      rw [f,f]
      change x=(x*x)⁻¹ ↔ x^3=1
      rw [eq_inv_iff_mul_eq_one];simp [pow_succ,mul_assoc]
    · simp [h]
  let g:=(q-1).gcd (Fintype.card G)
  have k3 : (K∩kernel G 3).card=g.gcd 3 := by
    have eq : K∩kernel G 3=kernel G ((q-1).gcd 3) := by
      ext x;simp only [K,fixed,mem_inter,mem_kernel,←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
    rw [eq,kernel_card,Nat.gcd_assoc,Nat.gcd_comm 3 (Fintype.card G),←Nat.gcd_assoc]
  have two:=lane_card (G:=G) qp false
  have three:=lane_card (G:=G) qp true
  change 2*(lane G q 2).card=(H\K).card at two
  change 3*(lane G q 3).card=(J\K).card at three
  have hs:=card_sdiff_add_card_eq_card kh
  have js:=card_sdiff_add_card_inter J K
  rw [←two,show K.card=g from fixed_card q,show H.card=_ from kernel_card _] at hs
  rw [←three,jk,k3,show J.card=_ from kernel_card _] at js
  have ac:=stationary_count (G:=G) qp
  have total:=covers (G:=G) qp
  dsimp only at ac ⊢
  dsimp only [g] at hs js
  omega

end PrimeFactors.CubicSplitExactCount
