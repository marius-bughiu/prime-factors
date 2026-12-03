import PrimeFactors.CubicSplitExactCount
import Mathlib.GroupTheory.Perm.Support

/-! Distinct, ordered unit roots in an arbitrary finite cyclic group:
the count for each of the six possible individual power permutations. -/
namespace PrimeFactors.CubicOrderedSplit

open Finset CubicSplitExactFixed CubicSplitExactOrbits CubicSplitPermutationCount CubicSplitExactCount
open scoped Classical
open private spec maps complete from PrimeFactors.CubicSplitPermutationCount
open private covers lane_card from PrimeFactors.CubicSplitExactCount
open private twice_iff from PrimeFactors.CubicSplitExactOrbits

abbrev Label := Equiv.Perm (Fin 3)
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {q : ℕ} {S : Finset G}

noncomputable def ordering (h : S∈split G q) : Fin 3 ≃ S :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,(spec h).1])

private noncomputable def permute (h : S∈split G q) : Equiv.Perm S :=
  Equiv.ofBijective (fun x : S=>⟨x.val^q,maps h x.property⟩) (by
    apply Finite.surjective_iff_bijective.mp
    intro x;have inside : x.val∈S.image (·^q) := by simpa only [(spec h).2.2] using x.property
    obtain ⟨y,hy,eq⟩:=mem_image.mp inside
    exact ⟨⟨y,hy⟩,Subtype.ext eq⟩)

private noncomputable def action (h : S∈split G q) : Label :=
  ((ordering h).trans (permute h)).trans (ordering h).symm

private theorem commutes (h : S∈split G q) (i : Fin 3) :
    ((ordering h (action h i)).val)=(ordering h i).val^q := by
  simp only [action,Equiv.trans_apply,Equiv.apply_symm_apply];rfl

noncomputable def choices (h : S∈split G q) (s : Label) :=
  univ.filter (fun e : Label=>∀i, (ordering h (e i)).val^q=(ordering h (e (s i))).val)

private theorem choice_iff (h : S∈split G q) (e s : Label) : e∈choices h s ↔ action h*e=e*s := by
  rw [choices,mem_filter];simp only [mem_univ,true_and]
  constructor
  · intro t;apply Equiv.ext;intro i
    exact (ordering h).injective (Subtype.ext ((commutes h _).trans (t i)))
  · intro eq i
    exact (commutes h _).symm.trans (congrArg (fun z : Label=>(ordering h (z i)).val) eq)

/-- Each ordered representation of a stationary distinct triple induces
exactly one permutation on its named positions. -/
theorem unique_label (h : S∈split G q) (e : Label) : ∃!s : Label,e∈choices h s := by
  let s:=e⁻¹*action h*e
  refine ⟨s,(choice_iff h e s).mpr (by simp [s,mul_assoc]),?_⟩
  intro t ht;have eq:=(choice_iff h e t).mp ht
  dsimp only [s];rw [mul_assoc,eq,←mul_assoc,inv_mul_cancel,one_mul]

/-- A six-element enumeration for evaluating the small symmetric-group
tables without repeatedly enumerating arbitrary equivalences of Fin 3. -/
private noncomputable def code : Fin 6→Label :=
  let a : Label:=Equiv.swap 0 1
  let b : Label:=Equiv.swap 1 2
  ![1,a,b,Equiv.swap 0 2,a*b,b*a]

private noncomputable def index : Fin 6 ≃ Label :=
  Equiv.ofBijective code ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
    by change ∀ ⦃i j : Fin 6⦄,code i=code j → i=j;decide +kernel,
    by simp [Label,Fintype.card_perm];rfl⟩)

private noncomputable def supportSize (i : Fin 6) : ℕ := if i=0 then 0 else if i.val<4 then 2 else 3

private theorem support_size : ∀ i : Fin 6,(index i).support.card=supportSize i := by
  change ∀i,(code i).support.card=_
  decide +kernel

private noncomputable def conjugators (r s : Label) := (univ.filter fun e : Label=>r*e=e*s).card
private def multiplicity (n : ℕ) := if n=0 then 6 else if n=2 then 2 else 3

private theorem table : ∀ r s : Label, conjugators r s=
    (if r.support.card=s.support.card then multiplicity s.support.card else 0) := by
  intro r s
  obtain ⟨u,rfl⟩:=index.surjective r
  obtain ⟨v,rfl⟩:=index.surjective s
  have eq : conjugators (index u) (index v)=
      (univ.filter fun i : Fin 6=>∀ t : Fin 3,code u (code i t)=code i (code v t)).card := by
    symm;apply card_bij (fun i _=>index i)
    · intro i hi;exact mem_filter.mpr ⟨mem_univ _,Equiv.ext (mem_filter.mp hi).2⟩
    · intro _ _ _ _ h;exact index.injective h
    · intro e he;obtain ⟨i,rfl⟩:=index.surjective e
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun t=>congrArg (fun z : Label=>z t) (mem_filter.mp he).2⟩,rfl⟩
  rw [eq,support_size,support_size]
  have small : ∀ x y : Fin 6,
      (univ.filter fun i : Fin 6=>∀ t : Fin 3,code x (code i t)=code i (code y t)).card =
        (if supportSize x=supportSize y then multiplicity (supportSize y) else 0) := by decide +kernel
  exact small u v

private theorem support (h : S∈split G q) (qp : 0<q) :
    (action h).support.card=(moved q S).card := by
  apply card_bij (fun i _=>(ordering h i).val)
  · intro i hi
    refine mem_sdiff.mpr ⟨(ordering h i).property,?_⟩
    intro fixed
    apply (Equiv.Perm.mem_support.mp hi)
    exact (ordering h).injective (Subtype.ext ((commutes h i).trans ((mem_fixed qp _).mp fixed)))
  · intro i _ j _ eq;exact (ordering h).injective (Subtype.ext eq)
  · intro x hx
    obtain ⟨mem,no⟩:=mem_sdiff.mp hx
    obtain ⟨i,eq⟩:=(ordering h).surjective ⟨x,mem⟩
    have val := congrArg Subtype.val eq
    refine ⟨i,Equiv.Perm.mem_support.mpr ?_,val⟩
    intro fix
    have f:=(commutes h i).symm;rw [fix,val] at f
    exact no ((mem_fixed qp x).mpr f)

private theorem fiber_size (h : S∈split G q) (s : Label) (qp : 0<q) :
    (choices h s).card=if (moved q S).card=s.support.card then multiplicity s.support.card else 0 := by
  have eq : choices h s=univ.filter (fun e : Label=>action h*e=e*s) := by
    ext e;rw [choice_iff h,mem_filter];simp only [mem_univ,true_and]
  rw [eq,←conjugators,table,support h qp]

/-- Count actual orderings, once per ordering of each distinct stationary set. -/
noncomputable def count (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (q : ℕ) (s : Label) :=
  ∑ S ∈ (split G q).attach,(choices S.property s).card

private theorem lane_count (s : Label) (qp : 0<q) :
    count G q s=(lane G q s.support.card).card*multiplicity s.support.card := by
  unfold count
  simp_rw [fiber_size _ _ qp]
  rw [Finset.sum_attach _ (fun S : Finset G => if (moved q S).card=s.support.card then multiplicity s.support.card else 0)]
  simp [lane,←Finset.sum_filter,multiplicity]

/-- The order on the supplied roots is equivalent to choosing a first and
a second unit; the third and its position are forced by the norm. -/
theorem first_two (h : S∈split G q) (e : Label) :
    let x := fun i : Fin 3=>(ordering h (e i)).val
    x 2=(x 0*x 1)⁻¹ := by
  let f:=e.trans (ordering h)
  let x:=fun i : Fin 3=>(f i).val
  have prod : ∏ i : Fin 3,x i=1:=by
    have all := Fintype.prod_equiv f x (fun y:S=>y.val) (fun _=>rfl)
    rw [all];exact (Finset.prod_coe_sort S (fun x : G=>x)).trans (spec h).2.1
  change x 2=(x 0*x 1)⁻¹
  rw [Fin.prod_univ_three] at prod
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_assoc,mul_left_comm,mul_comm] using prod)

noncomputable def pair (h : S∈split G q) (e : Label) : G×G :=
  ((ordering h (e 0)).val,(ordering h (e 1)).val)

private theorem pair_injective (h : S∈split G q) : Function.Injective (pair h) := by
  have two : ∀ a b : Label,a 0=b 0 → a 1=b 1 → a=b:=by decide +kernel
  intro a b eq
  exact two _ _ ((ordering h).injective (Subtype.ext (congrArg Prod.fst eq)))
    ((ordering h).injective (Subtype.ext (congrArg Prod.snd eq)))

/-- Every distinct first-and-second draw inside the unordered set occurs
in exactly one of its six orderings. -/
theorem draws (h : S∈split G q) {x y : G} (hx : x∈S) (hy : y∈S) (ne : x≠y) :
    ∃! e : Label,pair h e=(x,y) := by
  obtain ⟨i,hi⟩:=(ordering h).surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩:=(ordering h).surjective ⟨y,hy⟩
  have ij : i≠j:=by intro eq;exact ne (congrArg Subtype.val (hi.symm.trans (eq ▸ hj)))
  have two : ∀ i j : Fin 3,i≠j → ∃e:Label,e 0=i ∧ e 1=j:=by decide +kernel
  obtain ⟨e,first,second⟩:=two i j ij
  have ok : pair h e=(x,y):=by simp [pair,first,second,hi,hj]
  exact ⟨e,ok,fun _ ht=>pair_injective h (ht.trans ok.symm)⟩

noncomputable def pairs (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (q : ℕ) (s : Label) :=
  (split G q).attach.biUnion (fun S=>(choices S.property s).image (pair S.property))

theorem pair_count (s : Label) : (pairs G q s).card=count G q s := by
  let sets := fun S : ↥(split G q)=>(choices S.property s).image (pair S.property)
  have dis : ((split G q).attach : Set ↥(split G q)).PairwiseDisjoint sets := by
    intro S _ T _ ne;apply disjoint_left.mpr
    intro z hz ht
    obtain ⟨e,_,F⟩:=mem_image.mp hz
    obtain ⟨v,_,H⟩:=mem_image.mp ht
    have shape (s : ↥(split G q)) (f : Label) (eq : pair s.property f=z) :
        s.val={z.1,z.2,(z.1*z.2)⁻¹} := by
      rw [←eq];apply complete (spec s.property).1 (spec s.property).2.1
      · intro same
        have impossible : (0:Fin 3)=1 := f.injective ((ordering s.property).injective (Subtype.ext same))
        exact (by decide : (0:Fin 3)≠1) impossible
      · exact (ordering s.property (f 0)).property
      · exact (ordering s.property (f 1)).property
    exact ne (Subtype.ext ((shape S e F).trans (shape T v H).symm))
  rw [pairs,card_biUnion dis,count]
  exact sum_congr rfl fun S _=>card_image_of_injective _ (pair_injective S.property)

def named (z : G×G) : Fin 3→G := ![z.1,z.2,(z.1*z.2)⁻¹]
def follows (q : ℕ) (s : Label) (z : G×G) := ∀ i,(named z i)^q=named z (s i)

omit [Fintype G] [DecidableEq G] in
/-- Each of the six comparisons is two scalar power equalities on the
chosen units. The third follows from product one before and after powering. -/
theorem two_comparisons (q : ℕ) (s : Label) (z : G×G) :
    follows q s z ↔ (named z 0)^q=named z (s 0) ∧ (named z 1)^q=named z (s 1) := by
  refine ⟨fun h=>⟨h 0,h 1⟩,?_⟩
  rintro ⟨a,b⟩
  have prod : ∏i : Fin 3,named z i=1:=by rw [Fin.prod_univ_three];exact mul_inv_cancel _
  have reindex : ∏ i : Fin 3,named z (s i)=1:=by rw [Equiv.prod_comp s,prod]
  rw [Fin.prod_univ_three] at prod reindex
  have po:=congrArg (fun x : G=>x^q) prod
  simp only [mul_pow,one_pow,a,b] at po
  intro i;fin_cases i
  · exact a
  · exact b
  · exact mul_left_cancel (po.trans reindex.symm)

private theorem ordered (h : S∈split G q) (e : Label) (i : Fin 3) :
    named (pair h e) i=(ordering h (e i)).val := by
  fin_cases i
  · rfl
  · rfl
  · exact (first_two h e).symm

/-- Literal coordinate comparison on two supplied units and their forced third. -/
theorem pair_iff {z : G×G} (s : Label) :
    z∈pairs G q s ↔ Function.Injective (named z) ∧ follows q s z := by
  constructor
  · intro hz
    obtain ⟨S,_,hh⟩:=mem_biUnion.mp hz
    obtain ⟨e,he,rfl⟩:=mem_image.mp hh
    refine ⟨fun i j eq=>?_,fun i=>?_⟩
    · simp only [ordered] at eq
      exact e.injective ((ordering S.property).injective (Subtype.ext eq))
    · rw [ordered,ordered];exact (mem_filter.mp he).2 i
  · rintro ⟨inj,test⟩
    let V:=univ.image (named z)
    have h : V∈split G q:=by
      refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
      · rw [show V=univ.image (named z) from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
      · rw [show V=univ.image (named z) from rfl,prod_image (fun _ _ _ _ eq=>inj eq),Fin.prod_univ_three]
        change (z.1*z.2)*(z.1*z.2)⁻¹=1
        exact mul_inv_cancel _
      · ext u;simp only [V,mem_image,mem_univ,true_and]
        constructor
        · rintro ⟨v,⟨i,rfl⟩,rfl⟩;exact ⟨s i,(test i).symm⟩
        · rintro ⟨i,rfl⟩;exact ⟨_,⟨s.symm i,rfl⟩,by simpa using test (s.symm i)⟩
    have xin : z.1∈V:=mem_image.mpr ⟨0,mem_univ _,rfl⟩
    have yin : z.2∈V:=mem_image.mpr ⟨1,mem_univ _,rfl⟩
    have xy : z.1≠z.2:=fun eq=>(by decide : (0:Fin 3)≠1) (inj (show named z 0=named z 1 from eq))
    obtain ⟨e,coord,_⟩:=draws h xin yin xy
    refine mem_biUnion.mpr ⟨⟨V,h⟩,mem_attach _ _,mem_image.mpr ⟨e,?_,coord⟩⟩
    apply mem_filter.mpr;refine ⟨mem_univ _,?_⟩
    intro i;rw [←ordered,←ordered,coord];exact test i

theorem label_disjoint {s t : Label} (ne : s≠t) :
    Disjoint (pairs G q s) (pairs G q t) := by
  apply disjoint_left.mpr
  intro z hs ht
  obtain ⟨inj,a⟩:=(pair_iff _).mp hs
  obtain ⟨_,b⟩:=(pair_iff _).mp ht
  exact ne (Equiv.ext (fun i=>inj ((a i).symm.trans (b i))))

def idCount (m q : ℕ) :=
  let g:=(q-1).gcd m
  g^2+2*g.gcd 3-3*g

def swapCount (m q : ℕ) := (q^2-1).gcd m-(q-1).gcd m
def cycleCount (m q : ℕ) := (q^2+q+1).gcd m-((q-1).gcd m).gcd 3
noncomputable def predicted (m q : ℕ) (s : Label) :=
  if s.support.card=0 then idCount m q else if s.support.card=2 then swapCount m q else cycleCount m q

/-- Per individual permutation, including groups where no distinct triple exists. -/
theorem exact_count [IsCyclic G] (s : Label) (qp : 0<q) : count G q s=predicted (Fintype.card G) q s := by
  let m:=Fintype.card G;let g:=(q-1).gcd m
  have st:=stationary_count (G:=G) qp
  have all:=CubicSplitExactCount.exact_count (G:=G) qp
  have tot:=covers (G:=G) qp
  have zero : lane G q 0=stationary G q:=by
    ext t;simp only [lane,stationary,mem_filter,moved,card_eq_zero,sdiff_eq_empty_iff_subset]
  have two:=lane_card (G:=G) qp false
  change 2*(lane G q 2).card=(CubicMixedPermutationCount.kernel G (q^2-1)\fixed G q).card at two
  have sub : fixed G q⊆CubicMixedPermutationCount.kernel G (q^2-1):=by
    intro x hx;apply (twice_iff x qp).mp
    have f:=(mem_fixed qp x).mp hx;rw [f,f]
  have sdiff:=card_sdiff_add_card_eq_card sub
  rw [←two,fixed_card,kernel_card] at sdiff
  rw [lane_count s qp]
  have cases : ∀ s : Label,s.support.card=0 ∨ s.support.card=2 ∨ s.support.card=3 := by decide +kernel
  dsimp at st all
  rcases cases s with t|t|t
  · simp only [predicted,idCount,t,if_true,multiplicity,zero];omega
  · simp only [predicted,swapCount,t,if_true,multiplicity,show ¬(2:ℕ)=0 by decide,if_false];omega
  · simp only [predicted,cycleCount,t,multiplicity,show ¬(3:ℕ)=0 by decide,show ¬(3:ℕ)=2 by decide,if_false]
    omega

end PrimeFactors.CubicOrderedSplit
