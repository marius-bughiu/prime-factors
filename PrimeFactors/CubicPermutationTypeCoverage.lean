import PrimeFactors.CubicSplitPermutationCount
import PrimeFactors.CubicIrreducibleFamilyCount

/-! Partition canonical squarefree matching cubic coefficient pairs over
Fp using their roots in one algebraic closure. -/
namespace PrimeFactors.CubicPermutationTypeCoverage

open Finset CubicIrreducibleFamily
open private degree monic eval_mem frob_mem vieta from PrimeFactors.CubicIrreducibleFamily
open private descent frobBase from PrimeFactors.LucasNormExactCount
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

/-- The qth powers must permute all three distinct roots. -/
noncomputable def regularRows (p q : ℕ) [Fact p.Prime] := univ.filter fun r : Row p=>
  (roots r).card=3 ∧ (roots r).image (·^q)=roots r

private theorem nz {r : Row p} {x : Ext p} (h : x∈roots r) : x≠0 := by
  intro eq; have poly:=(eval_mem _ _).mp h;simp [eq] at poly

private theorem data {r : Row p} {x y z : Ext p} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (xr : x∈roots r) (yr : y∈roots r) (zr : z∈roots r) :
    algebraMap _ _ r.1=x+y+z ∧ algebraMap _ _ r.2=x*y+x*z+y*z ∧ x*y*z=1 :=
  vieta _ _ _ _ _ xy xz yz ((eval_mem _ _).mp xr) ((eval_mem _ _).mp yr) ((eval_mem _ _).mp zr)

private theorem norm {r : Row p} (three : (roots r).card=3) : (∏x∈roots r,x)=1 := by
  obtain ⟨x,y,z,xy,xz,yz,all⟩:=card_eq_three.mp three
  have vals:=data xy xz yz (by rw [all];simp : x∈roots r) (by rw [all];simp : y∈roots r) (by rw [all];simp : z∈roots r)
  rw [all];simp [xy,xz,yz,←mul_assoc,vals.2.2]

private theorem roots_unique {r s : Row p} (three : (roots r).card=3) (eq : roots r=roots s) : r=s := by
  obtain ⟨x,y,z,xy,xz,yz,all⟩:=card_eq_three.mp three
  have xr : x∈roots r:=by rw [all];simp
  have yr : y∈roots r:=by rw [all];simp
  have zr : z∈roots r:=by rw [all];simp
  have a:=data xy xz yz xr yr zr
  have b:=data xy xz yz (eq ▸ xr) (eq ▸ yr) (eq ▸ zr)
  exact Prod.ext ((algebraMap (ZMod p) (Ext p)).injective (a.1.trans b.1.symm))
    ((algebraMap (ZMod p) (Ext p)).injective (a.2.1.trans b.2.1.symm))

private noncomputable def embedBase (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ→*Ext p :=
  (algebraMap (ZMod p) (Ext p)).toMonoidHom.comp (Units.coeHom _)

private noncomputable def unitsAt (r : Row p) := univ.filter fun u : (ZMod p)ˣ=>embedBase p u∈roots r

private theorem split_map (r : Row p) (base : ∀u∈roots r,u^p=u) : (unitsAt r).image (embedBase p)=roots r := by
  ext x;constructor
  · rintro hx;obtain ⟨u,hu,rfl⟩:=mem_image.mp hx;exact (mem_filter.mp hu).2
  · intro hx
    obtain ⟨z,eq⟩:=descent x (base x hx)
    have zn : z≠0:=fun zero=>nz hx (by rw [←eq,zero,map_zero])
    let u:=Units.mk0 z zn
    have ex : embedBase p u=x:=eq
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,ex ▸ hx⟩,ex⟩

private theorem split_landing {q : ℕ} {r : Row p} (base : ∀x∈roots r,x^p=x) (ok : r∈regularRows p q) :
    unitsAt r∈CubicSplitPermutationCount.split (ZMod p)ˣ q := by
  obtain ⟨three,hit⟩:=(mem_filter.mp ok).2
  let f:=embedBase p
  have inj : Function.Injective f:=(algebraMap (ZMod p) (Ext p)).injective.comp (fun _ _ h=>Units.ext h)
  have eq:=split_map r base
  have cardEq:=congrArg card eq
  rw [card_image_of_injective _ inj,three] at cardEq
  have prod : (∏x∈unitsAt r,x)=1 := by
    apply inj
    rw [map_one,map_prod]
    have nr:=norm three
    rw [←eq,prod_image (fun _ _ _ _ h=>inj h)] at nr
    exact nr
  refine mem_filter.mpr ⟨mem_univ _,cardEq,prod,?_⟩
  apply image_injective inj
  change ((unitsAt r).image (·^q)).image f=(unitsAt r).image f
  have comp : ((unitsAt r).image (·^q)).image f=((unitsAt r).image f).image (·^q) := by
    simp only [image_image,Function.comp_def,map_pow]
  rw [comp];change ((unitsAt r).image (embedBase p)).image _=(unitsAt r).image (embedBase p)
  rwa [eq]

private theorem base_root {r : Row p} (outside : r∉family p) : ∃x∈roots r,x^p=x := by
  have irre : ¬Irreducible (poly r):=fun h=>outside (mem_filter.mpr ⟨mem_univ _,h⟩)
  have bad : (poly r).roots≠0:=fun h=>irre (((monic r).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [degree];decide) (by rw [degree])).mpr h)
  obtain ⟨t,tm⟩:=Multiset.exists_mem_of_ne_zero bad
  have z:=congrArg (algebraMap (ZMod p) (Ext p)) ((Polynomial.mem_roots (monic r).ne_zero).mp tm)
  refine ⟨_,(eval_mem r _).mpr ?_,frobBase t⟩
  simpa [poly,Polynomial.IsRoot] using z

/-- A shared non-base root determines both coefficients. Subtract the two
monic equations of constant term -1, then take Frobenius. -/
private theorem share {r s : Row p} {x : Ext p} (rx : x∈roots r) (sx : x∈roots s) (non : x^p≠x) : r=s := by
  let f:=algebraMap (ZMod p) (Ext p)
  have rr:=(eval_mem r x).mp rx
  have ss:=(eval_mem s x).mp sx
  have div : ((f r.1-f s.1)*x-(f r.2-f s.2))*x=0 := by dsimp [f];linear_combination ss-rr
  have eq:=sub_eq_zero.mp ((mul_eq_zero.mp div).resolve_right (nz rx))
  let F:=frobenius (Ext p) p
  have frob:=congrArg F eq
  simp only [map_mul,map_sub] at frob
  simp only [F,f,frobenius_def,frobBase] at frob
  have zero : (f r.1-f s.1)*(x^p-x)=0 := by dsimp [f] at *;linear_combination frob-eq
  have first:=sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr non))
  rw [first,sub_self,zero_mul,eq_comm] at eq
  exact Prod.ext (f.injective first) (f.injective (sub_eq_zero.mp eq))

private noncomputable def nonbase (r : Row p) := (roots r).filter fun x=>x^p≠x

private theorem conjugate {x : Ext p} (ne : x^p≠x) : (x^p)^p≠x^p := fun eq=>
  ne ((frobenius (Ext p) p).injective eq)

private theorem mixed_two {r : Row p} (h : ¬∀x∈roots r,x^p=x) : 2≤(nonbase r).card := by
  push_neg at h
  obtain ⟨x,rx,xn⟩:=h
  rw [←card_pair xn]
  apply card_le_card
  exact insert_subset (mem_filter.mpr ⟨frob_mem rx,conjugate xn⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨rx,xn⟩))

open private diff from PrimeFactors.CubicIrreducibleFamilyCount

private theorem landing {q : ℕ} (lt : p<q) {r : Row p} (ok : r∈regularRows p q) (nonirr : r∉family p)
    {u : Ext p} (hu : u∈nonbase r) :
    u∈Polynomial.nthRootsFinset (q-1) (1:Ext p)∪Polynomial.nthRootsFinset (q-p) (1:Ext p) := by
  obtain ⟨x,rx,base⟩:=base_root nonirr
  obtain ⟨ru,un⟩:=mem_filter.mp hu
  have rz:=frob_mem ru
  have zn:=conjugate un
  have ux : u≠x:=fun h=>un (h ▸ base)
  have zx : u^p≠x:=fun h=>zn (h ▸ base)
  obtain ⟨card,hit⟩:=(mem_filter.mp ok).2
  have all : roots r={x,u,u^p} := by
    symm;apply eq_of_subset_of_card_le
    · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro rx (And.intro ru rz)
    · rw [card];simp [Ne.symm ux,Ne.symm zx,Ne.symm un]
  have maps {v} (h : v∈roots r) : v^q∈roots r:=hit ▸ mem_image_of_mem (·^q) h
  have fq : (x^q)^p=x^q:=by rw [←pow_mul,Nat.mul_comm,pow_mul,base]
  have xs:=maps rx
  rw [all] at xs;simp only [mem_insert,mem_singleton] at xs
  have xfix : x^q=x:=xs.elim id fun h=>h.elim (fun e=>False.elim (un (e ▸ fq))) (fun e=>False.elim (zn (e ▸ fq)))
  have us:=maps ru
  rw [all] at us;simp only [mem_insert,mem_singleton] at us
  have inj := injOn_of_card_image_eq (congrArg Finset.card hit)
  have qp:=lt_trans (Fact.out : p.Prime).one_lt lt
  rw [mem_union,Polynomial.mem_nthRootsFinset (by omega : 0<q-1),Polynomial.mem_nthRootsFinset (by omega : 0<q-p)]
  rcases us with bad|self|swap
  · exact (ux (inj ru rx (bad.trans xfix.symm))).elim
  · exact Or.inl ((diff (nz ru) qp.le).mpr (by simpa using self))
  · exact Or.inr ((diff (nz ru) lt.le).mpr swap)

/-- Canonical coefficient pairs inject separately into the split and irreducible
populations. Every remaining row owns at least two distinct non-base points
in a union of roots of unity of total degree at most 2q-p-1. -/
theorem coverage {q : ℕ} (lt : p<q) :
    2*(regularRows p q).card ≤ 2*(CubicSplitPermutationCount.split (ZMod p)ˣ q).card+
      ((q-1)+(q-p))+2*(matching p q).card := by
  classical
  let T:=regularRows p q
  let S:=T.filter (fun r=>∀x∈roots r,x^p=x)
  let U:=T\S
  let A:=U.filter (·∈family p)
  let B:=U\A
  have sc : S.card≤(CubicSplitPermutationCount.split (ZMod p)ˣ q).card := by
    apply card_le_card_of_injOn unitsAt (fun r hr=>split_landing (mem_filter.mp hr).2 (mem_filter.mp hr).1)
    intro r hr s hs eq
    obtain ⟨reg,b1⟩:=mem_filter.mp hr
    obtain ⟨_,b2⟩:=mem_filter.mp hs
    apply roots_unique (mem_filter.mp reg).2.1
    rw [←split_map r b1,←split_map s b2,eq]
  have ac : A.card≤(matching p q).card := by
    apply card_le_card;intro r hr
    obtain ⟨us,irr⟩:=mem_filter.mp hr
    have hit:=(mem_filter.mp (mem_sdiff.mp us).1).2.2
    exact mem_filter.mpr ⟨irr,fun x hx=>hit ▸ mem_image_of_mem (·^q) hx⟩
  have info (r) (hr : r∈B) : r∈regularRows p q ∧ (¬∀x∈roots r,x^p=x) ∧ r∉family p := by
    obtain ⟨us,na⟩:=mem_sdiff.mp hr
    obtain ⟨tr,ns⟩:=mem_sdiff.mp us
    exact ⟨tr,fun h=>ns (mem_filter.mpr ⟨tr,h⟩),fun h=>na (mem_filter.mpr ⟨us,h⟩)⟩
  have dis : (B:Set (Row p)).PairwiseDisjoint nonbase := by
    intro r _ s _ ne;apply disjoint_left.mpr;intro x hr hs
    obtain ⟨rx,non⟩:=mem_filter.mp hr
    exact ne (share rx (mem_filter.mp hs).1 non)
  let pool:=Polynomial.nthRootsFinset (q-1) (1:Ext p)∪Polynomial.nthRootsFinset (q-p) (1:Ext p)
  have sub : B.biUnion nonbase⊆pool := by
    intro x hx;obtain ⟨r,hr,h⟩:=mem_biUnion.mp hx
    exact landing lt (info r hr).1 (info r hr).2.2 h
  have cap (e : ℕ) : (Polynomial.nthRootsFinset e (1:Ext p)).card≤e :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots ..)
  have bc:=(card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (cap _) (cap _)))
  rw [card_biUnion dis] at bc
  have bound:=sum_le_sum (s:=B) (fun r hr=>mixed_two (info r hr).2.1)
  rw [sum_const,Nat.nsmul_eq_mul] at bound
  have t:=card_sdiff_add_card_eq_card (filter_subset (fun r=>∀x∈roots r,x^p=x) T)
  have u:=card_sdiff_add_card_eq_card (filter_subset (·∈family p) U)
  change U.card+S.card=T.card at t;change B.card+A.card=U.card at u
  change 2*T.card≤_
  omega

end PrimeFactors.CubicPermutationTypeCoverage
