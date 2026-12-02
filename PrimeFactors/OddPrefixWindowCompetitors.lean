import PrimeFactors.OddPrefixThirdResonance
import PrimeFactors.OddGridHarmonicExceptions

/-! # Counting ordered ending pairs from a bounded list of frequency relations -/

namespace PrimeFactors.OddPrefixWindowCompetitors

open Finset OddPrefixShiftKernel ThirdGridFlatProfiles OddPrefixThirdResonance
open scoped Classical

private abbrev Form (F : Type*) := F×F×F

private def ordinary {F : Type*} [Ring F] (a b : F) : Fin 12 → Form F :=
  ![(1,0,0),(0,0,1),(1,a,0),(0,a,1),(1,b,0),(0,b,1),(1,0,1),(1,a+b,0),(0,a+b,1),
    (1,a,1),(1,b,1),(1,a+b,1)]

private def signed {F : Type*} [Ring F] (a b : F) : Fin 4 → Form F :=
  ![(1,a+b,1),(-1,a+b,-1),(1,a-b,-1),(-1,a-b,1)]

private def eval {F : Type*} [Ring F] (f : Form F) (x y : F) := f.1*x+f.2.1+f.2.2*y

private theorem ordinary_form {d : ℕ} (a b c e z : ZMod d) (mem : z∈subsetValues a b c e)
    (pa : z≠a) (pb : z≠b) (pab : z≠a+b) :
    ∃ i : Fin 12, eval (ordinary a b i) c e=z := by
  simp only [subsetValues,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact False.elim (pa h)
  · exact False.elim (pb h)
  · exact False.elim (pab h)
  · refine ⟨0,?_⟩; rw [h]; change 1*c+0+0*e=_; ring
  · refine ⟨1,?_⟩; rw [h]; change 0*c+0+1*e=_; ring
  · refine ⟨2,?_⟩; rw [h]; change 1*c+a+0*e=_; ring
  · refine ⟨3,?_⟩; rw [h]; change 0*c+a+1*e=_; ring
  · refine ⟨4,?_⟩; rw [h]; change 1*c+b+0*e=_; ring
  · refine ⟨5,?_⟩; rw [h]; change 0*c+b+1*e=_; ring
  · refine ⟨6,?_⟩; rw [h]; change 1*c+0+1*e=_; ring
  · refine ⟨7,?_⟩; rw [h]; change 1*c+(a+b)+0*e=_; ring
  · refine ⟨8,?_⟩; rw [h]; change 0*c+(a+b)+1*e=_; ring
  · refine ⟨9,?_⟩; rw [h]; change 1*c+a+1*e=_; ring
  · refine ⟨10,?_⟩; rw [h]; change 1*c+b+1*e=_; ring
  · refine ⟨11,?_⟩; rw [h]; change 1*c+(a+b)+1*e=_; ring

private theorem signed_form {d : ℕ} (a b c e z : ZMod d) (mem : z∈evenValues a b c e) :
    ∃ i : Fin 4, eval (signed a b i) c e=z := by
  simp only [evenValues,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h|h
  · refine ⟨0,?_⟩; rw [h]; change 1*c+(a+b)+1*e=_; ring
  · refine ⟨1,?_⟩; rw [h]; change (-1)*c+(a+b)+(-1)*e=_; ring
  · refine ⟨2,?_⟩; rw [h]; change 1*c+(a-b)+(-1)*e=_; ring
  · refine ⟨3,?_⟩; rw [h]; change (-1)*c+(a-b)+1*e=_; ring

/-- The first coordinate of each ordered compatible residue row. The second
coordinate is uniquely prescribed by the common unit product. -/
noncomputable def competitors {d : ℕ} [NeZero d] (J : ℕ) (a b : (ZMod d)ˣ) : Finset (ZMod d) :=
  univ.filter (fun x=>∃ c e : (ZMod d)ˣ, c.val=x ∧ c*e=a*b ∧
    ∀j : ℕ, 0<j → j≤J →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))

private theorem same_class {d : ℕ} [NeZero d] {J : ℕ} {a b c e : (ZMod d)ˣ} (prod : c*e=a*b)
    (read : ∀j : ℕ, 0<j → j≤J →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) :
    competitors J a b=competitors J c e := by
  ext x
  simp only [competitors,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨s,t,v,h,word⟩
    exact ⟨s,t,v,h.trans prod.symm,fun j jp jk=>(read j jp jk).symm.trans (word j jp jk)⟩
  · rintro ⟨s,t,v,h,word⟩
    exact ⟨s,t,v,h.trans prod,fun j jp jk=>(read j jp jk).trans (word j jp jk)⟩


/-- Necessary frequency relations when a pair of rows agrees through J.
A and B contain the allowed offsets of the subset sums and the even-sign sums. -/
def Resonates {d : ℕ} (J : ℕ) (A B : Finset (ZMod d)) := ∀a b c e : (ZMod d)ˣ,
  (∀j : ℕ, 0<j → j≤J →
    column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d)) →
  (∃x∈subsetValues a.val b.val c.val e.val, x∈A) ∨ ∃x∈evenValues a.val b.val c.val e.val, x∈B

/-- At each offset there are twelve ordinary coefficient choices involving
one of the unknowns and four even-sign choices. Each has at most two roots. -/
theorem generic {d J : ℕ} [Fact d.Prime] (A B : Finset (ZMod d))
    (res : Resonates J A B) (a b : (ZMod d)ˣ)
    (ga : a.val∉A) (gb : b.val∉A) (gab : a.val+b.val∉A) :
    (competitors J a b).card≤2*(12*A.card+4*B.card) := by
  let ab:=a.val*b.val
  let I:=(Fin 12 × ↥A) ⊕ (Fin 4 × ↥B)
  let forms : I → Form (ZMod d) := fun i=>match i with
    | .inl (j,z) => let f:=ordinary a.val b.val j; (f.1,f.2.1-z.val,f.2.2)
    | .inr (j,z) => let f:=signed a.val b.val j; (f.1,f.2.1-z.val,f.2.2)
  have valid (i : I) (_ : i∈univ) : (forms i).1≠0 ∨ (forms i).2.2≠0 := by
    rcases i with ⟨i,j⟩|⟨i,j⟩
    · fin_cases i <;> first | left; exact one_ne_zero | right; exact one_ne_zero
    · fin_cases i <;> first | left; exact one_ne_zero | left; exact neg_ne_zero.mpr one_ne_zero
  have cover (x) (hx : x∈competitors J a b) : x≠0 ∧
      ∃i∈(univ : Finset I), (forms i).1*x+(forms i).2.1+(forms i).2.2*(ab/x)=0 := by
    obtain ⟨c,e,rfl,prod,same⟩:=(mem_filter.mp hx).2
    have second : ab/c.val=e.val := (div_eq_iff c.ne_zero).mpr
      ((congrArg Units.val prod).symm.trans (mul_comm c.val e.val))
    refine ⟨c.ne_zero,?_⟩
    rw [second]
    rcases res a b c e same with ⟨z,hz,h⟩|⟨z,hz,h⟩
    · obtain ⟨i,eq⟩:=ordinary_form a.val b.val c.val e.val z hz (fun eq=>ga (eq ▸ h))
        (fun eq=>gb (eq ▸ h)) (fun eq=>gab (eq ▸ h))
      refine ⟨.inl (i,⟨z,h⟩),mem_univ _,?_⟩
      change (ordinary a.val b.val i).1*c.val+((ordinary a.val b.val i).2.1-z)+
        (ordinary a.val b.val i).2.2*e.val=0
      unfold eval at eq; linear_combination eq
    · obtain ⟨i,eq⟩:=signed_form a.val b.val c.val e.val z hz
      refine ⟨.inr (i,⟨z,h⟩),mem_univ _,?_⟩
      change (signed a.val b.val i).1*c.val+((signed a.val b.val i).2.1-z)+
        (signed a.val b.val i).2.2*e.val=0
      unfold eval at eq; linear_combination eq
  have bound:=OddGridHarmonicExceptions.linear_family univ (fun i=>(forms i).1) (fun i=>(forms i).2.1)
    (fun i=>(forms i).2.2) ab (mul_ne_zero a.ne_zero b.ne_zero) valid (competitors J a b) cover
  simpa only [Finset.card_univ,I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using bound

/-- If all rows in a fiber have an ending or an ending sum in A, they are
covered by at most 4|A| first endings. Otherwise use any generic row as
the fiber representative. -/
theorem all_rows {d J : ℕ} [Fact d.Prime] (A B : Finset (ZMod d))
    (res : Resonates J A B) (a b : (ZMod d)ˣ) :
    (competitors J a b).card≤2*(12*A.card+4*B.card) := by
  classical
  let r:=a.val*b.val
  have rn:=mul_ne_zero a.ne_zero b.ne_zero
  let F:=competitors J a b
  let S:=univ.filter (fun x : ZMod d=>x≠0 ∧ x+r/x∈A)
  have sumCap : S.card ≤ 2*A.card := by
    apply OddGridHarmonicExceptions.linear_family A (fun _=>1) (fun z=> -z) (fun _=>1) r rn
      (fun _ _=>Or.inl one_ne_zero)
    intro x h
    obtain ⟨nz,near⟩:=(mem_filter.mp h).2
    exact ⟨nz,x+r/x,near,by ring⟩
  let E:=(A∪A.image (fun z=>r/z))∪S
  by_cases sub : F⊆E
  · have total : F.card≤A.card+(A.image (fun z=>r/z)).card+S.card :=
      (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    have image:=card_image_le (s:=A) (f:=fun z=>r/z)
    change F.card≤_; omega
  · obtain ⟨x,yes,no⟩:=Finset.not_subset.mp sub
    obtain ⟨c,e,rfl,prod,read⟩:=(mem_filter.mp yes).2
    have other : r/c.val=e.val := (div_eq_iff c.ne_zero).mpr
      ((congrArg Units.val prod).symm.trans (mul_comm c.val e.val))
    have hideC : c.val∉A := fun h=>no (mem_union_left _ (mem_union_left _ h))
    have hideE : e.val∉A := by
      intro h; apply no
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨e.val,h,by rw [←other]; exact div_div_cancel₀ rn⟩))
    have hideSum : c.val+e.val∉A := by
      intro h; apply no
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,c.ne_zero,by rw [other]; exact h⟩)
    rw [same_class prod read]
    exact generic A B res c e hideC hideE hideSum

end PrimeFactors.OddPrefixWindowCompetitors
