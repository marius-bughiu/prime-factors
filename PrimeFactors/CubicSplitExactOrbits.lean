import PrimeFactors.CubicSplitExactFixed

/-! A moved root in a preserved norm-one triple determines the triple.
A two-cycle owns two such roots and a three-cycle owns three. -/
namespace PrimeFactors.CubicSplitExactOrbits

open Finset CubicSplitExactFixed CubicSplitPermutationCount CubicMixedPermutationCount
open scoped Classical
open private spec maps complete unique from PrimeFactors.CubicSplitPermutationCount
open private mem_kernel from PrimeFactors.CubicMixedPermutationCount

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

noncomputable def fiber (x : G) (q : ℕ) : Finset G := {x,x^q,third x (x^q)}
noncomputable def moved (q : ℕ) (S : Finset G) := S\fixed G q

private theorem next_mem {q : ℕ} {S : Finset G} (hs : S∈split G q) {x : G} (hx : x∈S)
    (diff : x≠x^q) : S=fiber x q := complete (spec hs).1 (spec hs).2.1 diff hx (maps hs hx)

omit [Fintype G] in
private theorem separate {x : G} {q : ℕ} (size : (fiber x q).card=3) :
    x≠x^q ∧ third x (x^q)≠x ∧ third x (x^q)≠x^q := by
  have two (a b : G) : ({a,b}:Finset G).card≤2:=card_le_two
  refine ⟨?_,?_,?_⟩ <;> intro eq <;> simp only [fiber] at size
  · have eqS : ({x,x^q,third x (x^q)}:Finset G)={x,third x (x^q)} := by
      ext w;simp only [mem_insert,mem_singleton];rw [←eq];tauto
    rw [eqS] at size;have h:=two x (third x (x^q));omega
  · have eqS : ({x,x^q,third x (x^q)}:Finset G)={x,x^q} := by
      ext w;simp only [mem_insert,mem_singleton];rw [eq];tauto
    rw [eqS] at size;have h:=two x (x^q);omega
  · have eqS : ({x,x^q,third x (x^q)}:Finset G)={x,x^q} := by
      ext w;simp only [mem_insert,mem_singleton];rw [eq];tauto
    rw [eqS] at size;have h:=two x (x^q);omega

omit [DecidableEq G] in
private theorem twice_iff (x : G) {q : ℕ} (qp : 0<q) :
    (x^q)^q=x ↔ x∈kernel G (q^2-1) := by
  rw [mem_kernel,←pow_mul,←sq]
  have eq : x^(q^2-1)*x=x^(q^2):=by rw [←pow_succ,Nat.sub_add_cancel (pow_pos qp _)]
  rw [←eq];exact mul_eq_right

omit [DecidableEq G] in
private theorem three_iff (x : G) (q : ℕ) :
    (x^q)^q=third x (x^q) ↔ x∈kernel G (q^2+q+1) := by
  rw [mem_kernel,third,eq_inv_iff_mul_eq_one,←pow_mul,←sq,pow_add,pow_add,pow_one]
  rw [show x^q^2*(x*x^q)=(x^q^2*x^q)*x by ac_rfl]

/-- At each moved root exactly one cycle has length two or three. The
cardinality counts every moved root in its entire triple. -/
theorem classify {q : ℕ} (qp : 0<q) {S : Finset G} (hs : S∈split G q)
    {x : G} (hx : x∈moved q S) :
    (x∈kernel G (q^2-1) ∧ (moved q S).card=2) ∨
    (x∈kernel G (q^2+q+1) ∧ (moved q S).card=3) := by
  obtain ⟨xs,nf⟩:=mem_sdiff.mp hx
  have xn : x^q≠x:=fun e=>nf ((mem_fixed qp x).mpr e)
  let y:=x^q; let z:=third x y
  have shape:=next_mem hs xs xn.symm
  have size : (fiber x q).card=3:=shape.symm ▸ (spec hs).1
  obtain ⟨xy,zx,zy⟩:=separate size
  have ys : y∈S:=maps hs xs
  have inj : (S:Set G).InjOn (·^q):=injOn_of_card_image_eq (congrArg card (spec hs).2.2)
  have yn : y^q≠y:=fun e=>xn (inj ys xs e)
  have ynf : y∉fixed G q:=fun h=>yn ((mem_fixed qp y).mp h)
  have next:=maps hs ys
  rw [shape] at next
  change y^q∈({x,y,z}:Finset G) at next
  simp only [mem_insert,mem_singleton] at next
  rcases next with ret|im|rot
  · have zn : z^q=z:=by
      change ((x*y)⁻¹)^q=(x*y)⁻¹
      rw [inv_pow,mul_pow,ret];simp [y,mul_comm]
    have exact_set : moved q S={x,y} := by
      ext w
      rw [moved,shape]
      change w∈({x,y,z}:Finset G)\fixed G q ↔ _
      simp only [mem_sdiff,mem_insert,mem_singleton]
      have zf:=(mem_fixed qp z).mpr zn
      constructor
      · rintro ⟨w1,w2⟩;rcases w1 with rfl|rfl|rfl <;> tauto
      · rintro (rfl|rfl) <;> tauto
    exact Or.inl ⟨(twice_iff x qp).mp ret,by rw [exact_set,card_pair xy]⟩
  · exact False.elim (yn im)
  · have zn : z^q=x:=by
      change ((x*y)⁻¹)^q=x
      rw [inv_pow,mul_pow,rot]
      change (y*(x*y)⁻¹)⁻¹=x
      simp [mul_comm,mul_left_comm,mul_assoc]
    have znf : z∉fixed G q:=fun h=>zx (((mem_fixed qp z).mp h).symm.trans zn)
    have exact_set : moved q S=S:=by
      apply sdiff_eq_self_of_disjoint
      apply disjoint_left.mpr
      intro w hw
      rw [shape] at hw
      change w∈({x,y,z}:Finset G) at hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    exact Or.inr ⟨(three_iff x q).mp rot,by rw [exact_set,(spec hs).1]⟩

private theorem filling {x : G} {q : ℕ} (xn : x≠x^q) (zx : third x (x^q)≠x)
    (zy : third x (x^q)≠x^q)
    (turn : ((x^q)^q=x ∧ (third x (x^q))^q=third x (x^q)) ∨
      ((x^q)^q=third x (x^q) ∧ (third x (x^q))^q=x)) :
    fiber x q∈split G q := by
  let y:=x^q;let z:=third x y
  have shape : fiber x q={x,y,z}:=rfl
  change x≠y at xn;change z≠x at zx;change z≠y at zy
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
  · simp [shape,xn,zx.symm,zy.symm]
  · simp [shape,xn,zx.symm,zy.symm]
    simp [z,third,←mul_assoc]
  · rcases turn with ⟨h,j⟩|⟨h,j⟩
    all_goals rw [shape,image_insert,image_insert,image_singleton];change ({y,y^q,z^q}:Finset G)=_
    all_goals change y^q=_ at h;change z^q=_ at j
    all_goals rw [h,j];ext w;simp only [mem_insert,mem_singleton];tauto

/-- Every nonfixed root in either indicated kernel supplies the asserted
triple, including when q is not a unit modulo the ambient group order. -/
theorem realize {x : G} {q : ℕ} (qp : 0<q) (nf : x∉fixed G q)
    (sector : x∈kernel G (q^2-1) ∨ x∈kernel G (q^2+q+1)) :
    fiber x q∈split G q := by
  have nx : x≠x^q:=fun e=>nf ((mem_fixed qp _).mpr e.symm)
  let y:=x^q; let z:=third x y
  have opp : z^q=(y*y^q)⁻¹:=by simp [z,third,inv_pow,mul_pow,y]
  rcases sector with two|three
  · have ret : y^q=x:=(twice_iff x qp).mpr two
    have zf : z^q=z:=by rw [opp,ret];simp [z,third,mul_comm]
    have zx : z≠x:=fun e=>nx (e.symm.trans (zf.symm.trans (congrArg (·^q) e)))
    have zy : z≠y:=by intro e;rw [e,ret] at zf;exact nx zf
    exact filling nx zx zy (Or.inl ⟨ret,zf⟩)
  · have rot : y^q=z:=(three_iff x q).mpr three
    have zr : z^q=x:=by rw [opp,rot];simp [z,third,mul_comm,mul_left_comm,mul_assoc]
    have zx : z≠x:=by intro e;have w : z^q=x^q:=congrArg (·^q) e;rw [zr] at w;exact nx w
    have zy : z≠y:=by intro e;have w : z^q=y^q:=congrArg (·^q) e;rw [zr,rot] at w;exact zx w.symm
    exact filling nx zx zy (Or.inr ⟨rot,zr⟩)

end PrimeFactors.CubicSplitExactOrbits
