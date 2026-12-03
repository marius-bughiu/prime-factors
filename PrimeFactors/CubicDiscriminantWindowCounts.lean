import PrimeFactors.CubicDiscriminantFiberThree

/-! Exact occupancy of paired affine tests at H sites in independent residue fields. -/
namespace PrimeFactors.CubicDiscriminantWindowCounts

open Finset
open scoped Classical
variable {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q] {H : ℕ}

abbrev Slot (H : ℕ) := Fin H×Bool

noncomputable def localSites {T : Type*} [DecidableEq T] (f : Slot H→T) (x : T) : Finset (Fin H) :=
  univ.filter fun i=>∃b,f (i,b)=x

noncomputable def sites (f : Slot H→P) (g : Slot H→Q) (z : P×Q) :=
  localSites f z.1∪localSites g z.2

noncomputable def bucket (f : Slot H→P) (g : Slot H→Q) (k : ℕ) :=
  univ.filter fun z=>(sites f g z).card=k

omit [Fintype P] in
private theorem landed (f : Slot H→P) (inj : Function.Injective f) (s : Slot H) :
    localSites f (f s)={s.1} := by
  ext i
  simp only [localSites,mem_filter,mem_univ,true_and,mem_singleton]
  constructor
  · rintro ⟨b,h⟩;exact congrArg Prod.fst (inj h)
  · rintro rfl;exact ⟨s.2,rfl⟩

omit [Fintype P] in
private theorem missed (f : Slot H→P) (x : P) (miss : ¬∃s, f s=x) : localSites f x=∅ := by
  apply eq_empty_iff_forall_not_mem.mpr
  intro i hi
  obtain ⟨b,h⟩:=(mem_filter.mp hi).2
  exact miss ⟨(i,b),h⟩

omit [Fintype P] in
private theorem at_most_one (f : Slot H→P) (inj : Function.Injective f) (x : P) :
    (localSites f x).card≤1 := by
  by_cases hit : ∃s,f s=x
  · obtain ⟨s,rfl⟩:=hit;rw [landed f inj,card_singleton]
  · rw [missed f x hit,card_empty];decide

omit [Fintype P] [Fintype Q] in
theorem cap (f : Slot H→P) (g : Slot H→Q) (fi : Function.Injective f) (gi : Function.Injective g)
    (z : P×Q) : (sites f g z).card≤2 :=
  (card_union_le ..).trans (Nat.add_le_add (at_most_one f fi z.1) (at_most_one g gi z.2))

private theorem zero_eq (f : Slot H→P) (g : Slot H→Q) :
    bucket f g 0=(univ.image f)ᶜ×ˢ(univ.image g)ᶜ := by
  ext z
  simp only [bucket,sites,mem_filter,mem_univ,true_and,card_eq_zero,union_eq_empty,mem_product,
    mem_compl,mem_image,localSites,filter_eq_empty_iff,not_exists]
  simp

private theorem slot_bound {T : Type*} [DecidableEq T] (h : Slot H→T) :
    (univ.image h).card≤2*H:=by
  simpa [Fintype.card_prod,Nat.mul_comm] using card_image_le (s:=univ) (f:=h)

/-- This lower bound on misses holds for every fixed schedule, allowing repeated
residues independently on the two sides. -/
theorem optimal (f : Slot H→P) (g : Slot H→Q) :
    (Fintype.card P-2*H)*(Fintype.card Q-2*H)≤(bucket f g 0).card := by
  rw [zero_eq,card_product,card_compl,card_compl]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left (slot_bound f) _) (Nat.sub_le_sub_left (slot_bound g) _)

theorem misses (f : Slot H→P) (g : Slot H→Q) (fi : Function.Injective f) (gi : Function.Injective g) :
    (bucket f g 0).card=(Fintype.card P-2*H)*(Fintype.card Q-2*H) := by
  rw [zero_eq,card_product,card_compl,card_compl,card_image_of_injective _ fi,card_image_of_injective _ gi]
  simp [Fintype.card_prod,Nat.mul_comm]

private theorem pairs_size : (univ.filter fun z : Slot H×Slot H=>z.1.1≠z.2.1).card=4*H*(H-1) := by
  let e:=Equiv.prodProdProdComm (Fin H) Bool (Fin H) Bool
  have E : (univ.filter fun z : Slot H×Slot H=>z.1.1≠z.2.1).map e.toEmbedding=
      (univ:Finset (Fin H)).offDiag×ˢ(univ:Finset (Bool×Bool)):=by
    ext z;rcases z with ⟨⟨i,j⟩,⟨b,c⟩⟩
    simp [e,mem_map_equiv,Equiv.prodProdProdComm]
  have C:=congrArg card E
  simp only [card_map,card_product,offDiag_card,card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool] at C
  rw [C,←Nat.mul_sub_one,Nat.mul_comm _ (2*2),←Nat.mul_assoc]

/-- Counting shifts carrying two different marked positions. Both local witnesses
are unique; the two choices of affine branch per prime give the factor four. -/
theorem doubles (f : Slot H→P) (g : Slot H→Q) (fi : Function.Injective f) (gi : Function.Injective g) :
    (bucket f g 2).card=4*H*(H-1) := by
  let D:=univ.filter fun z : Slot H×Slot H=>z.1.1≠z.2.1
  let F (z : Slot H×Slot H):=(f z.1,g z.2)
  have both (a b : Slot H) : sites f g (f a,g b)={a.1,b.1}:=by
    ext i;simp [sites,landed _ fi,landed _ gi]
  have E : bucket f g 2=D.image F:=by
    ext z;rcases z with ⟨x,y⟩
    constructor
    · intro h;have num:=(mem_filter.mp h).2
      by_cases left:∃a,f a=x
      · obtain ⟨a,rfl⟩:=left
        by_cases right:∃b,g b=y
        · obtain ⟨b,rfl⟩:=right
          rw [both] at num
          have ne : a.1≠b.1:=by intro eq;simp [eq] at num
          exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,ne⟩,rfl⟩
        · simp only [sites,landed _ fi,missed _ _ right,union_empty,card_singleton] at num
          omega
      · simp only [sites,missed _ _ left,empty_union] at num
        have small:=at_most_one g gi y
        omega
    · rintro h
      obtain ⟨⟨a,b⟩,hab,e⟩:=mem_image.mp h
      rw [←e]
      exact mem_filter.mpr ⟨mem_univ _,(congrArg card (both a b)).trans (card_pair (mem_filter.mp hab).2)⟩
  have inj : Function.Injective F:=by
    intro x y e;exact Prod.ext (fi (congrArg Prod.fst e)) (gi (congrArg Prod.snd e))
  rw [E,card_image_of_injective _ inj]
  exact pairs_size

end PrimeFactors.CubicDiscriminantWindowCounts
