import PrimeFactors.CubicPowerCollision
import PrimeFactors.CubicPowerPermutationProduct

/-! CRT factorization of the exact ordered-pair count, with diagonal inputs removed. -/
namespace PrimeFactors.CubicPowerCollisionCRT

open Finset CubicPowerCollision CubicIrreducibleFamily CubicPowerPermutation CubicCoefficientSampling
open scoped Classical

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

noncomputable def agreeing (f : A → B) : Finset (A × A) := univ.filter (fun z => f z.1=f z.2)

omit [Fintype B] in
private theorem add_diagonal (f : A → B) :
    (agreeing f).card = (different f).card + Fintype.card A := by
  have eq : agreeing f = different f ∪ univ.diag := by
    ext ⟨x,y⟩
    simp only [agreeing,mem_union,mem_different,mem_filter,mem_univ,true_and,mem_diag]
    by_cases h : x=y <;> simp [h]
  have dis : Disjoint (different f) univ.diag := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ hx hd
    exact (mem_different.mp hx).1 (mem_diag.mp hd).2
  rw [eq,card_union_of_disjoint dis,diag_card,card_univ]

/-- Product of both inclusive second moments, valid even when neither component is a permutation. -/
theorem product_count (e : C ≃ A×B) (F : C→C) (L : A→A) (R : B→B)
    (link : ∀c,e (F c)=Prod.map L R (e c)) :
    (different F).card + Fintype.card C =
      ((different L).card + Fintype.card A)*((different R).card + Fintype.card B) := by
  let split : C×C ≃ (A×A)×(B×B) := (e.prodCongr e).trans (Equiv.prodProdProdComm ..)
  have both (z : C×C) : z∈agreeing F ↔ split z∈agreeing L ×ˢ agreeing R := by
    rcases z with ⟨x,y⟩
    simp only [agreeing,mem_product,mem_filter,mem_univ,true_and]
    change F x=F y ↔ L (e x).1=L (e y).1 ∧ R (e x).2=R (e y).2
    rw [←e.injective.eq_iff,link,link,Prod.ext_iff]
    rfl
  have mapped : (agreeing F).map split.toEmbedding=agreeing L ×ˢ agreeing R := by
    ext z
    constructor
    · rintro h
      obtain ⟨c,hc,rfl⟩:=mem_map.mp h
      exact (both _).mp hc
    · intro hz
      exact mem_map.mpr ⟨split.symm z,(both _).mpr (by simpa using hz),split.apply_symm_apply _⟩
  rw [←add_diagonal,←add_diagonal,←add_diagonal,←card_product,←mapped,card_map]

/-- The intrinsic cost of agreeing in a single CRT projection, including both
coefficients of that projection. The original inputs must be different. -/
theorem projection_count (e : C ≃ A×B) (a : A) :
    (different (fun z : C => (e z).2)).card =
      Fintype.card A * (Fintype.card A-1) * Fintype.card B := by
  let F (z : C) := e.symm (a,(e z).2)
  have link (z : C) : e (F z)=Prod.map (fun _ : A => a) id (e z):=e.apply_symm_apply _
  have eq:=product_count e F _ _ link
  have Csize : Fintype.card C=Fintype.card A*Fintype.card B := by rw [Fintype.card_congr e,Fintype.card_prod]
  have Fsame : different F=different (fun z : C=>(e z).2) := by
    ext ⟨x,y⟩
    simp only [mem_different,F,Equiv.apply_eq_iff_eq,Prod.mk.injEq,true_and]
  have allpairs : different (fun _ : A=>a)=univ.offDiag := by
    ext ⟨x,y⟩;simp [mem_different]
  rw [Fsame,Csize,inj_zero id Function.injective_id,zero_add,allpairs,offDiag_card,card_univ,add_mul] at eq
  have h:=Nat.add_right_cancel eq
  simpa only [Nat.mul_sub,Nat.mul_one] using h

theorem crt_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) :
    (different (coefficientMap (n:=p*q) (p*q))).card + (p*q)^2 =
      ((different (powerRow (p:=p) q)).card + p^2)*((different (powerRow (p:=q) p)).card + q^2) := by
  simpa only [Fintype.card_prod,ZMod.card,←sq] using
    product_count (rowCRT co) _ _ _ (crt co)

theorem one_exception {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 3<q) (qm : q∣M p) (co : q.Coprime (p^2-1))
    (inj : Function.Injective (powerRow (p:=q) p)) :
    (different (coefficientMap (n:=p*q) (p*q))).card =
      (((M p/q-CubicIrreducibleFamilyCount.baseSize p)/3) * ((q-(q+2)/3)*(q-1)) +
        ((M p-M p/q)/3)*((q+2)/3))*q^2 := by
  have h:=crt_count cop
  rw [inj_zero _ inj,zero_add,add_mul,mul_pow,local_exact Fact.out large qm co] at h
  omega

end PrimeFactors.CubicPowerCollisionCRT
