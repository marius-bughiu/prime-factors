import PrimeFactors.SumResiduePrimePairs
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Character sums and distinct pairs sharing a residue

A finite set of units may have any distribution among the residue classes.
Its ordered collision count includes the diagonal and both orders of each
distinct pair. Orthogonality identifies the excess over the uniform baseline
with the sum of the squared nonprincipal character readings.
-/

namespace PrimeFactors.PrimePairCollisionSpectrum

open Finset SumResiduePrimePairs
open private PrimeFactors.SumResiduePrimePairs.member from PrimeFactors.SumResiduePrimePairs
open scoped Classical ComplexConjugate

/-- Both orientations of each hit, together with every diagonal pair. -/
noncomputable def orderedCount (P : Finset ℕ) (m : ℕ) : ℕ := 2*(hits P m).card + P.card

/-- Prime sums are a special case of this character sum over the sample. -/
noncomputable def twist {m : ℕ} (P : Finset ℕ) (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ p ∈ P, χ p

theorem ordered_card (P : Finset ℕ) (m : ℕ) :
    ((P ×ˢ P).filter (fun z => z.1%m=z.2%m)).card = orderedCount P m := by
  let L := hits P m
  let R := L.image Prod.swap
  have inL (p q : ℕ) : (p,q)∈L ↔ p∈P ∧ q∈P ∧ p<q ∧ p%m=q%m := PrimeFactors.SumResiduePrimePairs.member
  have inR (p q : ℕ) : (p,q)∈R ↔ (q,p)∈L := by
    constructor
    · rintro h
      obtain ⟨⟨a,b⟩,hab,eq⟩ := mem_image.mp h
      change (b,a)=(p,q) at eq
      cases eq
      exact hab
    · exact fun h => mem_image.mpr ⟨(q,p),h,rfl⟩
  have cover : (P ×ˢ P).filter (fun z => z.1%m=z.2%m) = (L ∪ R) ∪ P.diag := by
    ext ⟨p,q⟩
    simp only [mem_filter,mem_product,mem_union,mem_diag,inR,inL]
    constructor
    · rintro ⟨⟨hp,hq⟩,he⟩
      rcases lt_trichotomy p q with h | h | h
      · exact Or.inl (Or.inl ⟨hp,hq,h,he⟩)
      · exact Or.inr ⟨hp,h⟩
      · exact Or.inl (Or.inr ⟨hq,hp,h,he.symm⟩)
    · rintro ((⟨hp,hq,_,he⟩ | ⟨hq,hp,_,he⟩) | ⟨hp,rfl⟩)
      · exact ⟨⟨hp,hq⟩,he⟩
      · exact ⟨⟨hp,hq⟩,he.symm⟩
      · exact ⟨⟨hp,hp⟩,rfl⟩
  have lr : Disjoint L R := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ h k
    exact ((inL p q).mp h).2.2.1.asymm ((inL q p).mp ((inR p q).mp k)).2.2.1
  have diag : Disjoint (L ∪ R) P.diag := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ h k
    have he : p=q := (mem_diag.mp k).2
    subst q
    rcases mem_union.mp h with h | h
    · exact (lt_irrefl _) ((inL p p).mp h).2.2.1
    · exact (lt_irrefl _) ((inL p p).mp ((inR p p).mp h)).2.2.1
  have rc : R.card=L.card := card_image_of_injective L (Equiv.prodComm ℕ ℕ).injective
  rw [cover,card_union_of_disjoint diag,card_union_of_disjoint lr,rc,diag_card]
  simp only [orderedCount,L,two_mul]

private theorem twist_one {m : ℕ} (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p) :
    twist P (1 : DirichletCharacter ℂ m) = P.card := calc
  _ = ∑ _p ∈ P, (1:ℂ) := sum_congr rfl (fun p hp =>
    MulChar.one_apply ((ZMod.isUnit_iff_coprime ..).mpr (unit p hp).symm))
  _ = _ := by simp

private theorem twist_total {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p) :
    ∑ χ : DirichletCharacter ℂ m, twist P χ⁻¹ * twist P χ =
    (m.totient : ℂ) * orderedCount P m := by
  have expand (χ : DirichletCharacter ℂ m) : twist P χ⁻¹ * twist P χ =
      ∑ z ∈ P ×ˢ P, χ⁻¹ (z.1:ZMod m) * χ (z.2:ZMod m) := by
    simp only [twist,sum_mul,mul_sum,sum_product]
    rw [sum_comm]
  have kernel (z : ℕ×ℕ) (hz : z ∈ P ×ˢ P) :
      (∑ χ : DirichletCharacter ℂ m, χ⁻¹ (z.1:ZMod m) * χ (z.2:ZMod m)) =
      if z.1%m=z.2%m then (m.totient:ℂ) else 0 := by
    have hu := (ZMod.isUnit_iff_coprime z.1 m).mpr (unit _ (mem_product.mp hz).1).symm
    have inv (χ : DirichletCharacter ℂ m) : χ⁻¹ (z.1:ZMod m) = χ (z.1:ZMod m)⁻¹ := by
      rw [MulChar.inv_apply,Ring.inverse_of_isUnit hu,←ZMod.inv_coe_unit,hu.unit_spec]
    simp_rw [inv]
    simpa only [ZMod.natCast_eq_natCast_iff,Nat.ModEq] using
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (z.2:ZMod m)
  simp_rw [expand]
  rw [sum_comm]
  calc
    _ = ∑ z ∈ P ×ˢ P, if z.1%m=z.2%m then (m.totient:ℂ) else 0 := sum_congr rfl kernel
    _ = _ := by rw [←sum_filter]; simp [ordered_card,mul_comm]

/-- Exact orthogonality identity with the principal reading separated. -/
theorem spectrum {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p) :
    (m.totient : ℂ) * orderedCount P m =
      (P.card:ℂ)^2 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
        twist P χ⁻¹ * twist P χ := by
  have split := sum_erase_add (univ : Finset (DirichletCharacter ℂ m))
    (fun χ => twist P χ⁻¹ * twist P χ) (mem_univ 1)
  simp only [inv_one,twist_one P unit,twist_total P unit] at split
  rw [pow_two,add_comm,split]

/-- The real discrepancy is exactly a sum of nonnegative squared norms. -/
theorem real_spectrum {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p) :
    (m.totient : ℝ) * orderedCount P m =
      (P.card:ℝ)^2 + ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ m)).erase 1,
        ‖twist P χ‖ ^ 2 := by
  have conjugate (χ : DirichletCharacter ℂ m) : conj (twist P χ) = twist P χ⁻¹ := by
    simp only [twist,map_sum]
    exact sum_congr rfl (fun p _ => MulChar.star_apply' χ (p:ZMod m))
  have eq := spectrum P unit
  simp_rw [←conjugate,Complex.conj_mul'] at eq
  exact_mod_cast eq

/-- A uniform bound on nonprincipal readings controls the discrepancy for this
particular sample. No distribution assumption is implicit in the identity. -/
theorem error_bound {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p)
    {B : ℝ} (hB : 0≤B) (bound : ∀ χ : DirichletCharacter ℂ m, χ≠1 → ‖twist P χ‖≤B) :
    |(m.totient:ℝ) * orderedCount P m - (P.card:ℝ)^2| ≤ ((m.totient:ℝ)-1)*B^2 := by
  let S := (univ : Finset (DirichletCharacter ℂ m)).erase 1
  have delta : (m.totient:ℝ)*orderedCount P m-(P.card:ℝ)^2 = ∑ χ ∈ S, ‖twist P χ‖^2 := by
    rw [real_spectrum P unit,add_sub_cancel_left]
  have card : (S.card:ℝ)=(m.totient:ℝ)-1 := by
    have count : Fintype.card (DirichletCharacter ℂ m)=m.totient :=
      Nat.card_eq_fintype_card.symm.trans (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m)
    dsimp only [S]
    rw [card_erase_of_mem (mem_univ 1),card_univ,count,
      Nat.cast_sub (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))),Nat.cast_one]
  rw [delta,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  calc
    _ ≤ ∑ _χ ∈ S, B^2 := sum_le_sum (fun χ hχ =>
      (sq_le_sq₀ (norm_nonneg _) hB).mpr (bound χ (mem_erase.mp hχ).1))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card]

/-- The number of sample entries in a specified unit residue class. -/
noncomputable def classSize {m : ℕ} (P : Finset ℕ) (a : (ZMod m)ˣ) : ℕ :=
  (P.filter (fun (p : ℕ) => (p:ZMod m)=(a:ZMod m))).card

private theorem fiber_total {α : Type*} {m : ℕ} [NeZero m] (A : Finset α) (key : α → ZMod m)
    (unit : ∀ x∈A, IsUnit (key x)) :
    ∑ a : (ZMod m)ˣ, (A.filter (fun x => key x=(a:ZMod m))).card = A.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, 1 := by
      apply sum_congr rfl
      intro x hx
      let u := (unit x hx).unit
      have hu : (u:ZMod m)=key x := (unit x hx).unit_spec
      have eq (a : (ZMod m)ˣ) : key x = (a:ZMod m) ↔ a=u := by
        rw [←hu,eq_comm,Units.ext_iff]
      simp_rw [eq]
      simp
    _ = _ := by simp

theorem class_total {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P,m.Coprime p) :
    ∑ a : (ZMod m)ˣ, classSize P a = P.card :=
  fiber_total P (fun p => (p:ZMod m)) (fun p hp => (ZMod.isUnit_iff_coprime ..).mpr (unit p hp).symm)

/-- Each ordered collision belongs to exactly one unit class. -/
theorem class_energy {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P,m.Coprime p) :
    ∑ a : (ZMod m)ˣ, (classSize P a)^2 = orderedCount P m := by
  let C := (P ×ˢ P).filter (fun z => z.1%m=z.2%m)
  have eq (a : (ZMod m)ˣ) :
      C.filter (fun z => (z.1:ZMod m)=(a:ZMod m)) =
        (P.filter fun (p : ℕ) => (p:ZMod m)=(a:ZMod m)) ×ˢ (P.filter fun (p : ℕ) => (p:ZMod m)=(a:ZMod m)) := by
    ext ⟨p,q⟩
    simp only [C,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,he⟩,ha⟩
      exact ⟨⟨hp,ha⟩,hq,((ZMod.natCast_eq_natCast_iff p q m).mpr he).symm.trans ha⟩
    · rintro ⟨⟨hp,ha⟩,hq,hb⟩
      exact ⟨⟨⟨hp,hq⟩,(ZMod.natCast_eq_natCast_iff ..).mp (ha.trans hb.symm)⟩,ha⟩
  calc
    _ = ∑ a : (ZMod m)ˣ, (C.filter fun z => (z.1:ZMod m)=(a:ZMod m)).card := by
      apply sum_congr rfl
      intro a _
      rw [eq,card_product,pow_two,classSize]
    _ = C.card := fiber_total C (fun z => (z.1:ZMod m)) (fun z hz =>
      (ZMod.isUnit_iff_coprime ..).mpr (unit _ (mem_product.mp (mem_filter.mp hz).1).1).symm)
    _ = _ := ordered_card P m

/-- Multiplying the total class variance by the number of unit classes gives
the ordered-collision discrepancy exactly. -/
theorem class_variance {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P,m.Coprime p) :
    (m.totient:ℝ) * (∑ a : (ZMod m)ˣ, ((classSize P a:ℝ) - (P.card:ℝ)/m.totient)^2) =
      (m.totient:ℝ)*orderedCount P m-(P.card:ℝ)^2 := by
  have first : ∑ a : (ZMod m)ˣ, (classSize P a:ℝ) = P.card := by exact_mod_cast class_total P unit
  have second : ∑ a : (ZMod m)ˣ, (classSize P a:ℝ)^2 = orderedCount P m := by exact_mod_cast class_energy P unit
  simp_rw [sub_sq]
  rw [sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,second,first,sum_const,card_univ,
    ZMod.card_units_eq_totient,nsmul_eq_mul]
  have pos : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  field_simp
  ring

/-- The total squared deviation of the unit-class counts from their common
baseline is bounded by the square of the maximum nonprincipal reading. -/
theorem class_variance_bound {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P,m.Coprime p)
    {B : ℝ} (hB : 0≤B) (bound : ∀ χ : DirichletCharacter ℂ m, χ≠1 → ‖twist P χ‖≤B) :
    ∑ a : (ZMod m)ˣ, ((classSize P a:ℝ) - (P.card:ℝ)/m.totient)^2 ≤ B^2 := by
  have pos : 0<(m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  apply le_of_mul_le_mul_left _ pos
  rw [class_variance P unit]
  exact ((le_abs_self _).trans (error_bound P unit hB bound)).trans (by nlinarith only [sq_nonneg B])

end PrimeFactors.PrimePairCollisionSpectrum
