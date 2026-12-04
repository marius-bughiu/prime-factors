import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic

/-! Exact residue tables for a polynomial evaluated on a unit factor lane.
The Chinese remainder equivalence carries the joint polynomial image to the
Cartesian product of its local images. The polynomial may be affine or
constant at some components. -/

namespace PrimeFactors.JointCollisionResidues

open Finset Polynomial
open scoped Polynomial

noncomputable def mask (m : ℕ) [NeZero m] (f : ℤ[X]) : Finset (ZMod m) :=
  univ.image fun x => f.eval₂ (Int.castRingHom (ZMod m)) x

/-- If the factor p is on the j lane and k is the inverse of j, every exact
label i=f(x)/p belongs after translation z to this integral polynomial image. -/
theorem shifted_label {m : ℕ} [NeZero m] (f : ℤ[X]) {p j k x i : ℤ} (z : ℤ)
    (lane : p ≡ j [ZMOD (m:ℤ)]) (inverse : (k:ZMod m)*j=1) (label : f.eval x=i*p) :
    ((i+z:ℤ):ZMod m) ∈ mask m (C k*f+C z) := by
  refine mem_image.mpr ⟨(x:ZMod m),mem_univ _,?_⟩
  simp only [eval₂_add,eval₂_mul,eval₂_C,Int.coe_castRingHom,Int.cast_add]
  rw [show f.eval₂ (Int.castRingHom (ZMod m)) (x:ZMod m) =
    ((f.eval x:ℤ):ZMod m) from f.eval₂_hom _ _,label,Int.cast_mul,
    (ZMod.intCast_eq_intCast_iff ..).mpr lane]
  linear_combination (i:ZMod m)*inverse

private theorem eval_component {ι : Type*} [Fintype ι] (m : ι → ℕ)
    (cop : Pairwise fun i j => (m i).Coprime (m j)) (f : ℤ[X])
    (x : ZMod (∏ i, m i)) (i : ι) :
    ZMod.prodEquivPi m cop (f.eval₂ (Int.castRingHom _) x) i =
      f.eval₂ (Int.castRingHom _) (ZMod.prodEquivPi m cop x i) := by
  let h := (Pi.evalRingHom (fun i => ZMod (m i)) i).comp (ZMod.prodEquivPi m cop).toRingHom
  change h (f.eval₂ (Int.castRingHom _) x) = f.eval₂ (Int.castRingHom _) (h x)
  rw [Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

/-- A joint candidate residue is accepted exactly when all its coordinate
residues are accepted. Independent local witnesses lift to one global input. -/
theorem crt_image {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i, m i)] (cop : Pairwise fun i j => (m i).Coprime (m j))
    (f : ℤ[X]) : (mask (∏ i, m i) f).image (ZMod.prodEquivPi m cop) =
      Fintype.piFinset (fun i => mask (m i) f) := by
  classical
  unfold mask
  rw [Fintype.piFinset_image,Fintype.piFinset_univ,Finset.image_image]
  ext y
  simp only [mem_image,mem_univ,true_and,Function.comp_apply]
  let e := ZMod.prodEquivPi m cop
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨e x,funext fun i => (eval_component m cop f x i).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨e.symm x,funext fun i => ?_⟩
    rw [eval_component]
    change f.eval₂ _ ((e (e.symm x)) i)=_
    rw [e.apply_symm_apply]

theorem card_mask {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)
    [∀ i, NeZero (m i)] [NeZero (∏ i, m i)] (cop : Pairwise fun i j => (m i).Coprime (m j))
    (f : ℤ[X]) : (mask (∏ i, m i) f).card = ∏ i, (mask (m i) f).card := by
  rw [←Fintype.card_piFinset,←crt_image m cop f,card_image_of_injective _ (ZMod.prodEquivPi m cop).injective]

/-- The factor 100,003 of the cohort product 16,009,780,279 occupies lane
43 at x=952. Its signed row has true label 165 and shift 1; the joint table
contains the translated label. The image is affine and surjective modulo
seven, and strictly smaller modulo both three and five. -/
theorem control :
    let f : ℤ[X] := C 22*(C 7*X^2-C 9*X+C 10164935)+C 1
    (100003:ℕ)*160093=16009780279 ∧ 100003=(43:ℕ)+105*952 ∧
    7*(952:ℤ)^2-9*952+10164935=165*100003 ∧ (22*43:ZMod 105)=1 ∧
    (166:ZMod 105)∈mask 105 f ∧ (mask 3 f).card=2 ∧ (mask 5 f).card=3 ∧
    mask 7 f=univ ∧ (mask 105 f).card=42 := by
  dsimp only
  simp only [mask,eval₂_add,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,Int.coe_castRingHom]
  decide +kernel

end PrimeFactors.JointCollisionResidues
