import PrimeFactors.SignedSparseProductBudget
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-! A public row label names two occurrences and a nonnegative difference of
their heights. Consecutive occupied heights of a minimal cancellation block
are close. After fixing one row exponent, an independent set of such equations
determines all remaining factor exponents. -/
namespace PrimeFactors.SignedSparseBasisBound

open Finset SignedPowerClusters SignedSparseRigidity SignedSparseExponentConstraints
open SignedSparseCodeBound

variable {γ : Type*} {k l : ℕ}

abbrev Variables (k l : ℕ) := (Fin k ⊕ Fin l) → ℚ
abbrev Occ (k l : ℕ) (G : Finset γ) := ↥(occurrences (k+1) l G)
def gap (k l s : ℕ) := Nat.log 2 ((k+1)*l+s-1)

abbrev Label (k l : ℕ) (G : Finset γ) := Occ k l G × Occ k l G × Fin (gap k l G.card+1)
abbrev Menu (k l : ℕ) (G : Finset γ) := Fin (k+l) → Label k l G

/-- Here the first factor has k+1 terms, of which one is anchored. -/
theorem menu_count (k l : ℕ) (G : Finset γ) :
    Nat.card (Menu k l G)=(((k+1)*l+G.card)^2*(gap k l G.card+1))^(k+l) := by
  classical
  simp [Menu,Label,Occ,Nat.card_eq_fintype_card,Fintype.card_fun,occurrences,pow_two,mul_assoc]

private noncomputable def form : Atom (Fin (k+1)) (Fin l) γ → Module.Dual ℚ (Variables k l)
  | .inr _ => 0
  | .inl (i,j) => Fin.cases 0 (fun a => LinearMap.proj (.inl a)) i + LinearMap.proj (.inr j)

private noncomputable def base (R : Digits γ) (anchor : ℕ) : Atom (Fin (k+1)) (Fin l) γ → ℚ
  | .inr g => R.exponent g
  | .inl (i,_) => Fin.cases (anchor:ℚ) (fun _=>0) i

noncomputable def row {G : Finset γ} (e : Label k l G) : Module.Dual ℚ (Variables k l) :=
  form e.1.val-form e.2.1.val

/-- A public label is a linear equation. Target positions and the anchor
supply its known constant, irrespective of how large those positions are. -/
noncomputable def rhs (R : Digits γ) (anchor : ℕ) (e : Label k l R.support) : ℚ :=
  (e.2.2.val:ℚ)-base R anchor e.1.val+base R anchor e.2.1.val

noncomputable def point (P : Digits (Fin (k+1))) (Q : Digits (Fin l)) : Variables k l :=
  Sum.elim (fun i=>P.exponent i.succ) (fun j=>Q.exponent j)

private theorem actual (P : Digits (Fin (k+1))) (Q : Digits (Fin l)) (R : Digits γ)
    (a : Atom (Fin (k+1)) (Fin l) γ) :
    form a (point P Q)+base R (P.exponent 0) a=(height P Q R a:ℚ) := by
  cases a with
  | inr g => simp [form,base,height]
  | inl z =>
    obtain ⟨i,j⟩ := z
    refine Fin.cases ?_ (fun i=>?_) i <;> simp [form,base,height,point,add_comm]

/-- Connecting successive occupied heights suffices even when several atoms
have the same height. -/
private theorem chain {α β : Type*} (b : Finset α) (H : α → ℕ) (F : α → β) (g : ℕ)
    (gaps : ∀ x∈b, ∀ y∈b, H x<H y → (∀ t∈b, H t≤H x ∨ H y≤H t) → H y-H x≤g)
    (close : ∀ x∈b, ∀ y∈b, H x≤H y → H y-H x≤g → F x=F y) :
    ∀ x∈b, ∀ y∈b, F x=F y := by
  have up (n : ℕ) : ∀ x∈b, ∀ y∈b, H x≤H y → H y-H x=n → F x=F y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx y hy order diff
      by_cases small : H y-H x≤g
      · exact close x hx y hy order small
      have inside : ∃ t∈b, H x<H t ∧ H t<H y := by
        by_contra! empty
        apply small (gaps x hx y hy (by omega) ?_)
        intro t ht
        have := empty t ht
        omega
      obtain ⟨t,ht,xt,ty⟩ := inside
      exact (ih (H t-H x) (by omega) x hx t ht xt.le rfl).trans
        (ih (H y-H t) (by omega) t ht y hy ty.le rfl)
  intro x hx y hy
  rcases le_total (H x) (H y) with h|h
  · exact up _ x hx y hy h rfl
  · exact (up _ y hy x hx h rfl).symm

/-- An integral velocity on the coordinates with the anchored velocity zero. -/
private def expand (I : (Fin k ⊕ Fin l) → ℤ) : Fin (k+1) → ℤ := Fin.cases 0 (fun i=>I (.inl i))
private theorem scaled (z : Variables k l) (d : ℤ) (I : (Fin k ⊕ Fin l) → ℤ)
    (scaledCoord : ∀ h, (I h:ℚ)=d*z h) (a : Atom (Fin (k+1)) (Fin l) γ) :
    (velocity (expand I) (fun j=>I (.inr j)) a:ℚ)=d*form a z := by
  cases a with
  | inr g => simp [velocity,form]
  | inl a =>
    obtain ⟨i,j⟩ := a
    refine Fin.cases ?_ (fun i=>?_) i <;> simp [velocity,form,expand,scaledCoord,mul_add]

/-- True short labels annihilate no nonzero rational velocity. Integral
rigidity applies after clearing a single common denominator. -/
private theorem rigid [DecidableEq γ]
    (P : Digits (Fin (k+1))) (Q : Digits (Fin l)) (R : Digits γ)
    (hP : P.support=univ) (hQ : Q.support=univ) (j₀ : Fin l)
    (product : (∑ i∈P.support,P.term i)*(∑ j∈Q.support,Q.term j)=∑ g∈R.support,R.term g)
    (z : Variables k l)
    (vanish : ∀ e : Label k l R.support, row e (point P Q)=rhs R (P.exponent 0) e → row e z=0) :
    z=0 := by
  classical
  obtain ⟨B,part⟩ := exists_blocks P Q R product
  let H := height P Q R
  let A := occurrences (k+1) l R.support
  have allTerms : terms P Q R=A := by simp [A,terms,occurrences,hP,hQ]
  have member {b u} (hb : b∈B) (hu : u∈b) : u∈A := by
    rw [←allTerms,←part.cover]
    exact mem_biUnion.mpr ⟨b,hb,hu⟩
  have near (b) (hb : b∈B) : ∀ x∈b, ∀ y∈b, form x z=form y z := by
    apply chain b H (fun x=>form x z) (gap k l R.support.card)
    · intro x hx y hy order missing
      have signedHere u (hu : u∈b) := signed P Q R u (allTerms ▸ member hb hu)
      have bound := (minimal_gap H (weight P Q R) signedHere (part.minimal b hb) hx hy order missing).2
      have sub : b⊆A := fun _ h=>member hb h
      have count := card_le_card sub
      rw [←allTerms,term_count,hP,hQ] at count
      simp only [card_univ,Fintype.card_fin] at count
      exact bound.trans (Nat.log_mono_right (Nat.sub_le_sub_right count 1))
    · intro x hx y hy order small
      let e : Label k l R.support := (⟨y,member hb hy⟩,⟨x,member hb hx⟩,⟨H y-H x,by omega⟩)
      have ok : row e (point P Q)=rhs R (P.exponent 0) e := by
        change form y (point P Q)-form x (point P Q)=((H y-H x:ℕ):ℚ)-_+_
        rw [Nat.cast_sub order]
        have high := actual P Q R y
        have low := actual P Q R x
        dsimp [e,H] at *
        linarith
      exact (sub_eq_zero.mp (vanish e ok)).symm
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose I hI using h
  have scaledCoord (i) : (I i:ℚ)=(d.val:ℚ)*z i := by
    simpa [Algebra.smul_def] using hI i
  have nonzero : (d.val:ℚ)≠0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp d.property
  obtain ⟨rows,cols⟩ := part.kernel (expand I) (fun j=>I (.inr j))
    (i₀:=0) (by simp [hP]) ⟨j₀,by simp [hQ]⟩ (by simp [expand]) (by
      intro b hb x hx y hy
      exact_mod_cast (scaled z d.val I scaledCoord x).trans
        (((congrArg (fun r : ℚ=>(d.val:ℚ)*r) (near b hb x hx y hy))).trans
          (scaled z d.val I scaledCoord y).symm))
  funext t
  have zero : I t=0 := by
    cases t with
    | inl i => simpa [expand] using rows i.succ (by simp [hP])
    | inr j => exact cols j (by simp [hQ])
  exact (mul_eq_zero.mp ((scaledCoord t).symm.trans (by simp [zero]))).resolve_left nonzero

/-- Each true product has an independent full system among the public menus,
with precisely one equation per free coordinate. Its only rational solution
is the true exponent assignment. No product test is imposed on other solutions. -/
theorem coverage [DecidableEq γ]
    (P : Digits (Fin (k+1))) (Q : Digits (Fin l)) (R : Digits γ)
    (hP : P.support=univ) (hQ : Q.support=univ) (j₀ : Fin l)
    (product : (∑ i∈P.support,P.term i)*(∑ j∈Q.support,Q.term j)=∑ g∈R.support,R.term g) :
    ∃ C : Menu k l R.support, LinearIndependent ℚ (fun i=>row (C i)) ∧
      Submodule.span ℚ (Set.range fun i=>row (C i))=⊤ ∧
      (∀ i, row (C i) (point P Q)=rhs R (P.exponent 0) (C i)) ∧
      ∀ z : Variables k l, (∀ i, row (C i) z=rhs R (P.exponent 0) (C i)) → z=point P Q := by
  classical
  let S : Set (Module.Dual ℚ (Variables k l)) :=
    {f | ∃ e : Label k l R.support, row e (point P Q)=rhs R (P.exponent 0) e ∧ row e=f}
  have co : (Submodule.span ℚ S).dualCoannihilator=⊥ := by
    refine le_antisymm ?_ bot_le
    intro z hz
    apply (Submodule.mem_bot ℚ).mpr
    apply rigid P Q R hP hQ j₀ product z
    intro e he
    exact (Submodule.mem_dualCoannihilator z).mp hz (row e)
      (Submodule.subset_span (show row e∈S from ⟨e,he,rfl⟩))
  have top : Submodule.span ℚ S=⊤ := by
    rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=Submodule.span ℚ S),co,
      Submodule.dualAnnihilator_bot]
  have dim : Module.finrank ℚ (Submodule.span ℚ S)=k+l := by
    rw [top,finrank_top,Subspace.dual_finrank_eq,Module.finrank_pi]
    simp
  have basis : ∃ f : Fin (k+l) → Module.Dual ℚ (Variables k l),
      (∀ i, f i∈S) ∧ Submodule.span ℚ (Set.range f)=⊤ ∧ LinearIndependent ℚ f := by
    obtain ⟨f,hm,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
    let e := finCongr dim.symm
    refine ⟨f ∘ e,fun i=>hm (e i),?_,hi.comp e e.injective⟩
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,hs,top]
  obtain ⟨f,member,span,indep⟩ := basis
  choose C ok eq using member
  have normal : (fun i=>row (C i))=f := funext eq
  refine ⟨C,normal ▸ indep,normal ▸ span,ok,?_⟩
  intro z fits
  have ker : (Submodule.span ℚ (Set.range f)) ≤ LinearMap.ker (Module.Dual.eval ℚ _ (z-point P Q)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f i (z-point P Q)=0
    rw [←eq,map_sub,fits,ok,sub_self]
  rw [span] at ker
  funext t
  have hz := ker (show (LinearMap.proj t : Module.Dual ℚ (Variables k l))∈⊤ from trivial)
  exact sub_eq_zero.mp (show z t-point P Q t=0 from hz)

/-- Enumerate subsets instead of all orderings of the same distinct rows. -/
noncomputable def families (k l : ℕ) (G : Finset γ) : Finset (Finset (Label k l G)) := by
  classical
  exact (univ : Finset (Label k l G)).powersetCard (k+l)

theorem family_count (k l : ℕ) (G : Finset γ) :
    (families k l G).card=Nat.choose (((k+1)*l+G.card)^2*(gap k l G.card+1)) (k+l) := by
  classical
  simp [families,Label,Occ,occurrences,pow_two,mul_assoc]

/-- Supply only the product, the two weights (k+1 and l), and the anchored
exponent (zero when the first labelled digit is lowest in an odd factor).
The public family includes a set of equations with exactly the true rational
solution. The signs of the factors do not enter any label. -/
theorem product_coverage (N : ℕ) (P : Digits (Fin (k+1))) (Q : Digits (Fin l))
    (hP : P.support=univ) (hQ : Q.support=univ) (j₀ : Fin l)
    (product : (∑ i∈P.support,P.term i)*(∑ j∈Q.support,Q.term j)=(N:ℤ)) :
    let R := SignedSparseProductBudget.targetDigits N
    ∃ B∈families k l R.support, Submodule.span ℚ ((fun e : Label k l R.support=>row e) '' (B : Set (Label k l R.support)))=⊤ ∧
      ∀ z : Variables k l, (∀ e∈B, row e z=rhs R (P.exponent 0) e) ↔ z=point P Q := by
  classical
  intro R
  obtain ⟨C,indep,span,ok,unique⟩ := coverage P Q R hP hQ j₀ (product.trans
    (SignedSparseProductBudget.target_value N).symm)
  have inj : Function.Injective C := fun _ _ h=>indep.injective (congrArg row h)
  let B := univ.image C
  have inside (i) : C i∈B := mem_image_of_mem C (mem_univ i)
  have subset : B∈families k l R.support := by
    exact mem_powersetCard.mpr ⟨subset_univ _,by simp [B,card_image_of_injective _ inj]⟩
  have normals : (fun e : Label k l R.support=>row e) '' (B : Set (Label k l R.support))=Set.range (fun i=>row (C i)) := by
    ext f
    constructor
    · rintro ⟨e,he,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp he
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨C i,inside i,rfl⟩
  refine ⟨B,subset,normals ▸ span,fun z=>⟨fun hz=>unique z fun i=>hz (C i) (inside i),?_⟩⟩
  rintro rfl e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact ok i

/-- For a genuine shape, the target length is at most the product of the
factor weights. Substituting twice this product for the occurrence count
gives a basis budget independent of every bit position, even those in N. -/
theorem shape_budget {N : ℕ} {x : Assignment (k+1) l}
    (admitted : Realizes (SignedSparseProductBudget.targetDigits N) x) :
    let T := 2*((k+1)*l)
    (families k l (SignedSparseProductBudget.targetDigits N).support).card ≤
      Nat.choose (T^2*(Nat.log 2 (T-1)+1)) (k+l) := by
  intro T
  have bound := SignedSparseProductBudget.occurrence_budget admitted
  rw [family_count,SignedSparseProductBudget.target_card]
  apply Nat.choose_le_choose
  have cap : (k+1)*l+(SignedBinaryWeight.target N).length≤T := by dsimp [T]; omega
  exact Nat.mul_le_mul (Nat.pow_le_pow_left cap 2)
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.sub_le_sub_right cap 1)) 1)

end PrimeFactors.SignedSparseBasisBound
