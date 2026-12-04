import PrimeFactors.SignedSparseBasisBound

/-! Known factor positions restrict the rational exponent variables to an
affine subspace. Only one public equation per remaining coordinate is needed.
The family still contains guesses that fail the sign and multiplication tests. -/
namespace PrimeFactors.SignedSparseRestrictedBasis
open Finset SignedSparseRigidity SignedSparseBasisBound

/-- All subsets of public equation labels of the stated size. -/
noncomputable def menus {γ : Type*} (k l free : ℕ) (G : Finset γ) :=
  (univ : Finset (Label k l G)).powersetCard free

theorem menu_size {γ : Type*} (k l free : ℕ) (G : Finset γ) :
    (menus k l free G).card = Nat.choose (((k+1)*l+G.card)^2*(gap k l G.card+1)) free := by
  classical
  simp [menus,Label,Occ,SignedSparseCodeBound.occurrences,pow_two,mul_assoc]

/-- Pull a set of equations back to a supplied affine placement of the
unknown exponents. The placement includes the known coordinates as constants.
Rival solutions need only satisfy the chosen equations over the rationals. -/
theorem affine_coverage {γ : Type*} [DecidableEq γ] {k l m : ℕ}
    (P : Digits (Fin (k+1))) (Q : Digits (Fin l)) (R : Digits γ)
    (hP : P.support=univ) (hQ : Q.support=univ) (j₀ : Fin l)
    (product : (∑ i∈P.support,P.term i)*(∑ j∈Q.support,Q.term j)=∑ g∈R.support,R.term g)
    (base : Variables k l) (embed : (Fin m → ℚ) →ₗ[ℚ] Variables k l)
    (inj : Function.Injective embed) (actual : Fin m → ℚ) (placed : base + embed actual = point P Q) :
    ∃ B ∈ menus k l m R.support,
      ∀ z : Fin m → ℚ, (∀ e ∈ B, row e (base+embed z) = rhs R (P.exponent 0) e) ↔ z=actual := by
  classical
  obtain ⟨C,_,_,ok,unique⟩ := coverage P Q R hP hQ j₀ product
  let f (i : Fin (k+l)) := (row (C i)).comp embed
  let S := Set.range f
  have trivialKernel : (Submodule.span ℚ S).dualCoannihilator=⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    have vanish (i) : row (C i) (embed v)=0 :=
      (Submodule.mem_dualCoannihilator v).mp hv (f i) (Submodule.subset_span (Set.mem_range_self i))
    have same := unique (point P Q + embed v) (fun i => by rw [map_add,vanish,add_zero,ok])
    apply (Submodule.mem_bot ℚ).mpr
    apply inj
    simpa only [map_zero,add_eq_left] using same
  have spans : Submodule.span ℚ S=⊤ := by
    rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=Submodule.span ℚ S),
      trivialKernel,Submodule.dualAnnihilator_bot]
  have dim : Module.finrank ℚ (Submodule.span ℚ S)=m := by
    rw [spans,finrank_top,Subspace.dual_finrank_eq,Module.finrank_pi]
    simp
  obtain ⟨choose,member,span,indep⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ S
  let num := finCongr dim.symm
  obtain ⟨index,indexSpec⟩ : ∃ J : Fin m → Fin (k+l), ∀ i, f (J i)=choose (num i) := by
    exact Classical.axiomOfChoice (fun i => member (num i))
  let label := C ∘ index
  have eq : (fun i => (row (label i)).comp embed) = choose ∘ num := funext indexSpec
  have li := indep.comp num num.injective
  rw [←eq] at li
  have inject : Function.Injective label := fun a b hab => li.injective (congrArg (fun e => (row e).comp embed) hab)
  let B := univ.image label
  refine ⟨B,mem_powersetCard.mpr ⟨subset_univ _,by simp [B,card_image_of_injective _ inject]⟩,?_⟩
  have all : Submodule.span ℚ (Set.range fun i => (row (label i)).comp embed) = ⊤ := by
    rw [eq,Set.range_comp,Equiv.range_eq_univ,Set.image_univ,span,spans]
  intro z
  constructor
  · intro fit
    have ker : (Submodule.span ℚ (Set.range fun i => (row (label i)).comp embed)) ≤
        LinearMap.ker (Module.Dual.eval ℚ _ (z-actual)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change row (label i) (embed (z-actual)) = 0
      have hz := fit _ (mem_image_of_mem label (mem_univ i))
      have ht := ok (index i)
      change row (label i) (point P Q)=rhs R (P.exponent 0) (label i) at ht
      rw [←placed,map_add] at ht
      rw [map_add] at hz
      rw [map_sub,map_sub]
      exact sub_eq_zero.mpr (add_left_cancel (hz.trans ht.symm))
    rw [all] at ker
    funext j
    have hz := ker (show (LinearMap.proj j : Module.Dual ℚ (Fin m → ℚ))∈⊤ from trivial)
    exact sub_eq_zero.mp (show z j-actual j=0 from hz)
  · rintro rfl e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    rw [placed]
    exact ok (index i)

private noncomputable def index : Fin 2 ⊕ Fin 4 → Option (Fin 3) :=
  Sum.elim (fun i => if i=0 then some 0 else none)
    (fun j => if j=1 then some 1 else if j=2 then some 2 else none)

/-- The two units digits and the two leading exponents leave exactly three
interior positions for factors of weights three and four. -/
noncomputable def interior : (Fin 3 → ℚ) →ₗ[ℚ] Variables 2 4 :=
  LinearMap.pi fun i => match index i with
    | none => 0
    | some j => LinearMap.proj j

noncomputable def centers (u v : ℕ) : Variables 2 4 :=
  Sum.elim (fun i => if i=1 then u else 0) (fun j => if j=3 then v else 0)

private theorem interior_injective : Function.Injective interior := by
  intro a b eq
  funext i
  fin_cases i
  · exact congrFun eq (.inl 0)
  · exact congrFun eq (.inr 1)
  · exact congrFun eq (.inr 2)

/-- A public guess for the leading positions plus two known units positions
is enough to reduce the complete search to triples of public equations. -/
theorem three_four (N u v : ℕ) (P : Digits (Fin 3)) (Q : Digits (Fin 4))
    (hP : P.support=univ) (hQ : Q.support=univ)
    (p0 : P.exponent 0=0) (q0 : Q.exponent 0=0)
    (pTop : P.exponent 2=u) (qTop : Q.exponent 3=v)
    (product : (∑ i∈P.support,P.term i)*(∑ j∈Q.support,Q.term j)=(N : ℤ)) :
    let R := SignedSparseProductBudget.targetDigits N
    ∃ B ∈ menus 2 4 3 R.support, ∀ z : Fin 3 → ℚ,
      (∀ e ∈ B, row e (centers u v+interior z)=rhs R 0 e) ↔
      z = ![(P.exponent 1 : ℚ), (Q.exponent 1 : ℚ), (Q.exponent 2 : ℚ)] := by
  intro R
  let actual : Fin 3 → ℚ := ![(P.exponent 1 : ℚ), (Q.exponent 1 : ℚ), (Q.exponent 2 : ℚ)]
  have placed : centers u v + interior actual = point P Q := by
    funext j
    cases j with
    | inl i => fin_cases i <;> simp [centers,interior,point,index,actual,pTop]
    | inr i => fin_cases i <;> simp [centers,interior,point,index,actual,qTop,q0]
  simpa only [p0] using affine_coverage P Q R hP hQ 0
    (product.trans (SignedSparseProductBudget.target_value N).symm)
    (centers u v) interior interior_injective actual placed

end PrimeFactors.SignedSparseRestrictedBasis
