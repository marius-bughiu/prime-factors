import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Field.ZMod

/-! # Assigning binary labels to the words in an affine basis

The inputs are supplied vectors. Each output bit evaluates one ordinary
linear parity and one constant. Acquiring the input coordinates is a
separate operation. -/

namespace PrimeFactors.AffineWordInterpolation

open Finset Function
abbrev Bit := ZMod 2
abbrev Word (n : ℕ) := Fin n → Bit
abbrev Check (n : ℕ) := Bit × Word n

noncomputable def parity {n : ℕ} (w x : Word n) : Bit := ∑ j,w j*x j
noncomputable def readCheck {n : ℕ} (c : Check n) (x : Word n) : Bit := c.1+parity c.2 x

/-- No nonzero coefficient vector gives a constant parity on the supplied words. -/
def NoConstant {n : ℕ} {ι : Type*} (states : ι → Word n) : Prop :=
  ∀ (w : Word n) (s : Bit), (∀ i, parity w (states i)=s) → w=0

private theorem parity_sub {n : ℕ} (a b x : Word n) :
    parity (a-b) x=parity a x-parity b x := by
  simp [parity,sub_mul,sum_sub_distrib]

/-- Every assignment of one bit to each state is the restriction of exactly
one affine parity check, given D+1 states and a trivial constant-weight kernel. -/
theorem unique_check {n : ℕ} {ι : Type*} [Fintype ι] (states : ι → Word n)
    (count : Fintype.card ι=n+1) (span : NoConstant states) (label : ι → Bit) :
    ∃! c : Check n, ∀ i, readCheck c (states i)=label i := by
  classical
  let eval (c : Check n) (i : ι) := readCheck c (states i)
  have inj : Injective eval := by
    rintro ⟨s,w⟩ ⟨t,v⟩ eq
    have coord (i : ι) : s+parity w (states i)=t+parity v (states i) := congrFun eq i
    have diff:=span (w-v) (t-s) (fun i => by rw [parity_sub]; linear_combination coord i)
    have weights := sub_eq_zero.mp diff
    subst v
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0<Fintype.card ι)
    exact Prod.ext (add_right_cancel (coord i)) rfl
  have card : Fintype.card (Check n)=Fintype.card (ι → Bit) := by
    simp only [Check,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,count,pow_succ]
    exact Nat.mul_comm ..
  obtain ⟨c,hc⟩:=((Fintype.bijective_iff_injective_and_card eval).mpr ⟨inj,card⟩).2 label
  refine ⟨c,fun i => congrFun hc i,fun z hz => inj ?_⟩
  exact (funext hz).trans hc.symm

/-- A family of checks, one for each output position, uniquely realizes an
arbitrary fixed-width label on the supplied states. -/
theorem unique_labels {n b : ℕ} {ι : Type*} [Fintype ι] (states : ι → Word n)
    (count : Fintype.card ι=n+1) (span : NoConstant states) (labels : ι → Word b) :
    ∃! checks : Fin b → Check n, ∀ i j, readCheck (checks j) (states i)=labels i j := by
  classical
  choose check fits unique using (fun j : Fin b => unique_check states count span (fun i => labels i j))
  exact ⟨check,fun i j => fits j i,fun checks agrees => funext fun j => unique j _ (fun i => agrees i j)⟩

private noncomputable def functional {n : ℕ} (w : Word n) : Word n →ₗ[Bit] Bit where
  toFun := parity w
  map_add' x y := by simp [parity,mul_add,sum_add_distrib]
  map_smul' c x := by simp [parity,Finset.mul_sum,mul_left_comm]

/-- Agreement on a finite affine basis determines any affine function,
including its values away from the admissible words. -/
theorem affine_ext {n b : ℕ} {ι : Type*} [Fintype ι] (B : AffineBasis ι Bit (V:=Word n) (Word n))
    {f g : Word n →ᵃ[Bit] Word b} (values : ∀ i,f (B i)=g (B i)) : f=g := by
  ext x
  have same : f ∘ B = g ∘ B := funext values
  have eq (h : Word n →ᵃ[Bit] Word b) := Finset.univ.map_affineCombination B
    (fun i => B.coord i x) (B.sum_coord_apply_eq_one x) h
  simp only [B.affineCombination_coord_eq_self] at eq
  exact congrFun ((eq f).trans (by rw [same,←eq g])) _

/-- An affine basis has no nonzero constant parity. -/
theorem basis_noConstant {n : ℕ} {ι : Type*} [Fintype ι] (B : AffineBasis ι Bit (V:=Word n) (Word n)) :
    NoConstant B := by
  classical
  intro w c h
  have eq (x : Word n) : functional w x=c := by
    rw [← B.linear_combination_coord_eq_self x,map_sum]
    simp only [map_smul,show ∀ i,functional w (B i)=c from h,smul_eq_mul,←Finset.sum_mul,
      B.sum_coord_apply_eq_one,one_mul]
  have cz : c=0 := by simpa using (eq 0).symm
  funext j
  have atSite:=eq (Pi.single j 1)
  simpa [functional,parity,Pi.single_apply,Finset.sum_ite_eq',cz] using atSite

/-- Standalone affine-basis interpolation at any fixed binary output length. -/
theorem basis_labels {n b : ℕ} {ι : Type*} [Fintype ι] (B : AffineBasis ι Bit (V:=Word n) (Word n))
    (labels : ι → Word b) :
    ∃! checks : Fin b → Check n, ∀ i j, readCheck (checks j) (B i)=labels i j := by
  have size : Fintype.card ι=Module.finrank Bit (Word n)+1 :=
    AffineBasis.card_eq_finrank_add_one (ι:=ι) (k:=Bit) (V:=Word n) (P:=Word n) B
  rw [show Module.finrank Bit (Word n)=n by simp [Word,Module.finrank_pi]] at size
  exact unique_labels B size (basis_noConstant B) labels

/-- A prescribed family of affine checks defines an affine map on the entire cube. -/
noncomputable def checkMap {n b : ℕ} (checks : Fin b → Check n) : Word n →ᵃ[Bit] Word b :=
  AffineMap.pi fun j => (functional (checks j).2).toAffineMap +ᵥ
    AffineMap.const Bit (Word n) (checks j).1

theorem checkMap_apply {n b : ℕ} (checks : Fin b → Check n) (x : Word n) (j : Fin b) :
    checkMap checks x j=readCheck (checks j) x := by
  change parity (checks j).2 x+(checks j).1=(checks j).1+parity (checks j).2 x
  exact add_comm ..

/-- Every labeling of a binary affine basis extends to exactly one affine map. -/
theorem basis_extension {n b : ℕ} {ι : Type*} [Fintype ι]
    (B : AffineBasis ι Bit (V:=Word n) (Word n)) (labels : ι → Word b) :
    ∃! f : Word n →ᵃ[Bit] Word b, ∀ i,f (B i)=labels i := by
  obtain ⟨checks,values,_⟩:=basis_labels B labels
  have agrees (i : ι) : checkMap checks (B i)=labels i :=
    funext fun j => (checkMap_apply checks (B i) j).trans (values i j)
  exact ⟨checkMap checks,agrees,fun _ fits => affine_ext B (fun i => (fits i).trans (agrees i).symm)⟩

/-- At D=2^d, a fixed-length interpolated label distinguishes all D+1 inputs
exactly when it contains at least d+1 bits. -/
theorem length_iff {d b : ℕ} {ι : Type*} [Fintype ι] (states : ι → Word (2^d))
    (count : Fintype.card ι=2^d+1) (span : NoConstant states) :
    (∃ checks : Fin b → Check (2^d), Injective (fun i j => readCheck (checks j) (states i))) ↔ d<b := by
  classical
  have size : Fintype.card (Word b)=2^b := by simp [Word,ZMod.card]
  constructor
  · rintro ⟨checks,inj⟩
    have le:=Fintype.card_le_of_injective _ inj
    change Fintype.card ι≤Fintype.card (Word b) at le
    rw [count,size] at le
    exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^d<2^b)
  · intro room
    have le : Fintype.card ι≤Fintype.card (Word b) := by
      rw [count,size]
      exact Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) room)
    obtain ⟨emb⟩:=Function.Embedding.nonempty_iff_card_le.mpr le
    obtain ⟨checks,eq,_⟩:=unique_labels states count span (fun i => emb i)
    exact ⟨checks,fun {i j} h => emb.injective (funext (fun k => (eq i k).symm.trans ((congrFun h k).trans (eq j k))))⟩

/-- The checks attaining the minimum can use any of the D supplied raw coordinates. -/
theorem distinguishing {d : ℕ} {ι : Type*} [Fintype ι] (states : ι → Word (2^d))
    (count : Fintype.card ι=2^d+1) (span : NoConstant states) :
    ∃ checks : Fin (d+1) → Check (2^d),
      Injective (fun i j => readCheck (checks j) (states i)) :=
  (length_iff states count span).mpr (Nat.lt_succ_self d)

/-- If an admissible word is zero, its assigned label gives all affine offsets.
Giving it label zero therefore produces purely linear checks. -/
theorem offsets_at_origin {n b : ℕ} {ι : Type*} {states : ι → Word n}
    {labels : ι → Word b} (checks : Fin b → Check n)
    (fits : ∀ i j, readCheck (checks j) (states i)=labels i j)
    {i : ι} (origin : states i=0) (j : Fin b) : (checks j).1=labels i j := by
  simpa [origin,readCheck,parity] using fits i j

end PrimeFactors.AffineWordInterpolation
