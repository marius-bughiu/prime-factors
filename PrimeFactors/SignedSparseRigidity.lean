import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic

/-! A signed binary factor has no vanishing nonempty subsum when its bit
positions are distinct. At either extreme of two integral deformations the
coefficient of the product is the product of two such subsums. If all moving
coefficients vanish, both deformations are constant, and fixing a reference
position in each factor makes both constants zero. -/
namespace PrimeFactors.SignedSparseRigidity
open Finset

/-- The factor is indexed independently of its bit positions. -/
structure Digits (ι : Type*) where
  support : Finset ι
  exponent : ι → ℕ
  sign : ι → ℤ
  distinct : Set.InjOn exponent support
  signed : ∀ i∈support, sign i=1 ∨ sign i= -1

def Digits.term {ι : Type*} (P : Digits ι) (i : ι) : ℤ := P.sign i * 2^P.exponent i

/-- At the least exponent in a nonempty subsum the corresponding summand is
an odd multiple of that power of two, and every other summand is even after division. -/
theorem Digits.subsum_ne {ι : Type*} (P : Digits ι) {A : Finset ι} (sub : A⊆P.support)
    (present : A.Nonempty) : ∑ i∈A, P.term i ≠ 0 := by
  classical
  obtain ⟨m,hm,least⟩ := exists_min_image A P.exponent present
  let k := P.exponent m
  have rest : (2:ℤ)^(k+1) ∣ ∑ i∈A.erase m, P.term i := by
    apply dvd_sum
    intro i hi
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have unequal : P.exponent m ≠ P.exponent i := fun h => ne (P.distinct (sub hm) (sub mem) h).symm
    have gap : k+1≤P.exponent i := Nat.succ_le_of_lt (lt_of_le_of_ne (least i mem) unequal)
    exact dvd_mul_of_dvd_right (pow_dvd_pow (2:ℤ) gap) _
  intro zero
  have split := sum_erase_add A P.term hm
  have divTerm : (2:ℤ)^(k+1) ∣ P.term m := by
    rw [zero] at split
    rw [show P.term m= -(∑ i∈A.erase m, P.term i) by omega]
    exact dvd_neg.mpr rest
  have divSmall : (2:ℤ)^(k+1) ∣ 2^k := by
    rcases P.signed m (sub hm) with sign | sign <;>
      simpa only [Digits.term,sign,one_mul,neg_one_mul,dvd_neg] using divTerm
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℤ)<2) (Nat.lt_succ_self k)))
    (Int.le_of_dvd (by positivity) divSmall)

/-- Terms moving at signed speed `k` in the product of the deformed factors. -/
noncomputable def level {ι κ : Type*} (P : Digits ι) (Q : Digits κ) (u : ι → ℤ) (v : κ → ℤ) (k : ℤ) :=
  (P.support ×ˢ Q.support).filter fun z => u z.1+v z.2=k

/-- Laurent coefficient at integral speed `k`, expressed as a finite integer sum. -/
noncomputable def coefficient {ι κ : Type*} (P : Digits ι) (Q : Digits κ) (u : ι → ℤ) (v : κ → ℤ) (k : ℤ) : ℤ :=
  ∑ z∈level P Q u v k, P.term z.1*Q.term z.2

/-- At an extreme, the level set is the Cartesian product of the two extremal
fibers. Its coefficient cannot cancel, even if each fiber contains many terms. -/
private theorem extreme {ι κ : Type*} (P : Digits ι) (Q : Digits κ) (u : ι → ℤ) (v : κ → ℤ)
    {i : ι} {j : κ} (hi : i∈P.support) (hj : j∈Q.support)
    (rectangle : ∀ x∈P.support, ∀ y∈Q.support, u x+v y=u i+v j → u x=u i ∧ v y=v j) :
    coefficient P Q u v (u i+v j) ≠ 0 := by
  let A := P.support.filter fun x => u x=u i
  let B := Q.support.filter fun y => v y=v j
  have same : level P Q u v (u i+v j)=A ×ˢ B := by
    ext ⟨x,y⟩
    simp only [level,A,B,mem_product,mem_filter]
    constructor
    · rintro ⟨⟨hx,hy⟩,eq⟩
      obtain ⟨ex,ey⟩ := rectangle x hx y hy eq
      exact ⟨⟨hx,ex⟩,hy,ey⟩
    · rintro ⟨⟨hx,ex⟩,hy,ey⟩
      exact ⟨⟨hx,hy⟩,by rw [ex,ey]⟩
  rw [coefficient,same,sum_product' A B (fun x y => P.term x*Q.term y),←sum_mul_sum]
  exact mul_ne_zero (P.subsum_ne (filter_subset _ _) ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩)
    (Q.subsum_ne (filter_subset _ _) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩)

/-- The only unanchored deformation with constant product translates all row
heights by one common integer and all column heights by its negative. -/
theorem opposite_constants {ι κ : Type*} (P : Digits ι) (Q : Digits κ) (u : ι → ℤ) (v : κ → ℤ)
    (rows : P.support.Nonempty) (cols : Q.support.Nonempty)
    (constant : ∀ k : ℤ, k≠0 → coefficient P Q u v k=0) :
    ∃ c : ℤ, (∀ i∈P.support, u i=c) ∧ (∀ j∈Q.support, v j= -c) := by
  obtain ⟨i,hi,topU⟩ := exists_max_image P.support u rows
  obtain ⟨j,hj,topV⟩ := exists_max_image Q.support v cols
  obtain ⟨i',hi',lowU⟩ := exists_min_image P.support u rows
  obtain ⟨j',hj',lowV⟩ := exists_min_image Q.support v cols
  have high : u i+v j=0 := by
    by_contra nz
    apply extreme P Q u v hi hj _ (constant _ nz)
    intro x hx y hy eq
    have := topU x hx
    have := topV y hy
    omega
  have low : u i'+v j'=0 := by
    by_contra nz
    apply extreme P Q u v hi' hj' _ (constant _ nz)
    intro x hx y hy eq
    have := lowU x hx
    have := lowV y hy
    omega
  have := topU i' hi'
  have := topV j' hj'
  refine ⟨u i,?_,?_⟩
  · intro x hx
    have := topU x hx
    have := lowU x hx
    omega
  · intro y hy
    have := topV y hy
    have := lowV y hy
    omega

/-- Fixing one reference bit removes the common translation. -/
theorem product_rigid {ι κ : Type*} (P : Digits ι) (Q : Digits κ) (u : ι → ℤ) (v : κ → ℤ)
    {i₀ : ι} (hi₀ : i₀∈P.support) (cols : Q.support.Nonempty) (ui₀ : u i₀=0)
    (constant : ∀ k : ℤ, k≠0 → coefficient P Q u v k=0) :
    (∀ i∈P.support, u i=0) ∧ (∀ j∈Q.support, v j=0) := by
  obtain ⟨c,rows,columns⟩ := opposite_constants P Q u v ⟨i₀,hi₀⟩ cols constant
  have zero := (rows i₀ hi₀).symm.trans ui₀
  simpa only [zero,neg_zero] using And.intro rows columns

/-- Original product subtotal within one block of a supplied partition. -/
noncomputable def blockSum {ι κ β : Type*} [DecidableEq β] (P : Digits ι) (Q : Digits κ) (block : ι × κ → β) (h : β) : ℤ :=
  ∑ z∈(P.support ×ˢ Q.support).filter (fun z => block z=h), P.term z.1*Q.term z.2

/-- A common speed on each block and zero subtotal on each moving block force
a constant Laurent product. No minimality of the zero-sum blocks is required. -/
theorem blocks_constant {ι κ β : Type*} [DecidableEq β] (P : Digits ι) (Q : Digits κ)
    (u : ι → ℤ) (v : κ → ℤ) (block : ι × κ → β) (speed : β → ℤ)
    (homogeneous : ∀ z∈P.support ×ˢ Q.support, u z.1+v z.2=speed (block z))
    (balance : ∀ h : β, speed h≠0 → blockSum P Q block h=0) :
    ∀ k : ℤ, k≠0 → coefficient P Q u v k=0 := by
  intro k nonzero
  let all := P.support ×ˢ Q.support
  let B := (all.image block).filter fun h => speed h=k
  have same : level P Q u v k=all.filter (fun z => block z∈B) := by
    ext z
    simp only [level,B,mem_filter]
    constructor
    · rintro ⟨hz,eq⟩
      exact ⟨hz,mem_image_of_mem block hz,(homogeneous z hz).symm.trans eq⟩
    · rintro ⟨hz,_,eq⟩
      exact ⟨hz,(homogeneous z hz).trans eq⟩
  rw [coefficient,same,←sum_fiberwise_eq_sum_filter]
  apply sum_eq_zero
  intro h hh
  exact balance h (((mem_filter.mp hh).2).trans_ne nonzero)

/-- Relative-height constraints within a supplied partition imply rigidity.
A block meeting a target term has speed zero because target exponents are
fixed. Every other block has zero product subtotal by its original balance.
Only one factor reference needs to be fixed. -/
theorem partition_rigid {ι κ β γ : Type*} [DecidableEq β] (P : Digits ι) (Q : Digits κ)
    (u : ι → ℤ) (v : κ → ℤ) {i₀ : ι} (hi₀ : i₀∈P.support) (cols : Q.support.Nonempty)
    (ui₀ : u i₀=0) (block : ι × κ → β) (targets : Finset γ) (targetBlock : γ → β) (weight : γ → ℤ)
    (relative : ∀ z∈P.support ×ˢ Q.support, ∀ w∈P.support ×ˢ Q.support,
      block z=block w → u z.1+v z.2=u w.1+v w.2)
    (fixed : ∀ z∈P.support ×ˢ Q.support, ∀ g∈targets,
      block z=targetBlock g → u z.1+v z.2=0)
    (balanced : ∀ h, blockSum P Q block h = ∑ g∈targets.filter (fun g => targetBlock g=h), weight g) :
    (∀ i∈P.support, u i=0) ∧ (∀ j∈Q.support, v j=0) := by
  classical
  let Hit (h : β) := ∃ z∈P.support ×ˢ Q.support, block z=h
  let speed (h : β) := if hit : Hit h then u hit.choose.1+v hit.choose.2 else 0
  apply product_rigid P Q u v hi₀ cols ui₀
  apply blocks_constant P Q u v block speed
  · intro z hz
    have hit : Hit (block z) := ⟨z,hz,rfl⟩
    simpa only [speed,dif_pos hit] using relative z hz hit.choose hit.choose_spec.1 hit.choose_spec.2.symm
  · intro h nonzero
    have hit : Hit h := by by_contra absent; simp [speed,absent] at nonzero
    rw [balanced]
    apply sum_eq_zero
    intro g hg
    obtain ⟨mem,eq⟩ := mem_filter.mp hg
    exfalso
    apply nonzero
    simpa only [speed,dif_pos hit] using fixed hit.choose hit.choose_spec.1 g mem (hit.choose_spec.2.trans eq.symm)

end PrimeFactors.SignedSparseRigidity
