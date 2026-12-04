import PrimeFactors.SignedSparseExponentConstraints

/-! # Counting anchored signed-sparse exponent assignments

For a fixed signed target, each product occurrence and target occurrence
records a minimum-height occurrence of its block and its nonnegative offset
from that minimum. The alphabet and code length depend only on the digit
counts. Choosing a partition for each true assignment gives an injection,
even when the two factors' signs are unspecified. -/

namespace PrimeFactors.SignedSparseCodeBound

open Finset SignedSparseExponentConstraints SignedSparseRigidity

variable {γ : Type*} {k l : ℕ}

abbrev Assignment (k l : ℕ) := (Fin k → ℕ) × (Fin l → ℕ)

noncomputable def occurrences (k l : ℕ) (G : Finset γ) : Finset (Atom (Fin k) (Fin l) γ) :=
  (univ : Finset (Fin k × Fin l)).disjSum G

abbrev Code (k l : ℕ) (G : Finset γ) :=
  ↥(occurrences k l G) → ↥(occurrences k l G) × Fin (max 1 (k*l+G.card-1))

theorem code_count (k l : ℕ) (G : Finset γ) :
    Nat.card (Code k l G) = ((k*l+G.card)*max 1 (k*l+G.card-1))^(k*l+G.card) := by
  classical
  simp [Code, Nat.card_eq_fintype_card, Fintype.card_fun, occurrences]

/-- Exponents are labelled. Distinctness within each factor, unit signs, and
the exact multiplication identity are supplied by the two digit witnesses. -/
def Realizes (R : Digits γ) (x : Assignment k l) : Prop :=
  ∃ (P : Digits (Fin k)) (Q : Digits (Fin l)),
    P.support=univ ∧ Q.support=univ ∧ P.exponent=x.1 ∧ Q.exponent=x.2 ∧
    (∑ i∈P.support, P.term i)*(∑ j∈Q.support, Q.term j)=∑ g∈R.support, R.term g

private def value (R : Digits γ) (x : Assignment k l) :=
  proposed (fun i => (x.1 i : ℤ)) (fun j => (x.2 j : ℤ)) R

/-- Each position specifies a reference occurrence and an offset above it. -/
def Fits (R : Digits γ) (x : Assignment k l) (C : Code k l R.support) : Prop :=
  ∀ u, value R x u.val = value R x (C u).1.val + ((C u).2.val : ℤ)

/-- Every true assignment has a code for which the anchor determines the
unique solution. A competing array need not itself have a signed witness. -/
theorem exists_unique_code (R : Digits γ) (x : Assignment k l)
    (i₀ : Fin k) (j₀ : Fin l) (trueProduct : Realizes R x) :
    ∃ C : Code k l R.support, Fits R x C ∧
      ∀ y : Assignment k l, y.1 i₀=x.1 i₀ → Fits R y C → y=x := by
  classical
  obtain ⟨P,Q,hP,hQ,eP,eQ,product⟩ := trueProduct
  obtain ⟨B,part⟩ := exists_blocks P Q R product
  let A := occurrences k l R.support
  have allTerms : terms P Q R=A := by simp [A,terms,occurrences,hP,hQ]
  have member {b u} (hb : b∈B) (hu : u∈b) : u∈A := by
    rw [←allTerms, ←part.cover]
    exact mem_biUnion.mpr ⟨b,hb,hu⟩
  have belongs (u : ↥A) : ∃ b : ↥B, u.val∈b.val := by
    have hu : u.val∈B.biUnion id := by simpa only [part.cover,allTerms] using u.property
    obtain ⟨b,hb,hu⟩ := mem_biUnion.mp hu
    exact ⟨⟨b,hb⟩,hu⟩
  let block (u : ↥A) := (belongs u).choose
  have block_eq (u : ↥A) (b : ↥B) (hu : u.val∈b.val) : block u=b := by
    apply Subtype.ext
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (part.disjoint (block u).property b.property ne) (belongs u).choose_spec hu
  let H := height P Q R
  have minimum (b : ↥B) : ∃ u∈b.val, ∀ w∈b.val, H u≤H w :=
    b.val.exists_min_image H (part.minimal b.val b.property).1
  let root (b : ↥B) := (minimum b).choose
  have inside (b : ↥B) : root b∈b.val := (minimum b).choose_spec.1
  have least (u : ↥A) : H (root (block u))≤H u.val :=
    (minimum (block u)).choose_spec.2 u.val (belongs u).choose_spec
  have bound (u : ↥A) : H u.val-H (root (block u))<max 1 (k*l+R.support.card-1) := by
    have h := part.global_span (block u).property (inside (block u)) (belongs u).choose_spec
    change H u.val-H (root (block u))≤_ at h
    simp [hP,hQ] at h
    omega
  let C : Code k l R.support := fun u =>
    (⟨root (block u),member (block u).property (inside (block u))⟩,
      ⟨H u.val-H (root (block u)),bound u⟩)
  have actual (u : Atom (Fin k) (Fin l) γ) : value R x u=(H u : ℤ) := by
    cases u <;> simp [value,proposed,H,height,eP,eQ]
  refine ⟨C,?_,?_⟩
  · intro u
    rw [actual,actual]
    change (H u.val:ℤ)=H (root (block u))+((H u.val-H (root (block u)):ℕ):ℤ)
    have h := least u
    omega
  · intro y fixed fits
    have offsets : Preserves P Q R B (fun i => (y.1 i:ℤ)) (fun j => (y.2 j:ℤ)) := by
      apply (preserves_iff_root root inside _ _).mpr
      intro b u hu
      let z : ↥A := ⟨u,member b.property hu⟩
      have eq := fits z
      change value R y u=value R y (root (block z))+((H u-H (root (block z)):ℕ):ℤ) at eq
      rw [block_eq z b hu] at eq
      change value R y u-value R y (root b)=(H u:ℤ)-H (root b)
      have := (minimum b).choose_spec.2 u hu
      change H (root b)≤H u at this
      omega
    obtain ⟨rows,cols⟩ := part.unique_assignment _ _ (i₀:=i₀) (by simp [hP])
      ⟨j₀,by simp [hQ]⟩ (by simp [fixed,eP]) offsets
    apply Prod.ext
    · funext i
      exact_mod_cast (eP ▸ rows i (by simp [hP]))
    · funext j
      exact_mod_cast (eQ ▸ cols j (by simp [hQ]))

/-- One exponent on the first factor is anchored at the public value `a`. -/
abbrev Solutions (R : Digits γ) (i₀ : Fin k) (a : ℕ) (l : ℕ) :=
  {x : Assignment k l // Realizes R x ∧ x.1 i₀=a}

noncomputable def encode (R : Digits γ) (i₀ : Fin k) (j₀ : Fin l) (a : ℕ) :
    Solutions R i₀ a l ↪ Code k l R.support where
  toFun x := (exists_unique_code R x.val i₀ j₀ x.property.1).choose
  inj' := by
    intro x y he
    have hx := (exists_unique_code R x.val i₀ j₀ x.property.1).choose_spec
    have hy := (exists_unique_code R y.val i₀ j₀ y.property.1).choose_spec
    change (exists_unique_code R x.val i₀ j₀ x.property.1).choose =
      (exists_unique_code R y.val i₀ j₀ y.property.1).choose at he
    apply Subtype.ext
    exact (hx.2 y.val (y.property.2.trans x.property.2.symm) (he.symm ▸ hy.1)).symm

/-- Both finiteness and the explicit bound hold over all choices of factor
signs and all widths, for each fixed target and labelled anchor. -/
theorem population (R : Digits γ) (i₀ : Fin k) (j₀ : Fin l) (a : ℕ) :
    Finite (Solutions R i₀ a l) ∧ Nat.card (Solutions R i₀ a l) ≤
      ((k*l+R.support.card)*max 1 (k*l+R.support.card-1))^(k*l+R.support.card) := by
  classical
  let f := encode R i₀ j₀ a
  refine ⟨Finite.of_injective f f.injective,?_⟩
  rw [←code_count]
  exact Nat.card_le_card_of_injective f f.injective

/-- Even allowing all binary sign patterns on each admitted array bounds
the count of complete labelled signed records by an additional factor
`2^(k+l)`. Some such patterns need not give the target product. -/
theorem signed_records (R : Digits γ) (i₀ : Fin k) (j₀ : Fin l) (a : ℕ) :
    Nat.card (Solutions R i₀ a l × ((Fin k → Bool) × (Fin l → Bool))) ≤
      ((k*l+R.support.card)*max 1 (k*l+R.support.card-1))^(k*l+R.support.card) * 2^(k+l) := by
  classical
  obtain ⟨finite,bound⟩ := population R i₀ j₀ a
  letI := Fintype.ofFinite (Solutions R i₀ a l)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, pow_add]
  simpa only [Nat.card_eq_fintype_card, pow_add] using Nat.mul_le_mul_right (2^k*2^l) bound

end PrimeFactors.SignedSparseCodeBound
