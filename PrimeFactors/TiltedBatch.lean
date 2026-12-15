import PrimeFactors.TiltedTraceBand

/-! No direct comparison of all pairs is needed when every small
positive power of the stride base differs from one by a unit.
The conclusions concern the algebra of the product tree. -/
namespace PrimeFactors.TiltedBatch
open TraceFoldedRight Finset Polynomial

private theorem ordered {F : Type*} [Field F] {v : Fˣ} {i j H : ℕ}
    (clear : ∀ h : ℕ, 0 < h → h ≤ 2*H → v^h ≠ 1)
    (lt : i < j) (hj : j < H) : trace 1 (v^i) ≠ trace 1 (v^j) := by
  intro same
  rcases (field_match ..).mp same with eq|eq
  · apply clear (j-i) (by omega) (by omega)
    apply mul_left_cancel (a:=v^i)
    rw [←pow_add,Nat.add_sub_of_le lt.le,mul_one,eq]
  · exact clear (i+j) (by omega) (by omega) ((pow_add v i j).trans eq)

/-- Integer indices in the stored half-table are unique even after projection
to either prime. Otherwise either the sum or the difference of two indices
would give a short positive return. -/
theorem unique {F : Type*} [Field F] {v : Fˣ} {H : ℕ}
    (clear : ∀ h : ℕ, 0 < h → h ≤ 2*H → v^h ≠ 1) :
    Set.InjOn (fun i : ℕ => trace 1 (v^i)) (Set.Iio H) := by
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|l|l
  · exact (ordered clear l hj eq).elim
  · exact l
  · exact (ordered clear l hi eq.symm).elim

variable {N p : ℕ} [Fact p.Prime]

noncomputable def baby (v : (ZMod N)ˣ) (i : ℕ) := trace 1 (v^i)

/-- The clear branch needs only gcds against the public product. -/
theorem injective_after_cast (f : ZMod N →+* ZMod p) {v : (ZMod N)ˣ} {H : ℕ}
    (clear : ∀ h : ℕ, 0 < h → h ≤ 2*H → IsUnit (((v^h : (ZMod N)ˣ):ZMod N)-1)) :
    Set.InjOn (fun i : ℕ => f (baby v i)) (Set.Iio H) := by
  let w := Units.map f.toMonoidHom v
  have high : ∀ h : ℕ, 0 < h → h ≤ 2*H → w^h ≠ 1 := by
    intro h pos bound bad
    have hu := (clear h pos bound).map f
    rw [map_sub,map_one] at hu
    apply (isUnit_iff_ne_zero.mp hu)
    apply sub_eq_zero.mpr
    change (↑(Units.map f.toMonoidHom (v^h)) : ZMod p) = 1
    rw [map_pow, show Units.map f.toMonoidHom v = w from rfl,bad,Units.val_one]
  have commute (i : ℕ) : f (baby v i) = trace 1 (w^i) := by
    dsimp [w]
    rw [←map_pow]
    simp [baby,trace]
  intro i hi j hj eq
  change f (baby v i) = f (baby v j) at eq
  rw [commute,commute] at eq
  exact unique high hi hj eq

/-- Each different unmatched row contributes one linear factor. -/
noncomputable def batch (A B : Finset (ZMod N)) : (ZMod N)[X] :=
  ∏ y ∈ A \ B, (X-C y)

/-- No global match can hide the genuine local match. Either the matching
row has exactly the right stored index, or the leftover polynomial vanishes
at that index after reduction to the prime. -/
theorem lookup (f : ZMod N →+* ZMod p) {v : (ZMod N)ˣ} {H i : ℕ}
    (clear : ∀ h : ℕ, 0 < h → h ≤ 2*H → IsUnit (((v^h : (ZMod N)ˣ):ZMod N)-1))
    (inside : i < H) {A : Finset (ZMod N)} {g : ZMod N} (row : g ∈ A)
    (hit : f g = f (baby v i)) :
    let B := (range H).image (baby v)
    (g = baby v i ∧ ∀ j < H, g = baby v j → j=i) ∨
      ¬ IsUnit ((batch A B).eval (baby v i)) := by
  intro B
  have only (j : ℕ) (hj : j < H) (eq : g = baby v j) : j = i :=
    injective_after_cast f clear hj inside ((congrArg f eq.symm).trans hit)
  by_cases mem : g ∈ B
  · obtain ⟨j,hj,hg⟩ := mem_image.mp mem
    obtain rfl := only j (mem_range.mp hj) hg.symm
    exact Or.inl ⟨hg.symm,only⟩
  right
  intro u
  apply isUnit_iff_ne_zero.mp (u.map f)
  rw [batch,eval_prod,map_prod]
  apply prod_eq_zero (mem_sdiff.mpr ⟨row,mem⟩)
  simp [hit]

/-- At any flagged evaluation, one scan of the unmatched rows gives a
nonzero nonunit difference. This includes a gcd equal to the full input. -/
theorem refine_once [NeZero N] {A B : Finset (ZMod N)} {x : ZMod N} (mem : x ∈ B)
    (bad : ¬ IsUnit ((batch A B).eval x)) :
    ∃ y ∈ A \ B, 1 < (x-y).val.gcd N ∧ (x-y).val.gcd N < N := by
  rw [batch,eval_prod] at bad
  simp only [eval_sub,eval_X,eval_C] at bad
  have found : ∃ y ∈ A \ B, ¬IsUnit (x-y) := by
    by_contra! h
    exact bad (IsUnit.prod_iff.mpr h)
  obtain ⟨y,hy,hu⟩ := found
  have ne : x-y ≠ 0 := sub_ne_zero.mpr (fun e => (mem_sdiff.mp hy).2 (e ▸ mem))
  have pos : 0 < (x-y).val := Nat.pos_of_ne_zero (fun e => ne ((ZMod.val_eq_zero _).mp e))
  have one : (x-y).val.gcd N ≠ 1 := by
    intro co
    apply hu
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (show (x-y).val.Coprime N from co)
  refine ⟨y,hy,?_,(Nat.le_of_dvd pos (Nat.gcd_dvd_left ..)).trans_lt (ZMod.val_lt _)⟩
  have := Nat.gcd_pos_of_pos_left N pos
  omega

end PrimeFactors.TiltedBatch
