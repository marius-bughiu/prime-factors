import PrimeFactors.OddGridFirstThirdExceptions
import PrimeFactors.ShortOddProductProjection

/-! A public catalog of bounded integral polynomials containing all first
endings of inequivalent unit pairs with the same ceiling-third word. -/
namespace PrimeFactors.OddGridFirstThirdQuartics

open Finset BilinearRelationIntersection BilinearRelationMenu BilinearProductProjection
open ShortOddProductProjection OddGridBilinearRankBridge NormalizedRowExceptionBudget OddPrefixShiftKernel
open scoped Classical

abbrev Row := Fin 4 → OddGridRankOneSpectrum.Mode

variable {d : ℕ} [Fact d.Prime]

noncomputable def entry (d : ℕ) [Fact d.Prime] (f g : Row) : Coeffs ℤ :=
  integral (select (chart (form d f) (form d g))) (integerForm f) (integerForm g)

/-- Entries that reduce to zero are discarded. The catalog depends only on
the prime width, and uses no measured readings or candidate endings. -/
noncomputable def catalog (d : ℕ) [Fact d.Prime] : Finset (Coeffs ℤ) :=
  ((univ : Finset (Row × Row)).image (fun fg=>entry d fg.1 fg.2)).filter
    (fun c=>Nonzero (castCoeffs (K:=ZMod d) c))

private theorem mem_catalog {c : Coeffs ℤ} : c∈catalog d ↔
    (∃f g : Row,entry d f g=c) ∧ Nonzero (castCoeffs (K:=ZMod d) c) := by
  simp only [catalog,mem_filter,mem_image,mem_univ,true_and,Prod.exists]

attribute [local irreducible] catalog

private theorem cap (mode : BilinearProductProjection.Mode) (f g : Row) :
    let c:=integral mode (integerForm f) (integerForm g)
    |c.c|≤390625 ∧ |c.b|≤1171875 ∧ |c.a|≤390625 := by
  have h:=ShortOddProductProjection.heights (short f) (short g) (odd_entries f) (odd_entries g) mode
  cases mode <;> dsimp only at h ⊢ <;> norm_num at h <;> obtain ⟨C,B,A⟩:=h <;> first
    | exact ⟨C,B,A⟩
    | rw [A,abs_zero];omega

theorem bounded {c : Coeffs ℤ} (hc : c∈catalog d) :
    |c.c|≤390625 ∧ |c.b|≤1171875 ∧ |c.a|≤390625 := by
  obtain ⟨f,g,rfl⟩:=((mem_catalog (d:=d) (c:=c)).mp hc).1
  exact cap (select (chart (form d f) (form d g))) f g

/-- Every actual collision lands on a nonzero polynomial in this catalog.
The converse would require equality of the original readings. -/
theorem collision (large : 1250<d) (a b c e : (ZMod d)ˣ) {n : ZMod d}
    (ab : a.val*b.val=n) (ce : c.val*e.val=n) (diff : ¬Equivalent a.val b.val c.val e.val)
    (same : ∀j : ℕ,0<j → j≤(d+2)/3 → column a (j:ZMod d)+column b j=column c j+column e j) :
    ∃ C∈catalog d,raw (castCoeffs C) n a.val=0 := by
  obtain ⟨F,hF,G,hG,hit⟩:=select_pair (OddGridFirstThirdExceptions.exceptional large a b c e (ab.trans ce.symm) diff same)
  obtain ⟨f,_,rfl⟩:=mem_image.mp hF;obtain ⟨g,_,rfl⟩:=mem_image.mp hG
  have two : (2:ZMod d)≠0:=by
    intro eq
    have div : d∣2:=(ZMod.natCast_zmod_eq_zero_iff_dvd 2 d).mp (by exact_mod_cast eq)
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega)) div
  have prod : a.val^2*((c.val/a.val)*(e.val/a.val))=n:=by rw [←ce];field_simp [a.ne_zero];ring
  obtain ⟨nz,root⟩:=raw_constraint (odd_entries f) (odd_entries g) two hit prod
  exact ⟨entry d f g,(mem_catalog (d:=d) (c:=entry d f g)).mpr ⟨⟨f,g,rfl⟩,nz⟩,root⟩

end PrimeFactors.OddGridFirstThirdQuartics
