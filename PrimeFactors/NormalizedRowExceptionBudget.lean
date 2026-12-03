import PrimeFactors.OddGridSignedRelationThird
import PrimeFactors.OddGridHarmonicExceptions

/-! Passing from exceptional normalized comparisons to exceptional true
endings at a prescribed public product costs at most two square roots. -/
namespace PrimeFactors.NormalizedRowExceptionBudget

open Finset OddPrefixShiftKernel
open scoped Classical

/-- The two rival coordinates relative to the first coordinate in the true pair. -/
def shape {F : Type*} [Field F] (a c e : F) := (c/a,e/a)

/-- The public product determines the squared first ending once the normalized
rival shape is known. Shapes with a zero coordinate give no positive-unit rows. -/
noncomputable def preimages {F : Type*} [Field F] [Fintype F] (n : F) (B : Finset (F×F)) :=
  B.biUnion fun z => univ.filter fun a => (z.1*z.2)*a^2=n

theorem shape_mem {F : Type*} [Field F] [Fintype F] {a c e n : F} (an : a≠0)
    (product : c*e=n) {B : Finset (F×F)} (h : shape a c e∈B) : a∈preimages n B := by
  refine mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  dsimp only [shape,Prod.fst,Prod.snd]; rw [←product]; field_simp [sq]

/-- No assumption about how the input shape list was obtained. -/
theorem preimage_count {F : Type*} [Field F] [Fintype F] {n : F} (np : n≠0) (B : Finset (F×F)) :
    (preimages n B).card≤2*B.card := by
  have one (z : F×F) : (univ.filter fun a : F => (z.1*z.2)*a^2=n).card≤2 := by
    have bound := OddGridHarmonicExceptions.quadratic_bound (z.1*z.2) 0 (-n)
      (Or.inr (Or.inr (neg_ne_zero.mpr np)))
    simpa only [zero_mul,add_zero,←sub_eq_add_neg,sub_eq_zero] using bound
  calc
    _ ≤ ∑ z∈B,(univ.filter fun a : F => (z.1*z.2)*a^2=n).card := card_biUnion_le
    _ ≤ ∑ _z∈B,2 := sum_le_sum (fun z _ => one z)
    _ = _ := by simp [Nat.mul_comm]

variable {d : ℕ} [Fact d.Prime]

/-- A raw first ending counts once if its row has even one inequivalent
rival with the same product and the same entire initial word. -/
noncomputable def ambiguous (n : ZMod d) := univ.filter fun x : ZMod d =>
  ∃ a b c e : (ZMod d)ˣ, a.val=x ∧ a.val*b.val=n ∧ c.val*e.val=n ∧
    ¬Equivalent a.val b.val c.val e.val ∧ ∀ j : ℕ, 0<j → j≤(d+2)/3 →
      column a (j:ZMod d)+column b j=column c j+column e j

theorem ambiguous_count {n : ZMod d} (np : n≠0) (B : Finset (ZMod d×ZMod d))
    (covers : ∀ a b c e : (ZMod d)ˣ, a.val*b.val=n → c.val*e.val=n →
      ¬Equivalent a.val b.val c.val e.val →
      (∀ j : ℕ, 0<j → j≤(d+2)/3 → column a (j:ZMod d)+column b j=column c j+column e j) →
      shape a.val c.val e.val∈B) : (ambiguous n).card≤2*B.card := by
  apply le_trans (card_le_card (t:=preimages n B) ?_) (preimage_count np B)
  rintro x hx
  obtain ⟨_,a,b,c,e,rfl,ab,ce,neq,word⟩ := mem_filter.mp hx
  exact shape_mem a.ne_zero ce (covers a b c e ab ce neq word)

end PrimeFactors.NormalizedRowExceptionBudget
