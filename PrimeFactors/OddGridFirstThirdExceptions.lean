import PrimeFactors.OddGridSplitResonances
import PrimeFactors.OddGridBilinearRankBridge
import PrimeFactors.NormalizedRowExceptionBudget

/-! A bound independent of the prime width on the number of ordered first
endings that can share a complete first-third word with an inequivalent rival. -/
namespace PrimeFactors.OddGridFirstThirdExceptions

open Finset BilinearRelationIntersection BilinearRelationMenu OddGridBilinearRankBridge
open OddGridRankOneSpectrum OddGridPairResonances OddGridSplitResonances OddPrefixShiftKernel
open NormalizedRowExceptionBudget
open scoped Classical

variable {d : ℕ} [Fact d.Prime]

private theorem at_shape (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (i j k m : Mode) (hit : frequency a.val c.val (i,k)+frequency b.val e.val (j,m)=0) :
    eval (form d ![i,j,k,m]) (c.val/a.val) (e.val/a.val)=0 := by
  apply (ShortOddBilinearRelations.normalize _ a.ne_zero prod).mp
  dsimp [form,ShortOddBilinearRelations.reduce,integerForm,frequency,first,second] at *
  linear_combination hit

private theorem vertical (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (all : ∀ F∈menu d, eval F (c.val/a.val) (e.val/a.val)=0 → ∀ y,eval F (c.val/a.val) y=0) :
    Split a.val b.val c.val e.val := by
  intro i j k m h
  have zero := all _ (mem_image_of_mem _ (mem_univ ![i,j,k,m])) (at_shape a b c e prod i j k m h) 0
  simp only [eval,mul_zero,add_zero] at zero
  have scaled := congrArg (·*a.val) zero
  dsimp [form,ShortOddBilinearRelations.reduce,integerForm] at scaled
  field_simp [a.ne_zero] at scaled
  dsimp only [frequency,first,second]
  linear_combination scaled

private theorem horizontal (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (all : ∀ F∈menu d, eval F (c.val/a.val) (e.val/a.val)=0 → ∀ x,eval F x (e.val/a.val)=0) :
    Split a.val b.val e.val c.val := by
  intro i j k m h
  have flip : frequency a.val c.val (i,m)+frequency b.val e.val (j,k)=0 := by
    dsimp only [frequency,first,second] at *; linear_combination h
  have zero := all _ (mem_image_of_mem _ (mem_univ ![i,j,m,k])) (at_shape a b c e prod i j m k flip) 0
  simp only [eval,mul_zero,zero_mul,add_zero] at zero
  have scaled := congrArg (·*a.val) zero
  dsimp [form,ShortOddBilinearRelations.reduce,integerForm] at scaled
  field_simp [a.ne_zero] at scaled
  dsimp only [frequency,first,second]
  linear_combination scaled

/-- An equal initial word supplies an independent pair of short relations,
and the entire family through that point cannot share either coordinate line. -/
theorem exceptional (large : 1250<d) (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (diff : ¬Equivalent a.val b.val c.val e.val)
    (same : ∀ j : ℕ, 0<j → j≤(d+2)/3 → column a (j:ZMod d)+column b j=column c j+column e j) :
    Exceptional (menu d) (shape a.val c.val e.val) := by
  have odd := (Fact.out : d.Prime).odd_of_ne_two (by omega)
  refine ⟨collision_rank odd (by omega) a b c e prod diff same,?_,?_⟩
  · by_contra! no
    have split := vertical a b c e prod no
    obtain ⟨j,hj,bound,ne⟩ := first_third odd large a b c e prod diff split
    exact ne (same j hj bound)
  · by_contra! no
    have split := horizontal a b c e prod no
    have prod' := prod.trans (mul_comm ..)
    have diff' : ¬Equivalent a.val b.val e.val c.val := by
      rintro (eq|eq|eq|eq)
      · exact diff (Or.inr (Or.inl eq))
      · exact diff (Or.inl eq)
      · exact diff (Or.inr (Or.inr (Or.inr eq)))
      · exact diff (Or.inr (Or.inr (Or.inl eq)))
    obtain ⟨j,hj,bound,ne⟩ := first_third odd large a b e c prod' diff' split
    exact ne ((same j hj bound).trans (add_comm ..))

/-- The ceiling is absolute. It applies for each nonzero public product
residue at every prime width above 1250, including adversarial residues. -/
theorem count (large : 1250<d) {n : ZMod d} (np : n≠0) :
    (ambiguous n).card≤2*26^4*(26^4-1) := by
  let B:=univ.filter (Exceptional (menu d))
  have lift := ambiguous_count np B (fun a b c e ab ce diff word=>
    mem_filter.mpr ⟨mem_univ _,exceptional large a b c e (ab.trans ce.symm) diff word⟩)
  have bound := BilinearRelationMenu.count (menu d) B (fun _ hz=>(mem_filter.mp hz).2)
  have size := BilinearRelationMenu.menu_size (R:=25) (menu d) menu_data
  have maxSize : (menu d).card≤26^4 := by simpa using size
  have pairs := Nat.choose_le_choose 2 maxSize
  calc _ ≤ 2*B.card := lift
       _ ≤ 2*(2*(26^4).choose 2) := Nat.mul_le_mul_left 2 (bound.trans (Nat.mul_le_mul_left 2 pairs))
       _ = _ := by rw [Nat.choose_two_right]; decide +kernel

end PrimeFactors.OddGridFirstThirdExceptions
