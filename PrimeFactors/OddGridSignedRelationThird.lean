import PrimeFactors.OddGridSignedRelation
import PrimeFactors.OddGridZeroSumThird
import PrimeFactors.OddPrefixQuarterCollision

/-! Any four-term signed relation between two inequivalent equal-product
rows guarantees an actual discrepancy inside the ceiling first third. -/
namespace PrimeFactors.OddGridSignedRelationThird

open Finset OddPrefixShiftKernel OddGridSignedRelation

private abbrev U (d : ℕ) := (ZMod d)ˣ

private def Diff {d : ℕ} (a b c e : U d) (j : ZMod d) :=
  column a j+column b j≠column c j+column e j

private def Result {d : ℕ} [Fact d.Prime] (a b c e : U d) : Prop :=
  d-1≤3*(univ.filter fun j => column a j+column b j≠column c j+column e j).card ∧
  ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ Diff a b c e j

private theorem transport {d : ℕ} [Fact d.Prime] {a b c e x y z w : U d}
    (eq : ∀j, Diff a b c e j ↔ Diff x y z w j) (h : Result a b c e) : Result x y z w := by
  obtain ⟨count,j,jp,jt,hj⟩ := h
  have same : (univ.filter (fun j => column a j+column b j≠column c j+column e j))=
      univ.filter (fun j => column x j+column y j≠column z j+column w j) := by
    ext j; simp only [mem_filter,mem_univ,true_and]; exact eq j
  rw [same] at count
  exact ⟨count,j,jp,jt,(eq _).mp hj⟩

/-- The count is for all residues, including the agreeing zero site. The
separating site is a positive integer in the initial interval. -/
theorem separation {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : U d)
    (product : a.val*b.val=c.val*e.val) (inequiv : ¬Equivalent a.val b.val c.val e.val)
    (relation : Relation a.val b.val c.val e.val) :
    d-1≤3*(univ.filter fun j => column a j+column b j≠column c j+column e j).card ∧
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column a (j:ZMod d)+column b j≠column c j+column e j := by
  change Result a b c e
  have three (x y z w : U d) (s : x.val+y.val+z.val=w.val) : Result x y z w :=
    ⟨OddGridZeroSumThird.one_vs_three_count odd x y z w s,OddGridZeroSumThird.one_vs_three odd x y z w s⟩
  rcases (classify product relation).resolve_left inequiv with s|s|s|s
  · apply transport (h:=three c e b a (by linear_combination -s))
    intro j; unfold Diff; rw [add_comm (column b j) (column a j)]; exact ne_comm
  · apply transport (h:=three c e a b (by linear_combination -s))
    intro j; exact ne_comm
  · apply transport (h:=three a b e c (by linear_combination -s))
    intro j; unfold Diff; rw [add_comm (column e j) (column c j)]
  · exact three a b c e s.symm

open OddPrefixQuarterCollision (measured)
open private PrimeFactors.OddPrefixQuarterCollision.floors from PrimeFactors.OddPrefixQuarterCollision

/-- Two selected prime products share a changing sequence of actual inclusive
Jacobi-prefix parities through site 21. Their four endings satisfy 4+6+2=12. -/
theorem measured_control : 1289*1291=1664099 ∧ 1801*1811=3261611 ∧
    1664099%514=281 ∧ 3261611%514=281 ∧
    1289%257=4 ∧ 1291%257=6 ∧ 1801%257=2 ∧ 1811%257=12 ∧
    (∀j : Fin 22, measured 257 1664099 j=measured 257 3261611 j) ∧
    measured 257 1664099 1=1 ∧ measured 257 1664099 2=0 ∧
    measured 257 1664099 22=0 ∧ measured 257 3261611 22=1 ∧
    22*1664099/257=142452 ∧ 22*3261611/257=279204 := by
  have left (j : ℕ) : measured 257 1664099 j=PrimeFactors.OddPrefixQuarterCollision.floors 1289 1291 257 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=1289) (q:=1291) (by norm_num) (by norm_num) (by decide) j 257
  have right (j : ℕ) : measured 257 3261611 j=PrimeFactors.OddPrefixQuarterCollision.floors 1801 1811 257 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=1801) (q:=1811) (by norm_num) (by norm_num) (by decide) j 257
  simp only [left,right]; decide +kernel

end PrimeFactors.OddGridSignedRelationThird
