import PrimeFactors.OddGridOddShiftDistance
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! Initial-third separation when one unit ending equals the sum of the
other three. Cauchy–Davenport bounds the middle class of a four-term
zero-sum sequence along the full prime grid. -/
namespace PrimeFactors.OddGridZeroSumThird

open Finset OddPrefixShiftKernel
open scoped Classical Pointwise

abbrev U (d : ℕ) := (ZMod d)ˣ

/-- Sum of the four ordinary representatives at the common multiplier j. -/
noncomputable def mass {d : ℕ} (a : Fin 4 → U d) (j : ZMod d) : ℕ :=
  ∑ i, (j*(a i).val).val

private noncomputable def level {d : ℕ} [NeZero d] (a : Fin 4 → U d) (v : ℕ) :=
  univ.filter fun j : ZMod d => mass a j=v

private theorem level_mem {d : ℕ} [NeZero d] {a : Fin 4→U d} {j : ZMod d} {v : ℕ} :
    j∈level a v ↔ mass a j=v := by simp [level]

private theorem zero {d : ℕ} (a : Fin 4→U d) : mass a 0=0 := by simp [mass]

private theorem mass_lt {d : ℕ} [NeZero d] (a : Fin 4→U d) (j : ZMod d) :
    mass a j<4*d := by
  simp only [mass,Fin.sum_univ_four]
  have h (i : Fin 4) := (j*(a i).val).val_lt
  have ha:=h 0; have hb:=h 1; have hc:=h 2; have he:=h 3
  omega

private theorem flip {d : ℕ} [Fact d.Prime] (a : Fin 4→U d) {j : ZMod d} (nz : j≠0) :
    mass a (-j)+mass a j=4*d := by
  have one (i : Fin 4) : ((-j)*(a i).val).val+(j*(a i).val).val=d := by
    haveI : NeZero (j*(a i).val) := ⟨mul_ne_zero nz (a i).ne_zero⟩
    rw [neg_mul,ZMod.val_neg_of_ne_zero,Nat.sub_add_cancel (j*(a i).val).val_lt.le]
  simp only [mass,Fin.sum_univ_four]
  linarith only [one 0,one 1,one 2,one 3]

private theorem cases_mass {d : ℕ} [Fact d.Prime] (a : Fin 4→U d) (rel : ∑ i,(a i).val=0)
    (j : ZMod d) : j=0 ∨ mass a j=d ∨ mass a j=2*d ∨ mass a j=3*d := by
  by_cases nz : j=0
  · exact Or.inl nz
  have div : d∣mass a j := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp (by
    simp only [mass,Nat.cast_sum,ZMod.natCast_zmod_val,←mul_sum,rel,mul_zero])
  obtain ⟨k,eq⟩ := div
  have pos : 0<mass a j := by
    have h := flip a nz
    have room := mass_lt a (-j)
    omega
  have room := mass_lt a j
  have cap : k<4 := by
    rw [eq,Nat.mul_comm 4] at room
    exact Nat.lt_of_mul_lt_mul_left room
  have kp : k≠0 := by intro z; simp [eq,z] at pos
  rcases (show k=1 ∨ k=2 ∨ k=3 by omega) with h|h|h <;> simp [eq,h,Nat.mul_comm]

private theorem subadd {d : ℕ} (a : Fin 4→U d) (i j : ZMod d) :
    mass a (i+j)≤mass a i+mass a j := by
  simp only [mass,add_mul,←sum_add_distrib]
  exact sum_le_sum fun t _ => ZMod.val_add_le ..

/-- For four units adding to zero, at least one third of the nonzero
multipliers have sum of least representatives exactly 2d. -/
theorem age_two {d : ℕ} [prime : Fact d.Prime] (a : Fin 4→U d) (rel : ∑ i,(a i).val=0) :
    d-1≤3*(level a (2*d)).card := by
  let P := level a d
  let M := level a (2*d)
  let A := insert 0 P
  let C := P.image Neg.neg
  have dp := prime.out.pos
  have not0 : 0∉P := by change 0∉level a d; rw [level_mem,zero]; omega
  have cardA : A.card=P.card+1 := card_insert_of_not_mem not0
  have cardC : C.card=P.card := card_image_of_injective _ neg_injective
  have c_mass (j : ZMod d) (h : j∈C) : mass a j=3*d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have nz : i≠0 := by rintro rfl; exact not0 hi
    have one := level_mem.mp hi
    have f := flip a nz
    omega
  have dis : Disjoint A C := by
    apply disjoint_left.mpr
    intro j hj hc
    have three := c_mass j hc
    rcases mem_insert.mp hj with rfl|hp
    · rw [zero] at three; omega
    · have h := level_mem.mp hp; omega
  have room : A.card+P.card≤d := by
    rw [←cardC,←card_union_of_disjoint dis]
    simpa only [card_univ,ZMod.card] using card_le_card (subset_univ (A∪C))
  have small (i : ZMod d) (h : i∈A) : mass a i≤d := by
    rcases mem_insert.mp h with rfl|hp
    · simp [zero]
    · exact (level_mem.mp hp).le
  have sub : A+A ⊆ A∪M := by
    intro j hj
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hj
    have bound := (subadd a x y).trans (Nat.add_le_add (small x hx) (small y hy))
    rcases cases_mass a rel (x+y) with z|one|two|three
    · exact mem_union_left _ (mem_insert.mpr (Or.inl z))
    · exact mem_union_left _ (mem_insert_of_mem (level_mem.mpr one))
    · exact mem_union_right _ (level_mem.mpr two)
    · omega
  have non : A.Nonempty := ⟨0,mem_insert_self ..⟩
  have cd := ZMod.cauchy_davenport prime.out non non
  rw [min_eq_right (by omega : A.card+A.card-1≤d)] at cd
  have more := cd.trans ((card_le_card sub).trans (card_union_le ..))
  have all_in : univ ⊆ A∪M∪C := by
    intro j _
    rcases cases_mass a rel j with rfl|one|two|three
    · exact mem_union_left _ (mem_union_left _ (mem_insert_self ..))
    · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (level_mem.mpr one)))
    · exact mem_union_left _ (mem_union_right _ (level_mem.mpr two))
    · have nz : j≠0 := by rintro rfl; rw [zero] at three; omega
      have back := flip a nz
      exact mem_union_right _ (mem_image.mpr ⟨-j,level_mem.mpr (by omega),neg_neg j⟩)
  have size := (card_le_card all_in).trans (card_union_le ..)
  have am := card_union_le A M
  rw [card_univ,ZMod.card] at size
  change d-1≤3*M.card
  omega

open private opposite odd_cast from PrimeFactors.OddPrimePrefixRecovery

/-- At every multiplier of the prime grid, the middle class is exactly
the disagreement event for the given pair of pairs. -/
theorem middle_iff {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : U d)
    (rel : a.val+b.val+c.val=e.val) (j : ZMod d) :
    mass ![a,b,c,-e] j=2*d ↔ column a j+column b j≠column c j+column e j := by
  let v : Fin 4 → U d := ![a,b,c,-e]
  have sum : ∑i,(v i).val=0 := by simp [v,Fin.sum_univ_four,rel]
  have dp := NeZero.pos d
  by_cases z : j=0
  · subst j; simp [zero,column]; omega
  have neg : column (-e) j=1+column e j := by
    simpa only [column,Units.val_neg,mul_neg,neg_mul] using opposite odd e z
  have bit : (mass v j:Bit)=column a j+column b j+column c j+(1+column e j) := by
    rw [←neg]
    simp [mass,v,column,Fin.sum_univ_four]
  have even : (mass v j:Bit)=0 ↔ column a j+column b j≠column c j+column e j := by
    rw [bit]
    have reduce (u w : Bit) : u+w+1=0 ↔ u≠w := by revert u w; decide +kernel
    convert reduce (column a j+column b j) (column c j+column e j) using 2
    ring
  change mass v j=2*d ↔ _
  rw [←even]
  rcases cases_mass v sum j with bad|one|two|three
  · exact (z bad).elim
  · rw [one,odd_cast odd]
    exact iff_of_false (by omega) one_ne_zero
  · rw [two,Nat.cast_mul,odd_cast odd]
    exact iff_of_true rfl (by decide)
  · rw [three,Nat.cast_mul,odd_cast odd]
    exact iff_of_false (by omega) (by decide)

/-- The lower bound allows arbitrary units and requires only the displayed
relation; a separately supplied public product can restrict the pairs further. -/
theorem one_vs_three_count {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : U d)
    (rel : a.val+b.val+c.val=e.val) :
    d-1≤3*(univ.filter fun j => column a j+column b j≠column c j+column e j).card := by
  have sum : ∑i,(![a,b,c,-e] i).val=0 := by simp [Fin.sum_univ_four,rel]
  have sub : level ![a,b,c,-e] (2*d) ⊆
      univ.filter (fun j => column a j+column b j≠column c j+column e j) := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(middle_iff odd a b c e rel j).mp (level_mem.mp hj)⟩
  exact (age_two ![a,b,c,-e] sum).trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- The ceiling-third interval necessarily contains a disagreement. -/
theorem one_vs_three {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : U d)
    (rel : a.val+b.val+c.val=e.val) :
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column a (j:ZMod d)+column b j≠column c j+column e j := by
  let P (j : ZMod d) := column a j+column b j≠column c j+column e j
  have zeroP : ¬P 0 := by simp [P,column]
  have refl (j : ZMod d) : P (-j) ↔ P j := by
    by_cases z : j=0
    · simp [z]
    dsimp only [P]
    simp only [opposite odd _ z]
    have both (u w : Bit) : 1+u+(1+w)=u+w := by linear_combination CharTwo.add_self_eq_zero (1:Bit)
    rw [both,both]
  let L : Finset ℕ := @Finset.filter ℕ (fun j =>P (j:ZMod d))
    (fun j => Classical.propDecidable _) (Icc 1 (d/2))
  have eq : (univ.filter fun j : ZMod d => column a j+column b j≠column c j+column e j) =
      @Finset.filter (ZMod d) P (fun j => Classical.propDecidable _) univ := by
    ext x; simp only [mem_filter,P]
  have both : (univ.filter fun j : ZMod d => column a j+column b j≠column c j+column e j).card
      = 2*L.card := (congrArg Finset.card eq).trans (OddPrefixSineSites.symmetric_count odd P zeroP refl)
  have size := one_vs_three_count odd a b c e rel
  rw [both] at size
  by_contra! h
  have inc : L⊆Ioc ((d+2)/3) (d/2) := by
    intro j hj
    have mem : j∈Icc 1 (d/2) ∧ P (j:ZMod d) := by simpa only [L,mem_filter] using hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp mem.1
    refine mem_Ioc.mpr ⟨?_,hi⟩
    by_contra! early
    exact mem.2 (h j lo early)
  have cap := card_le_card inc
  rw [Nat.card_Ioc] at cap
  have dp := (Fact.out : d.Prime).two_le
  have od := Nat.odd_iff.mp odd
  omega

end PrimeFactors.OddGridZeroSumThird
