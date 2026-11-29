import PrimeFactors.WedgeChartCore
import PrimeFactors.WedgeChartDiagonal
import PrimeFactors.WedgeChartBudget

/-! # Partitioning the disk sector between columns and diagonals

At a chosen column B the upper coordinate is A. Two cuts, at b=B
and a+b=B+A, leave a polygon whose whole interior fits in the disk.
The remaining columns and diagonals are disjoint.
-/

namespace PrimeFactors.WedgeTwoCharts

open Finset DivisorPrefixModFour WedgeChartCore WedgeChartBudget
open private PrimeFactors.DivisorPrefixModFour.mem_wedge from PrimeFactors.DivisorPrefixModFour
open private PrimeFactors.WedgeColumns.column_size PrimeFactors.WedgeColumns.height from PrimeFactors.WedgeColumns

private theorem disk_bounds {D B : ℕ} (within : B≤D.sqrt) :
    (top D B)^2+B^2≤D ∧ D<(top D B+1)^2+B^2 := by
  have e := Nat.sub_add_cancel (Nat.le_sqrt'.mp within)
  have l := Nat.sqrt_le' (D-B^2)
  have h := Nat.lt_succ_sqrt' (D-B^2)
  rw [Nat.succ_eq_add_one] at h
  unfold top
  omega

/-- Pushing mass from the smaller coordinate to the larger one increases
the squared distance at a fixed coordinate sum. -/
private theorem transfer {a b : ℕ} (le : a≤b) (s : ℕ) :
    (a+s)^2+b^2≤a^2+(b+s)^2 := by
  nlinarith only [Nat.mul_le_mul_right s le]

private theorem inside_core {D B a b : ℕ} (within : B≤D.sqrt)
    (ab : a<b) (bound : b≤B) (sum : a+b≤B+top D B) :
    a^2+b^2≤D := by
  have d := (disk_bounds within).1
  by_cases small : a≤top D B
  · exact (Nat.add_le_add (Nat.pow_le_pow_left small 2) (Nat.pow_le_pow_left bound 2)).trans d
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge small)
  have first := transfer (show top D B≤b by omega) s
  have room : b+s≤B := by omega
  rw [eq]
  exact first.trans ((Nat.add_le_add_left (Nat.pow_le_pow_left room 2) _).trans d)

private theorem outer_sum {D B a b : ℕ} (within : B≤D.sqrt) (low : (D/2).sqrt≤B)
    (ab : a<b) (disk : a^2+b^2≤D) (outside : B<b) : a+b≤B+top D B := by
  have high := (disk_bounds within).2
  have small : a≤B := by
    apply le_trans _ low
    apply Nat.le_sqrt'.mpr
    have a2 := Nat.pow_le_pow_left ab.le 2
    omega
  by_contra wrong
  by_cases over : top D B<a
  · have ha := Nat.pow_le_pow_left (show top D B+1≤a by omega) 2
    have hb := Nat.pow_le_pow_left outside.le 2
    omega
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le (show a≤top D B+1 by omega)
  have move := transfer small s
  have room : B+s≤b := by omega
  have hb := Nat.pow_le_pow_left room 2
  rw [←eq] at move
  omega

private theorem radius_le {D B : ℕ} (within : B≤D.sqrt) : D.sqrt≤B+top D B := by
  have upper := (disk_bounds within).2
  apply Nat.le_of_lt_succ
  apply Nat.sqrt_lt'.mpr
  nlinarith only [upper,Nat.zero_le (B*top D B),Nat.zero_le B]

private theorem sum_cap {D a b : ℕ} (disk : a^2+b^2≤D) : a+b≤(2*D).sqrt := by
  apply Nat.le_sqrt'.mpr
  have e := sq_nonneg ((a:ℤ)-b)
  zify at disk ⊢
  nlinarith only [disk,e]

/-- Each point belongs to exactly one of the closed polygon, the high
ordinary columns, and the high coordinate-sum diagonals. -/
theorem partition {D B : ℕ} (low : (D/2).sqrt≤B) (within : B≤D.sqrt) :
    let K := B+top D B
    (wedge D).card=(core B K).card+
      (∑ b∈Ioc B D.sqrt,(D-b^2).sqrt)+
      ∑ c∈Ioc K (2*D).sqrt,((2*D-c^2).sqrt+c%2)/2 := by
  let K := B+top D B
  let outer := (wedge D).filter fun z => B<z.2
  let cap := (wedge D).filter fun z => K<z.1+z.2
  have parts : wedge D = (core B K ∪ outer) ∪ cap := by
    ext ⟨a,b⟩
    simp only [mem_union,mem_core,outer,cap,mem_filter,PrimeFactors.DivisorPrefixModFour.mem_wedge]
    constructor
    · rintro h
      by_cases bb : b≤B
      · by_cases ss : a+b≤K
        · exact Or.inl (Or.inl ⟨h.1,h.2.1,bb,ss⟩)
        · exact Or.inr ⟨h,Nat.lt_of_not_ge ss⟩
      · exact Or.inl (Or.inr ⟨h,Nat.lt_of_not_ge bb⟩)
    · rintro ((⟨p,l,le,s⟩ | ⟨h,_⟩) | ⟨h,_⟩)
      · exact ⟨p,l,inside_core within l le s⟩
      · exact h
      · exact h
  have dis₁ : Disjoint (core B K) outer := by
    apply Finset.disjoint_left.mpr
    intro z h h'
    exact (Nat.not_le_of_lt (mem_filter.mp h').2) (mem_core.mp h).2.2.1
  have dis₂ : Disjoint (core B K ∪ outer) cap := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a,b⟩ h h'
    obtain ⟨hw,high⟩ := mem_filter.mp h'
    obtain ⟨_,ab,d⟩ := PrimeFactors.DivisorPrefixModFour.mem_wedge.mp hw
    rcases mem_union.mp h with corePt | outPt
    · exact (Nat.not_le_of_lt high) (mem_core.mp corePt).2.2.2
    · exact (Nat.not_le_of_lt high) (outer_sum within low ab d (mem_filter.mp outPt).2)
  have wo : outer.card=∑ b∈Ioc B D.sqrt,(D-b^2).sqrt := by
    have maps : outer.toSet.MapsTo Prod.snd (Ioc B D.sqrt) := by
      rintro ⟨a,b⟩ hz
      obtain ⟨h,bb⟩ := mem_filter.mp hz
      obtain ⟨_,_,d⟩ := PrimeFactors.DivisorPrefixModFour.mem_wedge.mp h
      change b∈Ioc B D.sqrt
      exact mem_Ioc.mpr ⟨bb,Nat.le_sqrt'.mpr (by omega)⟩
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro b hb
    obtain ⟨gt,le⟩ := mem_Ioc.mp hb
    have eq : outer.filter (fun z => z.2=b)=(wedge D).filter (fun z => z.2=b) := by
      ext z
      simp only [outer,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ gt⟩,h.2⟩⟩
    rw [eq,PrimeFactors.WedgeColumns.column_size le,PrimeFactors.WedgeColumns.height]
    apply min_eq_right
    have above := Nat.sqrt_lt'.mp (low.trans_lt gt)
    have room := Nat.le_sqrt'.mp le
    have cut : (D-b^2).sqrt<b := Nat.sqrt_lt'.mpr (by omega)
    omega
  have wc : cap.card=∑ c∈Ioc K (2*D).sqrt,((2*D-c^2).sqrt+c%2)/2 := by
    have maps : cap.toSet.MapsTo (fun z => z.1+z.2) (Ioc K (2*D).sqrt) := by
      rintro ⟨a,b⟩ hz
      obtain ⟨h,high⟩ := mem_filter.mp hz
      exact mem_Ioc.mpr ⟨high,sum_cap (PrimeFactors.DivisorPrefixModFour.mem_wedge.mp h).2.2⟩
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro c hc
    obtain ⟨gt,le⟩ := mem_Ioc.mp hc
    have eq : cap.filter (fun z => z.1+z.2=c)=(wedge D).filter (fun z => z.1+z.2=c) := by
      ext z
      simp only [cap,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 ▸ gt⟩,h.2⟩⟩
    rw [eq,WedgeChartDiagonal.diagonal_count ((radius_le within).trans_lt gt) le]
  change (wedge D).card=(core B K).card+_+_
  calc
    (wedge D).card = ((core B K ∪ outer) ∪ cap).card := congrArg Finset.card parts
    _ = _ := by rw [card_union_of_disjoint dis₂,card_union_of_disjoint dis₁,wo,wc]

/-- All three terms of the optimal two-chart count are explicit. -/
theorem count (D : ℕ) :
    let B := best D
    let K := B+top D B
    let t := min B ((K+1)/2)
    (wedge D).card=t*(t-1)/2+(B-t)*(K-B)+(B-t)*(B-t-1)/2+
      (∑ b∈Ioc B D.sqrt,(D-b^2).sqrt)+
      ∑ c∈Ioc K (2*D).sqrt,((2*D-c^2).sqrt+c%2)/2 := by
  have p := partition (best_bounds D).1 (best_bounds D).2
  dsimp only at p ⊢
  rw [core_count (Nat.le_add_right ..)] at p
  exact p

end PrimeFactors.WedgeTwoCharts
