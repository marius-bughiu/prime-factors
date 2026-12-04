import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Ordering integer lattice residuals by their projected coordinate

A row has a positive bounded coefficient and a signed coordinate prescribed
modulo m. When twice the maximum perturbation is below N, one unit of
projected distance outweighs the possible perturbations of both rows. -/

namespace PrimeFactors.ProjectedResidualOrdering

open Finset
open scoped Classical

abbrev Row := ℕ × ℤ

def Admissible {m : ℕ} (K : ℕ) (s : ZMod m) (r : Row) : Prop :=
  1≤r.1 ∧ r.1≤K ∧ (r.2:ZMod m)=(r.1:ZMod m)*s

def residual (N j : ℕ) (r : Row) : ℕ := ((N:ℤ)*r.2-(r.1:ℤ)*(j:ℤ)^2).natAbs

private theorem deviations (N j K : ℕ) (r : Row) (cap : r.1≤K) :
    residual N j r ≤ N*r.2.natAbs+K*j^2 ∧ N*r.2.natAbs ≤ residual N j r+K*j^2 := by
  have size := Nat.mul_le_mul_right (j^2) cap
  have upper := Int.natAbs_add_le ((N:ℤ)*r.2) (-((r.1:ℤ)*(j:ℤ)^2))
  have lower := Int.natAbs_add_le ((N:ℤ)*r.2-(r.1:ℤ)*(j:ℤ)^2) ((r.1:ℤ)*(j:ℤ)^2)
  rw [sub_add_cancel] at lower
  simp only [←sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,
    Int.natAbs_natCast] at upper lower
  unfold residual
  omega

/-- Strict ordering does not require the two rows to have the same modulus. -/
theorem strict {N j K : ℕ} {r u : Row} (large : 2*K*j^2<N) (rc : r.1≤K) (uc : u.1≤K)
    (less : r.2.natAbs<u.2.natAbs) : residual N j r<residual N j u := by
  have first := (deviations N j K r rc).1
  have second := (deviations N j K u uc).2
  have step := Nat.mul_le_mul_left N (show r.2.natAbs+1≤u.2.natAbs by omega)
  rw [Nat.mul_add,Nat.mul_one] at step
  nlinarith only [first,second,step,large]

/-- All representatives with absolute coordinate at most m form a finite box. -/
noncomputable def band {m : ℕ} (K : ℕ) (s : ZMod m) : Finset Row :=
  ((Icc 1 K) ×ˢ (Icc (-(m:ℤ)) (m:ℤ))).filter (fun r => (r.2:ZMod m)=(r.1:ZMod m)*s)

theorem mem_band {m K : ℕ} {s : ZMod m} {r : Row} :
    r∈band K s ↔ Admissible K s r ∧ r.2.natAbs≤m := by
  have span : r.2.natAbs≤m ↔ -(m:ℤ)≤r.2 ∧ r.2≤m := by
    rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs,abs_le]
  simp only [band,mem_filter,mem_product,mem_Icc,Admissible,span]
  tauto

private theorem band_nonempty {m K : ℕ} (positive : 0<K) (modulus : 0<m) (s : ZMod m) :
    (band K s).Nonempty := by
  letI : NeZero m := ⟨modulus.ne'⟩
  refine ⟨(1,(s.val:ℤ)),mem_band.mpr ?_⟩
  exact
    ⟨⟨le_rfl,positive,by simp⟩,by
      change (s.val:ℤ).natAbs≤m
      rw [Int.natAbs_natCast]
      exact s.val_lt.le⟩

/-- Projected minimization alone is a finite problem, even though admissible
signed lifts range over all integers. -/
theorem projected_min {m K : ℕ} (positive : 0<K) (modulus : 0<m) (s : ZMod m) :
    ∃ r∈band K s, ∀ u, Admissible K s u → r.2.natAbs≤u.2.natAbs := by
  obtain ⟨r,hr,best⟩ := (band K s).exists_min_image (fun u => u.2.natAbs)
    (band_nonempty positive modulus s)
  refine ⟨r,hr,?_⟩
  intro u hu
  by_cases inside : u.2.natAbs≤m
  · exact best _ (mem_band.mpr ⟨hu,inside⟩)
  · exact (mem_band.mp hr).2.trans (Nat.le_of_not_ge inside)

/-- Searching this finite box already attains the true minimum on all admissible
rows. Every globally optimal row also minimizes the projected absolute value. -/
theorem global_min {N j K m : ℕ} (large : 2*K*j^2<N) (positive : 0<K) (modulus : 0<m)
    (s : ZMod m) : ∃ r∈band K s, ∀ u, Admissible K s u →
      residual N j r≤residual N j u ∧ r.2.natAbs≤u.2.natAbs := by
  have first := band_nonempty positive modulus s
  obtain ⟨r,hr,inBox⟩ := (band K s).exists_min_image (residual N j) first
  obtain ⟨ad,limited⟩ := mem_band.mp hr
  have least (u) (hu : Admissible K s u) : residual N j r≤residual N j u := by
    by_cases inner : u.2.natAbs≤m
    · exact inBox _ (mem_band.mpr ⟨hu,inner⟩)
    · exact (strict large ad.2.1 hu.2.1 (by omega)).le
  refine ⟨r,hr,?_⟩
  intro u hu
  refine ⟨least u hu,le_of_not_gt (fun less => ?_)⟩
  exact (not_lt_of_ge (least u hu)) (strict large hu.2.1 ad.2.1 less)

/-- Inverting the slope gives the sole coefficient below m for this signed t. -/
noncomputable def coefficient {m : ℕ} (s : ZMod m) (t : ℤ) := ((t:ZMod m)*s⁻¹).val

theorem coefficient_eq {m K : ℕ} {s : ZMod m} (short : K<m) (unit : IsUnit s)
    {r : Row} (ad : Admissible K s r) : coefficient s r.2=r.1 := by
  rw [coefficient,ad.2.2,mul_assoc,ZMod.mul_inv_of_unit s unit,mul_one,
    ZMod.val_cast_of_lt (ad.2.1.trans_lt short)]

noncomputable def level {m : ℕ} (K : ℕ) (s : ZMod m) (T : ℕ) : Finset Row :=
  ({(coefficient s T,(T:ℤ)),(coefficient s (-(T:ℤ)),-(T:ℤ))} : Finset Row).filter
    (fun r => 1≤r.1 ∧ r.1≤K)

theorem mem_level {m K T : ℕ} {s : ZMod m} (short : K<m) (unit : IsUnit s) {r : Row} :
    r∈level K s T ↔ Admissible K s r ∧ r.2.natAbs=T := by
  letI : NeZero m := ⟨by omega⟩
  have works (t : ℤ) : (t:ZMod m)=(coefficient s t:ZMod m)*s := by
    rw [coefficient,ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit s unit,mul_one]
  constructor
  · intro hit
    obtain ⟨either,lo,hi⟩ := mem_filter.mp hit
    rcases (show r=(_,_) ∨ r=(_,_) by simpa only [mem_insert,mem_singleton] using either) with rfl|rfl
    · exact ⟨⟨lo,hi,works _⟩,Int.natAbs_natCast ..⟩
    · exact ⟨⟨lo,hi,works _⟩,by simp⟩
  · rintro ⟨⟨lo,hi,eq⟩,absEq⟩
    apply mem_filter.mpr
    refine ⟨?_,lo,hi⟩
    have a := coefficient_eq short unit (show Admissible K s r from ⟨lo,hi,eq⟩)
    have sign : r.2=(T:ℤ) ∨ r.2= -(T:ℤ) := by omega
    simp only [mem_insert,mem_singleton]
    rcases sign with pos|neg
    · exact Or.inl (Prod.ext (by rw [←pos]; exact a.symm) pos)
    · exact Or.inr (Prod.ext (by rw [←neg]; exact a.symm) neg)

theorem two_rows {m : ℕ} (K : ℕ) (s : ZMod m) (T : ℕ) : (level K s T).card≤2 := by
  unfold level
  apply (card_filter_le ..).trans
  apply (card_insert_le ..).trans
  simp

/-- Once a least projected size has been supplied, minimizing the true residual
among its one or two admissible signed lifts gives a global minimizer. -/
theorem shortest_level {N j K m T : ℕ} {s : ZMod m} (large : 2*K*j^2<N) (short : K<m)
    (unit : IsUnit s) (attains : (level K s T).Nonempty)
    (least : ∀ r, Admissible K s r → T≤r.2.natAbs) :
    ∃ r∈level K s T, ∀ u, Admissible K s u → residual N j r≤residual N j u := by
  obtain ⟨r,hr,best⟩ := (level K s T).exists_min_image (residual N j) attains
  obtain ⟨ad,same⟩ := (mem_level short unit).mp hr
  refine ⟨r,hr,?_⟩
  intro u hu
  rcases (least u hu).eq_or_lt with equal|long
  · exact best _ ((mem_level short unit).mpr ⟨hu,equal.symm⟩)
  · exact (strict large ad.2.1 hu.2.1 (same.trans_lt long)).le


theorem nonzero_coordinate {K m : ℕ} {s : ZMod m} (short : K<m) (unit : IsUnit s)
    {r : Row} (ad : Admissible K s r) : r.2≠0 := by
  intro zero
  have a := coefficient_eq short unit ad
  have lower := ad.1
  simp [zero,coefficient] at a
  omega

/-- In a coefficient interval shorter than half the modulus, opposite signed
coordinates of equal magnitude cannot occur. -/
theorem abs_injective {K m : ℕ} {s : ZMod m} (narrow : 2*K<m) (unit : IsUnit s)
    {r u : Row} (rr : Admissible K s r) (uu : Admissible K s u)
    (same : r.2.natAbs=u.2.natAbs) : r=u := by
  have short : K<m := by omega
  have ar := coefficient_eq short unit rr
  have au := coefficient_eq short unit uu
  have sign := Int.natAbs_eq_natAbs_iff.mp same
  rcases sign with eq|opp
  · exact Prod.ext (ar.symm.trans ((congrArg (coefficient s) eq).trans au)) eq
  · have zero : ((r.1+u.1:ℕ):ZMod m)*s=0 := by
      rw [Nat.cast_add,add_mul,←rr.2.2,←uu.2.2,opp,Int.cast_neg,neg_add_cancel]
    have sumcast : ((r.1+u.1:ℕ):ZMod m)=0 := by
      exact unit.mul_left_inj.mp (zero.trans (zero_mul s).symm)
    have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp sumcast
    have low := rr.1
    have high₁ := rr.2.1
    have high₂ := uu.2.1
    exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) dvd)

/-- At most one row at each projected magnitude in the short interval. -/
theorem one_row {K m : ℕ} {s : ZMod m} (narrow : 2*K<m) (unit : IsUnit s)
    (T : ℕ) : (level K s T).card≤1 := by
  apply Finset.card_le_one.mpr
  intro r hr u hu
  have short : K<m := by omega
  obtain ⟨rr,rt⟩ := (mem_level short unit).mp hr
  obtain ⟨uu,ut⟩ := (mem_level short unit).mp hu
  exact abs_injective narrow unit rr uu (rt.trans ut.symm)

/-- Under the two size conditions, the least projected row strictly beats every
other admissible row without comparing signs or evaluating the perturbation. -/
theorem unique_shortest {N j K m : ℕ} {s : ZMod m} (large : 2*K*j^2<N)
    (narrow : 2*K<m) (unit : IsUnit s) {r : Row} (ad : Admissible K s r)
    (least : ∀ u, Admissible K s u → r.2.natAbs≤u.2.natAbs) {u : Row}
    (hu : Admissible K s u) (ne : r≠u) : residual N j r < residual N j u := by
  apply strict large ad.2.1 hu.2.1
  exact lt_of_le_of_ne (least u hu) fun same => ne (abs_injective narrow unit ad hu same)

/-- The finite minimization of the unperturbed coordinate selects the unique
minimizer of the perturbed residual on the entire admissible lattice. -/
theorem projected_min_unique {N j K m : ℕ} {s : ZMod m} (large : 2*K*j^2<N)
    (narrow : 2*K<m) (positive : 0<K) (unit : IsUnit s) :
    ∃ r∈band K s, (∀ u, Admissible K s u → r.2.natAbs≤u.2.natAbs) ∧
      ∀ u, Admissible K s u → r≠u → residual N j r < residual N j u := by
  obtain ⟨r,hr,least⟩ := projected_min positive (by omega) s
  exact ⟨r,hr,least,fun _ hu ne => unique_shortest large narrow unit (mem_band.mp hr).1 least hu ne⟩

/-- Without the size condition, a greater projected distance can improve
the residual, even with a unit slope and invertible product modulo seven. -/
theorem reversal : Admissible 3 (2:ZMod 7) (3,-1) ∧ Admissible 3 (2:ZMod 7) (1,2) ∧
    residual 15 2 (3,-1)=27 ∧ residual 15 2 (1,2)=26 := by
  unfold Admissible residual
  decide +kernel

end PrimeFactors.ProjectedResidualOrdering
