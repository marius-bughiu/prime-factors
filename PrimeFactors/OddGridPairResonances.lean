import PrimeFactors.OddGridRankOneSpectrum

/-! Two-column resonances at a large prime width lie on a rational line.
A finite certificate bounds their total absolute Fourier weight. -/
namespace PrimeFactors.OddGridPairResonances

open Finset OddGridRankOneSpectrum
open scoped Classical

abbrev Pair := Mode × Mode

def first (z : Pair) : ℤ := index z.1
def second (z : Pair) : ℤ := index z.2

noncomputable def frequency {d : ℕ} (a c : ZMod d) (z : Pair) : ZMod d := (first z:ZMod d)*a+(second z:ZMod d)*c

def mass (z : Pair) := amplitude z.1.2*amplitude z.2.2

/-- The box has 26 values per coordinate. Exact proportionality is computed
in the integers in this certificate, independently of any grid width. -/
private noncomputable def lineCost (u : Pair) := ∑ z : Pair,
  if first u*second z=second u*first z then mass z else 0

private def contribution (i j k : Fin 13) :=
  let firstIndex:=2*i.val+1
  let numerator:=(2*j.val+1)*(2*k.val+1)
  if firstIndex∣numerator then amplitude k * weight (numerator/firstIndex) else 0

private theorem small_table : ∀ i j : Fin 13, i≠j →
    25*(2*∑ k : Fin 13,contribution i j k)≤7*(2*scale)^2 := by decide +kernel

private theorem line_table (u : Pair) (off : (first u).natAbs≠(second u).natAbs) :
    25*lineCost u≤7*(2*scale)^2 := by
  let S:=univ.filter fun z : Pair => first u*second z=second u*first z
  have nz : first u≠0 := by have := index_abs u.1; dsimp [first]; omega
  have inj : Set.InjOn Prod.fst (S:Set Pair) := by
    intro x hx y hy same
    have ex := (mem_filter.mp hx).2
    have ey := (mem_filter.mp hy).2
    have left : first x=first y := congrArg index same
    have right : second x=second y := mul_left_cancel₀ nz (ex.trans ((congrArg (second u*·) left).trans ey.symm))
    exact Prod.ext same (index_inj right)
  have cost (z : Pair) (hz : z∈S) : mass z=contribution u.1.2 u.2.2 z.1.2 := by
    have rel := congrArg Int.natAbs (mem_filter.mp hz).2
    simp only [Int.natAbs_mul,first,second,index_abs] at rel
    unfold contribution; dsimp only
    rw [←rel,if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by omega)]
    rw [←index_abs z.2,weight_at]; rfl
  have tot : lineCost u≤∑ w : Mode,contribution u.1.2 u.2.2 w.2 := by
    calc
      _ = ∑ z∈S,mass z := (sum_filter ..).symm
      _ = ∑ z∈S,contribution u.1.2 u.2.2 z.1.2 := sum_congr rfl cost
      _ = ∑ w∈S.image Prod.fst,contribution u.1.2 u.2.2 w.2 := (sum_image (f:=fun w : Mode => contribution u.1.2 u.2.2 w.2) inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  rw [Fintype.sum_prod_type] at tot
  have total : (∑ _s : Bool,∑ k : Fin 13,contribution u.1.2 u.2.2 k)=2*∑ k : Fin 13,contribution u.1.2 u.2.2 k := by simp
  rw [total] at tot
  apply (Nat.mul_le_mul_left 25 tot).trans (small_table _ _ ?_)
  intro eq; apply off; dsimp only [first,second]; rw [index_abs,index_abs,eq]

private theorem index_range (u : Mode) : |index u|≤25 := by
  have h := u.2.isLt
  rw [←Int.natCast_natAbs,index_abs]; omega

private theorem independent_lifts {d : ℕ} [Fact d.Prime] (large : 1250<d)
    {a c : ZMod d} (an : a≠0) {u z : Pair} (hu : frequency a c u=0) (hz : frequency a c z=0) :
    first u*second z=second u*first z := by
  let k := first u*second z-second u*first z
  have zero : (k:ZMod d)=0 := by
    apply mul_right_cancel₀ an
    dsimp [k]; push_cast; dsimp [frequency] at hu hz
    linear_combination (second z:ZMod d)*hu-(second u:ZMod d)*hz
  have kd : (d:ℤ)∣k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have product (x y : Mode) : |index x*index y|≤625 := by
    rw [abs_mul]; exact mul_le_mul (index_range x) (index_range y) (abs_nonneg _) (by norm_num)
  have cap : |k|≤1250 := (abs_sub ..).trans ((add_le_add (product u.1 z.2) (product u.2 z.1)).trans_eq (by norm_num))
  have kzero : k=0 := by
    by_contra fail
    have bound := Int.le_of_dvd (abs_pos.mpr fail) ((dvd_abs _ _).mpr kd)
    omega
  exact sub_eq_zero.mp kzero

/-- For non-equivalent slopes a proportional resonance has unequal coordinate
magnitudes. Equal magnitudes would force one of the two signs of equality. -/
private theorem off_diagonal {d : ℕ} [Fact d.Prime] (large : 25<d) {a c : ZMod d}
    (ne : a≠c) (op : a≠ -c) {u : Pair} (hit : frequency a c u=0) :
    (first u).natAbs≠(second u).natAbs := by
  intro eq
  have eq' : first u=second u ∨ first u= -second u := by omega
  have nz : (second u:ZMod d)≠0 := by
    intro zero; have kd := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
    have ab := index_abs u.2
    have pos : 0 < |second u| := abs_pos.mpr (by dsimp only [second]; omega)
    have low := Int.le_of_dvd pos ((dvd_abs _ _).mpr kd)
    have cap := index_range u.2
    dsimp [second] at *; omega
  dsimp only [frequency] at hit
  rcases eq' with same|same
  · apply op; apply eq_neg_of_add_eq_zero_left; apply mul_left_cancel₀ nz
    rw [same] at hit; linear_combination hit
  · apply ne; apply sub_eq_zero.mp; apply mul_left_cancel₀ nz
    rw [same,Int.cast_neg] at hit; linear_combination -hit

/-- The absolute mass of a two-column Fourier resonance is below 0.28
of the squared single-column scale for all distinct unsigned slopes. -/
theorem bound {d : ℕ} [Fact d.Prime] (large : 1250<d) (a c : (ZMod d)ˣ)
    (ne : a.val≠c.val) (op : a.val≠ -c.val) :
    25*(∑ z : Pair, if frequency a.val c.val z=0 then mass z else 0)≤7*(2*scale)^2 := by
  by_cases existsHit : ∃u,frequency a.val c.val u=0
  · obtain ⟨u,hu⟩ := existsHit
    have sub : (∑ z : Pair, if frequency a.val c.val z=0 then mass z else 0)≤lineCost u := by
      apply sum_le_sum; intro z _
      by_cases hz : frequency a.val c.val z=0
      · simp only [if_pos hz,if_pos (independent_lifts large a.ne_zero hu hz),le_refl]
      · simp [hz]
    exact (Nat.mul_le_mul_left 25 sub).trans (line_table u (off_diagonal (by omega) ne op hu))
  · push_neg at existsHit; simp [existsHit]

end PrimeFactors.OddGridPairResonances
