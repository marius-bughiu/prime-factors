import PrimeFactors.WeightedBands
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# How often can a straight line in the product predict a factor sum?

At fixed p, moving q by one changes the prediction error by b − αp.
If many q fit in an error interval of width W, this slope must be small.
Only a short interval of p can have such small slopes. Summing the counts
of rows of length at least 1, 2, 3, ... gives a harmonic number.

The row centers may be different for every p. The proof uses only integer
spacing, so it applies before restricting either coordinate to primes.
-/

namespace PrimeFactors.AffineProductPopulation
open Finset
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
open scoped Classical

private def row (S : Finset (ℕ×ℕ)) (u p : ℕ) := (range u).filter fun q => (p,q)∈S
private def tall (S : Finset (ℕ×ℕ)) (u j : ℕ) := (range u).filter fun p => j<(row S u p).card

private theorem rows_cover (S : Finset (ℕ×ℕ)) (u : ℕ) (box : ∀ z∈S, z.1<u ∧ z.2<u) :
    S.card≤∑ p∈range u,(row S u p).card := by
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun z : ℕ×ℕ => (⟨z.1,z.2⟩ : (_ : ℕ) × ℕ))
  · intro z zm
    exact mem_sigma.mpr ⟨mem_range.mpr (box z zm).1,mem_filter.mpr ⟨mem_range.mpr (box z zm).2,zm⟩⟩
  · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ eq
    cases eq; rfl

/-- Count each row by adding one for every height below its cardinality. -/
private theorem layers (S : Finset (ℕ×ℕ)) (u : ℕ) (box : ∀ z∈S, z.1<u ∧ z.2<u) :
    S.card ≤ ∑ j∈range (u+1),(tall S u j).card := by
  have sub := rows_cover S u box
  have same (p) : ((range (u+1)).filter (fun j => j<(row S u p).card)) = range (row S u p).card := by
    have h := (card_le_card (filter_subset (fun q => (p,q)∈S) (range u))).trans_eq (card_range u)
    change (row S u p).card≤u at h
    ext j
    simp only [mem_filter,mem_range,and_iff_right_iff_imp]
    omega
  calc
    _ ≤ _ := sub
    _ = ∑ p∈range u, ∑ j∈range (u+1), (if j<(row S u p).card then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro p _
      simp only [sum_boole,same,card_range,Nat.cast_id]
    _ = ∑ j∈range (u+1),∑ p∈range u, (if j<(row S u p).card then 1 else 0 : ℕ) := sum_comm
    _ = _ := by simp only [sum_boole,tall,Nat.cast_id]

private theorem span_of_many {S : Finset (ℕ×ℕ)} {u p j : ℕ} {b α W : ℝ}
    (osc : ∀ p q t, (p,q)∈S → (p,t)∈S → |b-α*p| * |(t:ℝ)-q|≤W)
    (many : j<(row S u p).card) : |b-α*p| * j≤W := by
  let A := row S u p
  have ne : A.Nonempty := card_pos.mp (by dsimp only [A]; omega)
  let lo := A.min' ne
  let hi := A.max' ne
  have lm : lo∈A := min'_mem _ _
  have hm : hi∈A := max'_mem _ _
  have order := min'_le A hi hm
  have sub : A⊆Icc lo hi := fun q h => mem_Icc.mpr ⟨min'_le _ _ h,le_max' _ _ h⟩
  have cap := (card_le_card sub).trans_eq (Nat.card_Icc ..)
  change j<A.card at many
  have range : j+lo≤hi := by omega
  have rr : (j:ℝ)≤(hi:ℝ)-lo := by exact_mod_cast (show (j:ℤ)≤(hi:ℤ)-lo by omega)
  have err := osc p lo hi (mem_filter.mp lm).2 (mem_filter.mp hm).2
  have ascending : 0≤(hi:ℝ)-lo := sub_nonneg.mpr (by exact_mod_cast order)
  rw [abs_of_nonneg ascending] at err
  exact (mul_le_mul_of_nonneg_left rr (abs_nonneg _)).trans err

/-- A finite population in a square with a uniform within-row error width.
The term log u arises from the reciprocal of the number of partners in a row. -/
theorem box_bound (S : Finset (ℕ×ℕ)) {u : ℕ} (up : 1≤u)
    {b α W : ℝ} (weight : 1≤b) (width : 0≤W)
    (box : ∀ z∈S, z.1<u ∧ z.2<u)
    (osc : ∀ p q t, (p,q)∈S → (p,t)∈S → |b-α*p| * |(t:ℝ)-q|≤W) :
    (S.card:ℝ) ≤ (2+4*W*(1+Real.log u))*u := by
  have pos : 0<(u:ℝ) := by exact_mod_cast (show 0<u by omega)
  have up1 : (1:ℝ)≤u := by exact_mod_cast up
  have maxrows (j : ℕ) : (tall S u j).card≤u :=
    (card_le_card (filter_subset _ (range u))).trans_eq (card_range u)
  have total := layers S u box
  by_cases flat : α*u≤1/2
  · have per (p : ℕ) (pm : p∈range u) : ((row S u p).card:ℝ)≤2*W+1 := by
      apply PrimeFactors.card_le_real_diameter _ (by positivity)
      intro q qm t tm le
      have pu : (p:ℝ)≤u := by exact_mod_cast (mem_range.mp pm).le
      have half : α*p≤1/2 := by
        rcases le_or_gt α 0 with neg|plus
        · exact (mul_nonpos_of_nonpos_of_nonneg neg (Nat.cast_nonneg p)).trans (by norm_num)
        · exact (mul_le_mul_of_nonneg_left pu plus.le).trans flat
      have slope : (1/2:ℝ)≤|b-α*p| := (by linarith only [half,weight] : (1/2:ℝ)≤b-α*p).trans (le_abs_self _)
      have order : 0≤(t:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast le)
      have bound := osc p q t (mem_filter.mp qm).2 (mem_filter.mp tm).2
      rw [abs_of_nonneg order] at bound
      linarith only [(mul_le_mul_of_nonneg_right slope order).trans bound]
    have cap := rows_cover S u box
    have cr : (S.card:ℝ)≤∑ p∈range u,((row S u p).card:ℝ) := by exact_mod_cast cap
    have sum := cr.trans (sum_le_sum per)
    simp only [sum_const,card_range,nsmul_eq_mul] at sum
    rw [mul_comm] at sum
    exact sum.trans (mul_le_mul_of_nonneg_right (by nlinarith only [width,mul_nonneg width (Real.log_nonneg up1)]) pos.le)
  · have high : 1/2<α*u := lt_of_not_ge flat
    have level (j : ℕ) : ((tall S u (j+1)).card:ℝ) ≤ 4*W*u/(j+1)+1 := by
      apply PrimeFactors.card_le_real_diameter _ (by positivity)
      intro p pm r rm order
      have pp := span_of_many osc (mem_filter.mp pm).2
      have rp := span_of_many osc (mem_filter.mp rm).2
      have k : 0<(j:ℝ)+1 := by positivity
      have first : |b-α*p|≤W/(j+1) := (le_div_iff₀ k).mpr (by exact_mod_cast pp)
      have last : |b-α*r|≤W/(j+1) := (le_div_iff₀ k).mpr (by exact_mod_cast rp)
      have slope : α*((r:ℝ)-p)≤2*(W/(j+1)) := by
        linarith only [(abs_le.mp first).2,(abs_le.mp last).1,
          show α*((r:ℝ)-p)=α*r-α*p by ring]
      have gap : 0≤(r:ℝ)-p := sub_nonneg.mpr (by exact_mod_cast order)
      have mag := mul_le_mul_of_nonneg_right high.le gap
      have scaled := mul_le_mul_of_nonneg_right slope pos.le
      calc (r:ℝ)-p ≤ 4*(W/(j+1))*u := by nlinarith only [mag,scaled]
           _ = _ := by ring
    have count : (S.card:ℝ)≤((tall S u 0).card:ℝ)+∑ j∈range u,((tall S u (j+1)).card:ℝ) := by
      rw [sum_range_succ'] at total
      exact_mod_cast (by simpa only [add_comm] using total : S.card≤_)
    have s := count.trans (add_le_add (by exact_mod_cast maxrows 0 : ((tall S u 0).card:ℝ)≤u) (sum_le_sum (fun j _ => level j)))
    have harmonicSum : ∑ j∈range u, (4*W*u/((j:ℝ)+1))=4*W*u*(harmonic u:ℝ) := by
      simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Nat.cast_add_one,div_eq_mul_inv,mul_sum]
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,harmonicSum] at s
    have log := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log u) (by positivity : 0≤4*W*u)
    linarith only [s,log,show (2+4*W*(1+Real.log u))*u=(u+4*W*u*(1+Real.log u))+u by ring]

/-- Ordinary weighted sums in a common radius R about an affine function of N.
Even allowing the intercept to depend on the smaller factor gives the same bound. -/
theorem predict (S : Finset (ℕ×ℕ)) {u : ℕ} (up : 1≤u) (a b α R : ℝ) (c : ℕ→ℝ)
    (weight : 1≤b) (rad : 0≤R) (box : ∀ z∈S,z.1<u ∧ z.2<u)
    (fit : ∀ z∈S, |a*z.1+b*z.2-(α*((z.1:ℝ)*z.2)+c z.1)|≤R) :
    (S.card:ℝ) ≤ (2+8*R*(1+Real.log u))*u := by
  have osc (p q t : ℕ) (qm : (p,q)∈S) (tm : (p,t)∈S) : |b-α*p| * |(t:ℝ)-q|≤2*R := by
    have left := fit (p,t) tm
    have right := fit (p,q) qm
    change |a*p+b*t-(α*((p:ℝ)*t)+c p)|≤R at left
    change |a*p+b*q-(α*((p:ℝ)*q)+c p)|≤R at right
    rw [←abs_mul,show (b-α*p)*((t:ℝ)-q)=(a*p+b*t-(α*((p:ℝ)*t)+c p))-
      (a*p+b*q-(α*((p:ℝ)*q)+c p)) by ring]
    exact (abs_sub _ _).trans (by linarith only [left,right])
  simpa only [show 4*(2*R)=8*R by ring] using box_bound S up weight (by positivity : 0≤2*R) box osc

end PrimeFactors.AffineProductPopulation
