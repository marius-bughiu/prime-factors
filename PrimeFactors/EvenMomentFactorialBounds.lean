import PrimeFactors.DifferenceLane
import PrimeFactors.PrimePowerSumFilter
import PrimeFactors.EvenMomentHigherDifferences

/-! # Factorial divisors for even moments on the two odd-square progressions

Odd squares lie in the progression 1 modulo 8. Separating the two dyadic
characters gives progressions 1 and 9 modulo 16. On each progression the
monic Newton polynomial has the full integer divisor `stride^r * r!`.
Reflection supplies a further factor of two in a weighted sum. -/

namespace PrimeFactors.EvenMomentFactorialBounds

open Finset Polynomial NegativeEightTamePair
open private PrimeFactors.EvenMomentPairBounds.basic_square
  PrimeFactors.EvenMomentPairBounds.better_square PrimeFactors.EvenMomentPairBounds.characters
  PrimeFactors.EvenMomentPairBounds.mirror_chars from PrimeFactors.EvenMomentPairBounds

/-- Monic Newton polynomial on the progression starting at `a` with stride `R`. -/
noncomputable def grid (a R : ℤ) (r : ℕ) : Polynomial ℤ :=
  ∏ i ∈ range r, (X - C (a + R*i))

theorem monic_grid (a R : ℤ) (r : ℕ) : (grid a R r).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

theorem degree_grid (a R : ℤ) (r : ℕ) : (grid a R r).natDegree = r := by
  unfold grid
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, sum_const, card_range, nsmul_one, Nat.cast_id]

theorem eval_grid (a R x : ℤ) (r : ℕ) :
    (grid a R r).eval x = DifferenceLane.basisValue a R x r := by
  simp [grid, DifferenceLane.basisValue, eval_prod]

/-- Integer divisibility, including the odd part of the factorial. -/
theorem progression_dvd {a R x : ℤ} (onGrid : R ∣ x - a) (r : ℕ) :
    R^r * (r.factorial : ℤ) ∣ (grid a R r).eval x := by
  obtain ⟨z, hz⟩ := onGrid
  rw [eval_grid, show x = a + R*z by omega, DifferenceLane.basis_on_lane]
  exact dvd_mul_right _ _

private theorem other_square {j : ℕ} (cl : j%8 = 3 ∨ j%8 = 5) : (16 : ℤ) ∣ (j:ℤ)^2-9 := by
  have decomp : (j:ℤ) = (j%8:ℕ) + 8*(j/8:ℕ) := by exact_mod_cast (Nat.mod_add_div j 8).symm
  have shifted : (j:ℤ)^2-9 = 16*((j/8:ℕ):ℤ)*(4*(j/8:ℕ)+(j%8:ℕ))+(((j%8:ℕ):ℤ)^2-9) := by
    conv_lhs => rw [decomp]
    ring
  rw [shifted]
  apply dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rcases cl with h|h <;> rw [h] <;> decide

theorem odd_square_grid {j : ℕ} (odd : Odd j) (r : ℕ) :
    (8:ℤ)^r * r.factorial ∣ (grid 1 8 r).eval ((j:ℤ)^2) :=
  progression_dvd (PrimeFactors.EvenMomentPairBounds.basic_square odd) r

theorem plus_grid {j : ℕ} (cl : j%8=1 ∨ j%8=7) (r : ℕ) :
    (16:ℤ)^r * r.factorial ∣ (grid 1 16 r).eval ((j:ℤ)^2) :=
  progression_dvd (PrimeFactors.EvenMomentPairBounds.better_square cl) r

theorem minus_grid {j : ℕ} (cl : j%8=3 ∨ j%8=5) (r : ℕ) :
    (16:ℤ)^r * r.factorial ∣ (grid 9 16 r).eval ((j:ℤ)^2) :=
  progression_dvd (other_square cl) r

/-- Always guaranteed pointwise precision for stride `2^e`. -/
def bits (e r : ℕ) : ℕ := e*r + padicValNat 2 r.factorial

private theorem content (e r : ℕ) : (2:ℤ)^(bits e r) ∣ ((2:ℤ)^e)^r * r.factorial := by
  have h := (DifferenceLane.dyadic_diagonal (bits e r) e r 1).mpr (by simp [DifferenceLane.precision,bits])
  simpa using h

noncomputable def term (r v : ℕ) (a R : ℤ) (j : ℕ) : ℤ :=
  (j:ℤ)^(2*v) * (grid a R r).eval ((j:ℤ)^2)

noncomputable def sumGrid (U r v : ℕ) (a R : ℤ) (c w : ℕ → ℤ) : ℤ :=
  ∑ j∈range U, c j*w j*term r v a R j

private theorem grid_congr {x y n : ℤ} (h : x ≡ y [ZMOD n]) (a R : ℤ) (r : ℕ) :
    (grid a R r).eval x ≡ (grid a R r).eval y [ZMOD n] := by
  induction r with
  | zero => simp [grid]
  | succ r ih =>
    rw [grid, prod_range_succ, ←grid, eval_mul, eval_mul]
    simp only [eval_sub,eval_X,eval_C]
    exact ih.mul (h.sub_right _)

private theorem term_mirror {U j : ℕ} (small : j≤U) (r v : ℕ) (a R : ℤ) :
    term r v a R (U-j) ≡ term r v a R j [ZMOD (U:ℤ)] := by
  have d : ((U-j:ℕ):ℤ) ≡ -(j:ℤ) [ZMOD (U:ℤ)] := by
    rw [Nat.cast_sub small,Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  simpa only [term,(even_two_mul v).neg_pow,neg_sq] using
    (d.pow (2*v)).mul (grid_congr (d.pow 2) a R r)

private theorem minus_character (j : ℕ) :
    ((j%8=3 ∨ j%8=5) → c8 j = -c4 j) ∧ (¬(j%8=3 ∨ j%8=5) → c4 j-c8 j=0) := by
  simp only [c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> omega

/-- Two individual grids and both sign masks at the precision of the supplied
period. The antisymmetry is needed only at odd positions. -/
theorem grid_bounds {k : ℕ} (eight : 3≤k) (r v : ℕ) (w : ℕ → ℤ)
    (weight : ∀ j<2^k, Odd j → w (2^k-j) = -w j) :
    let U := 2^k
    let B := min k (bits 3 r+1)
    let S := min k (bits 4 r+2)
    (2:ℤ)^B ∣ sumGrid U r v 1 8 c4 w ∧ (2:ℤ)^B ∣ sumGrid U r v 1 8 c8 w ∧
    (2:ℤ)^S ∣ sumGrid U r v 1 16 (fun j => c4 j+c8 j) w ∧
    (2:ℤ)^S ∣ sumGrid U r v 9 16 (fun j => c4 j-c8 j) w := by
  let m := 4*2^(k-3)
  have eq : 2^k=2*m := by
    have a : k=(k-3)+3 := by omega
    conv_lhs => rw [a,pow_add]
    dsimp [m]
    ring
  have mp : 0<m := by dsimp [m]; positivity
  have mid : Even m := ⟨2*2^(k-3),by dsimp [m]; ring⟩
  have period : 8∣2*m := ⟨2^(k-3),by dsimp [m]; ring⟩
  have cap (t : ℕ) : (2:ℤ)^(min k t) ∣ ((2*m:ℕ):ℤ) := by
    rw [←eq]; push_cast; exact pow_dvd_pow _ (min_le_left _ _)
  have reduce (t : ℕ) : (2:ℤ)^(min k t) ∣ (2:ℤ)^t := pow_dvd_pow _ (min_le_right _ _)
  have individual (c : ℕ → ℤ) (j : ℕ) (odd : Odd j) :
      (2:ℤ)^(min k (bits 3 r+1)) ∣ 2*c j*term r v 1 8 j := by
    obtain ⟨z,h⟩ := (content 3 r).trans (odd_square_grid odd r)
    apply (reduce _).trans
    exact ⟨c j*(j:ℤ)^(2*v)*z,by unfold term; rw [h,pow_succ]; ring⟩
  have signed_entry (a : ℤ) (hchar : ℤ) (j : ℕ) (onGrid :
      (16:ℤ)^r*r.factorial ∣ (grid a 16 r).eval ((j:ℤ)^2)) :
      (2:ℤ)^(min k (bits 4 r+2)) ∣ 2*(2*hchar)*term r v a 16 j := by
    obtain ⟨z,h⟩ := (content 4 r).trans onGrid
    apply (reduce _).trans
    exact ⟨hchar*(j:ℤ)^(2*v)*z,by unfold term; rw [h,pow_add]; ring⟩
  have plus (j : ℕ) (_ : Odd j) :
      (2:ℤ)^(min k (bits 4 r+2)) ∣ 2*(c4 j+c8 j)*term r v 1 16 j := by
    by_cases cl : j%8=1 ∨ j%8=7
    · rw [←(PrimeFactors.EvenMomentPairBounds.characters j).2.1 cl,←two_mul]
      exact signed_entry 1 (c4 j) j (plus_grid cl r)
    · rw [(PrimeFactors.EvenMomentPairBounds.characters j).2.2 cl,mul_zero,zero_mul]
      exact dvd_zero _
  have minus (j : ℕ) (_ : Odd j) :
      (2:ℤ)^(min k (bits 4 r+2)) ∣ 2*(c4 j-c8 j)*term r v 9 16 j := by
    by_cases cl : j%8=3 ∨ j%8=5
    · rw [(minus_character j).1 cl,sub_neg_eq_add,←two_mul]
      exact signed_entry 9 (c4 j) j (minus_grid cl r)
    · rw [(minus_character j).2 cl,mul_zero,zero_mul]
      exact dvd_zero _
  dsimp only
  rw [eq] at weight ⊢
  apply And.intro (EvenMomentHigherDifferences.paired_sum mp mid (cap _)
    (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).1)
    (fun _ le => (PrimeFactors.EvenMomentPairBounds.mirror_chars period le).1) weight
    (fun _ le => term_mirror le _ _ _ _) (individual c4))
  apply And.intro (EvenMomentHigherDifferences.paired_sum mp mid (cap _)
    (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).2)
    (fun _ le => (PrimeFactors.EvenMomentPairBounds.mirror_chars period le).2) weight
    (fun _ le => term_mirror le _ _ _ _) (individual c8))
  constructor
  · exact EvenMomentHigherDifferences.paired_sum (c:=fun j => c4 j+c8 j) mp mid (cap _)
      (fun j e => by
        obtain ⟨h4,h8⟩ := (PrimeFactors.EvenMomentPairBounds.characters j).1 e
        dsimp only; rw [h4,h8]; decide)
      (fun _ le => by obtain ⟨a,b⟩ := PrimeFactors.EvenMomentPairBounds.mirror_chars period le; dsimp only; rw [a,b]; ring)
      weight (fun _ le => term_mirror le _ _ _ _) plus
  · exact EvenMomentHigherDifferences.paired_sum (c:=fun j => c4 j-c8 j) mp mid (cap _)
      (fun j e => by
        obtain ⟨h4,h8⟩ := (PrimeFactors.EvenMomentPairBounds.characters j).1 e
        dsimp only; rw [h4,h8]; decide)
      (fun _ le => by obtain ⟨a,b⟩ := PrimeFactors.EvenMomentPairBounds.mirror_chars period le; dsimp only; rw [a,b]; ring)
      weight (fun _ le => term_mirror le _ _ _ _) minus

/-- Degree seven supplies both signed recurrences modulo 2³². -/
theorem degree_seven_32 (v : ℕ) (w : ℕ → ℤ)
    (weight : ∀ j<2^32, Odd j → w (2^32-j) = -w j) :
    (2:ℤ)^32 ∣ sumGrid (2^32) 7 v 1 16 (fun j => c4 j+c8 j) w ∧
    (2:ℤ)^32 ∣ sumGrid (2^32) 7 v 9 16 (fun j => c4 j-c8 j) w := by
  have h := (grid_bounds (k:=32) (by decide) 7 v w weight).2.2
  have early : min 32 (bits 4 7+2)=32 := by
    rw [bits,DifferenceLane.factorial_bits]
    norm_num [Nat.digits_of_two_le_of_pos]
  rwa [early] at h

private theorem sixth_obstruction (a : ℤ) {Q : Polynomial ℤ} (mon : Q.Monic)
    (deg : Q.natDegree=6) : ¬ ∀ i : ℕ, i≤6 → (2:ℤ)^30 ∣ Q.eval (a+16*i) := by
  intro h
  let f (i : ℕ) := Q.eval (a+16*i)
  have form (i : ℕ) : f i = ∑ t∈range 7, Q.coeff t*(a+16*i)^t :=
    eval_eq_sum_range' (by omega) _
  have lc : Q.coeff 6=1 := deg ▸ mon.coeff_natDegree
  have top : f 6-6*f 5+15*f 4-20*f 3+15*f 2-6*f 1+f 0=16^6*720 := by
    simp only [form,sum_range_succ,sum_range_zero,lc]
    ring
  have val (i : ℕ) (le : i≤6) : (2:ℤ)^30 ∣ f i := h i le
  have D := ((((((val 6 (by decide)).sub ((val 5 (by decide)).mul_left 6)).add
    ((val 4 (by decide)).mul_left 15)).sub ((val 3 (by decide)).mul_left 20)).add
    ((val 2 (by decide)).mul_left 15)).sub ((val 1 (by decide)).mul_left 6)).add (val 0 (by decide))
  rw [top] at D
  exact (by decide : ¬(2:ℤ)^30 ∣ 16^6*720) D

private theorem small_degree_obstruction (a : ℤ) {P : Polynomial ℤ} (mon : P.Monic)
    (deg : P.natDegree≤6) : ¬ ∀ i : ℕ, i≤6 → (2:ℤ)^30 ∣ P.eval (a+16*i) := by
  intro h
  let T : Polynomial ℤ := X^(6-P.natDegree)
  have tmon : T.Monic := monic_X.pow _
  have hi : (P*T).natDegree=6 := by
    rw [natDegree_mul mon.ne_zero tmon.ne_zero, natDegree_X_pow]
    omega
  apply sixth_obstruction a (mon.mul tmon) hi
  intro i le
  rw [eval_mul]
  exact dvd_mul_of_dvd_left (h i le) _

/-- Choose the character sum or difference. -/
noncomputable def mask (plus : Bool) (j : ℕ) : ℤ := if plus then c4 j+c8 j else c4 j-c8 j

private theorem mask_on_square (plus : Bool) {j : ℕ}
    (square : j^2%16 = if plus then 1 else 9) : mask plus j=2 ∨ mask plus j = -2 := by
  have shape : (j%16)^2%16 = if plus then 1 else 9 := by rwa [←Nat.pow_mod]
  have same : mask plus (j%16)=mask plus j := by
    simp only [mask,c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight,
      Nat.mod_mod_of_dvd j (by decide : 2∣16),Nat.mod_mod_of_dvd j (by decide : 4∣16),
      Nat.mod_mod_of_dvd j (by decide : 8∣16)]
  have table : ∀ pl : Bool, ∀ b : Fin 16, b.val^2%16 = (if pl then 1 else 9) →
      mask pl b.val=2 ∨ mask pl b.val = -2 := by
    simp only [mask,c4,c8,ZMod.χ₄_nat_eq_if_mod_four,ZMod.χ₈'_nat_eq_if_mod_eight]
    decide
  rw [←same]
  exact table plus ⟨j%16,Nat.mod_lt _ (by decide)⟩ shape

private theorem polynomial_congr {x y n : ℤ} (P : Polynomial ℤ) (h : x≡y [ZMOD n]) :
    P.eval x ≡ P.eval y [ZMOD n] :=
  Int.modEq_iff_dvd.mpr (h.dvd.trans (Polynomial.sub_dvd_eval_sub y x P))

/-- At 32 bits, every fixed monic polynomial of degree at most six fails
for some antisymmetric integer weight at starting order zero, for each
sign mask separately. The weight is free in this assertion. -/
theorem no_degree_six_32 (plus : Bool) (P : Polynomial ℤ) (mon : P.Monic) (deg : P.natDegree≤6) :
    ∃ w : ℕ → ℤ, (∀ j<2^32, Odd j → w (2^32-j) = -w j) ∧
      ¬ (2:ℤ)^32 ∣ ∑ j∈range (2^32),mask plus j*w j*P.eval ((j:ℤ)^2) := by
  let a : ℕ := if plus then 1 else 9
  by_contra! allWeights
  apply small_degree_obstruction (a:ℤ) mon deg
  intro i _
  have low : (a+16*i)%8=1 := by cases plus <;> dsimp [a] <;> omega
  obtain ⟨u,hu⟩ := PrimePowerSumFilter.normalizing_unit low 32
  let j := (u : ZMod (2^32)).val
  have small : j<2^32 := ZMod.val_lt _
  have nat_eq : j^2 ≡ a+16*i [MOD 2^32] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast at hu ⊢
    simpa only [j,ZMod.natCast_zmod_val,pow_two] using hu
  have square : j^2%16 = if plus then 1 else 9 := by
    have h : j^2%16=(a+16*i)%16 := nat_eq.of_dvd (by decide : 16∣2^32)
    rw [h]
    cases plus <;> dsimp [a] <;> omega
  have pos : 0<j := by
    by_contra! h
    have : j=0 := Nat.eq_zero_of_le_zero h
    cases plus <;> simp [this] at square
  have canti : mask plus (2^32-j) = -mask plus j := by
    obtain ⟨h4,h8⟩ := PrimeFactors.EvenMomentPairBounds.mirror_chars (by decide : 8∣2^32) small.le
    unfold mask
    rw [h4,h8]
    split <;> ring
  have reflected : ((2^32-j : ℕ):ℤ)≡ -(j:ℤ) [ZMOD 2^32] := by
    rw [Nat.cast_sub small.le,Int.modEq_iff_dvd]; push_cast; exact ⟨-1,by ring⟩
  have h := EvenMomentHigherDifferences.supported_sum pos small (mask plus)
    (fun x => P.eval ((x:ℤ)^2)) canti (polynomial_congr P (by simpa only [neg_sq] using reflected.pow 2))
  have forced := allWeights (EvenMomentHigherDifferences.oppositeWeight (2^32) j)
    (fun x hx _ => EvenMomentHigherDifferences.opposite_antisymmetric small.le x hx.le)
  have row := dvd_add h.dvd forced
  rw [sub_add_cancel] at row
  have four : (2:ℤ)^30 ∣ P.eval ((j:ℤ)^2) := by
    rcases mask_on_square plus square with h|h <;> rw [h] at row <;> norm_num at row ⊢ <;> omega
  have shifted : (j:ℤ)^2≡(a:ℤ)+16*(i:ℤ) [ZMOD 2^32] := by exact_mod_cast Int.natCast_modEq_iff.mpr nat_eq
  have back := dvd_add ((polynomial_congr P shifted).of_dvd (by decide : (2:ℤ)^30∣2^32)).dvd four
  simpa only [sub_add_cancel] using back

end PrimeFactors.EvenMomentFactorialBounds
