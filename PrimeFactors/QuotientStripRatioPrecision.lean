import PrimeFactors.QuotientStripRatioBlocker
import PrimeFactors.QuotientStripTwoHits

/-!
# Three possible allocations from a supplied ratio interval

Fix the product and a closed interval containing the possible ratio of its
real factor coordinates. Distinct reduced allocations with denominator at
most numerator and multiplier at most `r` have centers spaced by at least
`1/r`. An interval narrower than this contains at most one center. The
blocking theorem leaves at most one additional admissible allocation on
each side, even when the factor coordinates vary between allocations.
-/

namespace PrimeFactors.QuotientStripRatioPrecision

open QuotientStripTwoHits QuotientStripRatioBlocker

/-- Reduced allocation's central ratio. The results below require a positive denominator. -/
noncomputable def center (A : Pair) : ℝ := (A.1:ℝ)/A.2

/-- Each candidate may use its own positive factor coordinates of the same product.
The supplied interval constrains the ratio of those coordinates. -/
structure Candidate (N : ℝ) (r : ℕ) (L H : ℝ) (A : Pair) : Prop where
  ordered : A.2≤A.1
  reduced : A.1.Coprime A.2
  witness : ∃ x y : ℝ, 0<x ∧ 0<y ∧ x*y=N ∧ L≤y/x ∧ y/x≤H ∧ Accept x y r A

private theorem bounds {N L H : ℝ} {r : ℕ} {A : Pair} (h : Candidate N r L H A) :
    0<A.1 ∧ 0<A.2 ∧ A.1*A.2≤r := by
  obtain ⟨_,_,_,_,_,_,_,ok⟩ := h.witness
  exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

private theorem cross_lt {A B : Pair} (bp : 0<A.2) (vp : 0<B.2) (lt : center A<center B) :
    A.1*B.2<A.2*B.1 := by
  have ineq := (div_lt_div_iff₀ (by exact_mod_cast bp : (0:ℝ)<A.2)
    (by exact_mod_cast vp : (0:ℝ)<B.2)).mp lt
  rw [mul_comm (B.1:ℝ)] at ineq
  exact_mod_cast ineq

/-- Ordered centers of two eligible weights have spacing at least the reciprocal
of the multiplier cap. The bound uses only their integer weights. -/
theorem spacing {r : ℕ} {A B : Pair} (bp : 0<A.2) (vp : 0<B.2)
    (aord : A.2≤A.1) (bord : B.2≤B.1) (acap : A.1*A.2≤r) (bcap : B.1*B.2≤r)
    (lt : center A<center B) : 1/(r:ℝ)≤center B-center A := by
  have product : A.2*B.2≤r := by
    rcases le_total A.2 B.2 with le|le
    · exact (Nat.mul_le_mul_right B.2 (le.trans bord)).trans bcap
    · exact (Nat.mul_le_mul aord le).trans acap
  have bp' : (0:ℝ)<A.2 := by exact_mod_cast bp
  have vp' : (0:ℝ)<B.2 := by exact_mod_cast vp
  have step : (A.1:ℝ)*B.2+1≤A.2*B.1 := by exact_mod_cast cross_lt bp vp lt
  have inv := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (mul_pos bp' vp')
    (by exact_mod_cast product : (A.2:ℝ)*B.2≤r)
  apply inv.trans
  calc 1/((A.2:ℝ)*B.2) ≤ ((A.2:ℝ)*B.1-A.1*B.2)/(A.2*B.2) :=
         div_le_div_of_nonneg_right (by linarith only [step]) (mul_pos bp' vp').le
       _ = center B-center A := by unfold center; field_simp; ring

/-- If two admissible centers are ordered, the interval extends above the
lower center and below the higher center. This holds for independent witnesses
and also excludes the boundary case of crossing a center exactly. -/
theorem ordered_centers {N L H : ℝ} {r : ℕ} {A B : Pair}
    (a : Candidate N r L H A) (b : Candidate N r L H B) (lt : center A<center B) :
    L<center B ∧ center A<H := by
  obtain ⟨x,y,xp,yp,_,lower,_,okA⟩ := a.witness
  obtain ⟨w,z,wp,zp,_,_,upper,okB⟩ := b.witness
  have bp : (0:ℝ)<A.2 := by exact_mod_cast okA.2.1
  have vp : (0:ℝ)<B.2 := by exact_mod_cast okB.2.1
  have ab := Nat.mul_pos okA.1 okA.2.1
  have uv := Nat.mul_pos okB.1 okB.2.1
  have det := cross_lt okA.2.1 okB.2.1 lt
  constructor
  · by_contra! below
    have side := (div_le_div_iff₀ vp xp).mp (below.trans lower)
    exact cannot_cross xp yp ab uv okB.2.2.1 (Or.inl ⟨det,by simpa only [mul_comm y] using side⟩) okA.2.2.2
  · by_contra! above
    have side := (div_le_div_iff₀ wp bp).mp (upper.trans above)
    exact cannot_cross wp zp uv ab okA.2.2.1 (Or.inr ⟨by simpa only [Nat.mul_comm] using det,
      by simpa only [mul_comm z] using side⟩) okB.2.2.2

/-- Positions zero, one and two correspond to a center below the interval,
in the closed interval, and above the interval. -/
noncomputable def region (L H : ℝ) (A : Pair) : Fin 3 :=
  if center A<L then 0 else if H<center A then 2 else 1

/-- In a sufficiently narrow interval, two candidates in the same region
have identical reduced weights. -/
theorem region_unique {N L H : ℝ} {r : ℕ} {A B : Pair} (width : H-L<1/(r:ℝ))
    (a : Candidate N r L H A) (b : Candidate N r L H B)
    (equal : region L H A=region L H B) : A=B := by
  have distinct {A B : Pair} (a : Candidate N r L H A) (b : Candidate N r L H B)
      (order : center A<center B) : region L H A≠region L H B := by
    obtain ⟨_,bp,acap⟩ := bounds a
    obtain ⟨_,vp,bcap⟩ := bounds b
    obtain ⟨Bl,Ah⟩ := ordered_centers a b order
    have step := spacing bp vp a.ordered b.ordered acap bcap order
    unfold region
    split_ifs <;> first | decide | linarith
  rcases lt_trichotomy (center A) (center B) with lt|eqn|gt
  · exact (distinct a b lt equal).elim
  · have ha := bounds a
    have hb := bounds b
    have cross := (div_eq_div_iff
      (by exact_mod_cast ha.2.1.ne' : (A.2:ℝ)≠0)
      (by exact_mod_cast hb.2.1.ne' : (B.2:ℝ)≠0)).mp eqn
    rw [mul_comm (B.1:ℝ)] at cross
    exact same_pair a.reduced b.reduced ha.1 (by exact_mod_cast cross)
  · exact (distinct b a gt equal.symm).elim

/-- At most one candidate's center lies in each of the three regions. -/
theorem one_per_region {N L H : ℝ} {r : ℕ} (width : H-L<1/(r:ℝ)) (S : Finset Pair)
    (all : ∀ A∈S, Candidate N r L H A) (i : Fin 3) :
    (S.filter (fun A => region L H A=i)).card≤1 := by
  apply Finset.card_le_one.mpr
  intro A am B bm
  obtain ⟨memA,whereA⟩ := Finset.mem_filter.mp am
  obtain ⟨memB,whereB⟩ := Finset.mem_filter.mp bm
  exact region_unique width (all A memA) (all B memB) (whereA.trans whereB.symm)

/-- The interval and product are common to all candidates while their factor
coordinates can differ. At most three distinct reduced allocations survive. -/
theorem at_most_three {N L H : ℝ} {r : ℕ} (width : H-L<1/(r:ℝ)) (S : Finset Pair)
    (all : ∀ A∈S, Candidate N r L H A) : S.card≤3 := by
  have inj : Set.InjOn (region L H) (S:Set Pair) :=
    fun A am B bm => region_unique width (all A am) (all B bm)
  calc S.card = (S.image (region L H)).card := (Finset.card_image_of_injOn inj).symm
       _ ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
       _ = 3 := Fintype.card_fin _

set_option exponentiation.threshold 4096 in
/-- For a product below 2^2048 and a cap with `r³ ≤ N`, an externally supplied
ratio interval of width at most `2⁻⁶⁸³` leaves at most three allocations. -/
theorem full_width {N r : ℕ} {L H : ℝ} (bits : N<2^2048) (cube : r^3≤N)
    (width : H-L≤1/(2:ℝ)^683) (S : Finset Pair) (all : ∀ A∈S, Candidate (N:ℝ) r L H A) :
    S.card≤3 := by
  by_cases empty : S=∅
  · simp [empty]
  obtain ⟨A,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨ap,bp,acap⟩ := bounds (all A mem)
  have rp := (Nat.mul_pos ap bp).trans_le acap
  have cap : r<2^683 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
    exact (cube.trans_lt bits).trans_le (by decide +kernel)
  have strict := one_div_lt_one_div_of_lt (by exact_mod_cast rp : (0:ℝ)<r)
    (by exact_mod_cast cap : (r:ℝ)<2^683)
  exact at_most_three (width.trans_lt strict) S all

/-- Three is attained in the relaxation. The interval contains the actual
ratio `19/13` of the product 247. Each of the two exterior allocations has
its own rational factor coordinates of that same product. -/
theorem three_attained :
    let L : ℝ := 7/5
    let H : ℝ := 25/16
    let S : Finset Pair := {(1,1),(3,2),(2,1)}
    Nat.Prime 13 ∧ Nat.Prime 19 ∧ 13*19=247 ∧ 6^3≤247 ∧ 247<7^3 ∧
      L≤19/13 ∧ 19/13≤H ∧ H-L<1/6 ∧ S.card=3 ∧
      ∀ A∈S, Candidate 247 6 L H A := by
  dsimp only
  refine ⟨by decide,by decide,by decide,by decide,by decide,by norm_num,by norm_num,
    by norm_num,by decide,?_⟩
  intro A mem
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl
  · refine ⟨by decide,by decide,53/4,988/53,?_⟩
    norm_num [Accept,QuotientStripRealFirst.admitted,QuotientStripRealFirst.gapLimit]
  · refine ⟨by decide,by decide,13,19,?_⟩
    norm_num [Accept,QuotientStripRealFirst.admitted,QuotientStripRealFirst.gapLimit]
  · refine ⟨by decide,by decide,63/5,1235/63,?_⟩
    norm_num [Accept,QuotientStripRealFirst.admitted,QuotientStripRealFirst.gapLimit]

end PrimeFactors.QuotientStripRatioPrecision
