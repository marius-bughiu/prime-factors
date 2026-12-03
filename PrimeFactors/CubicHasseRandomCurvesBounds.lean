import PrimeFactors.CubicHasseRandomCurvesOrdinary
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Classical Deuring/class-number inputs and an explicit unconditional
analytic estimate, followed by the finite-width probability calculation. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurvesBounds
open CubicHasseRandomCurvesPopulation
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def conductor (p : ℕ) := if p%4=1 then 4*p else p

/-- External inputs: H is the class number of Q(√−p); L is its primitive
quadratic L-value at 1. The Deuring counts identify the actual computed j-labels.
Johnston–Ramaré–Trudgian, 2023, Theorem 2 supplies the last inequality. -/
structure Published (p : ℕ) [Fact p.Prime] where
  H : ℕ
  L : ℝ
  positive : 0<H
  deuring : if p%4=1 then 2*(ss p).card=H else
    (ss p).card=if p%8=3 then 2*H else H
  class_formula : Real.pi*H=Real.sqrt (conductor p)*L
  L_bound : 5*10^50≤conductor p → L≤(9/20:ℝ)*Real.log (conductor p)

/-- The regular finite-field model has a nonempty supersingular fiber. -/
theorem exists_supersingular (input : Published p) : 0<(ss p).card := by
  have d:=input.deuring
  have :=input.positive
  split_ifs at d <;> omega

private theorem mass (input : Published p) : Real.pi*(ss p).card≤2*Real.sqrt p*input.L := by
  have df:=input.class_formula
  have de:=input.deuring
  by_cases a : p%4=1
  · rw [if_pos a] at de
    rw [conductor,if_pos a,Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by norm_num)] at df
    norm_num at df
    rw [←de,Nat.cast_mul,Nat.cast_ofNat] at df
    nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) (ss p).card)]
  · rw [if_neg a] at de
    rw [conductor,if_neg a] at df
    split_ifs at de
    · rw [de,Nat.cast_mul,Nat.cast_ofNat];linarith
    · rw [de];nlinarith [mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α:=ℝ) input.H)]

theorem local_density (input : Published p) (low : 2^1023≤p) (high : p<2^1024) :
    ((ss p).card:ℝ)/p < 210/Real.sqrt p := by
  have dl : p≤conductor p:=by dsimp [conductor];split_ifs <;> omega
  have du : conductor p≤2^1026:=by dsimp [conductor];split_ifs <;> omega
  have pos : 0 < (p:ℝ):=by exact_mod_cast (Fact.out : p.Prime).pos
  have dp : 0 < (conductor p:ℝ):=by exact_mod_cast (lt_of_lt_of_le (Fact.out : p.Prime).pos dl)
  have sq : 0<Real.sqrt p:=Real.sqrt_pos.mpr pos
  have logb:=Real.log_le_log dp (show (conductor p:ℝ)≤(2:ℝ)^1026 by exact_mod_cast du)
  rw [Real.log_pow] at logb
  have l:=input.L_bound (by omega)
  have lsmall : input.L<329 := by
    have := Real.log_two_lt_d9
    norm_num at logb
    linarith
  have m:=mass input
  have h : ((ss p).card:ℝ)<210*Real.sqrt p:=by
    by_contra! contra
    have x:=mul_le_mul_of_nonneg_left contra Real.pi_pos.le
    have y:=mul_lt_mul_of_pos_left lsmall (show 0<2*Real.sqrt p by positivity)
    have z:=mul_lt_mul_of_pos_right Real.pi_gt_d2 (show 0<210*Real.sqrt p by positivity)
    linarith
  rw [div_lt_div_iff₀ pos sq]
  have z:=mul_lt_mul_of_pos_right h sq
  simpa only [mul_assoc,Real.mul_self_sqrt pos.le] using z

/-- Every mixed, matched-CM, or other pair of primes in the full-size range
has the same upper barrier for a single uniform good coefficient pair. -/
theorem full_width (A : Published p) (B : Published q) (pl : 2^1023≤p) (ql : 2^1023≤q)
    (pu : p<2^1024) (qu : q<2^1024) (full : 2^2047≤p*q) : rate p q<1/(2:ℝ)^503 := by
  let R : ℝ:=2^512
  let x:=Real.sqrt p
  let y:=Real.sqrt q
  have pp : 0<(p:ℝ):=by exact_mod_cast (Fact.out : p.Prime).pos
  have qp : 0<(q:ℝ):=by exact_mod_cast (Fact.out : q.Prime).pos
  have xp : 0<x:=Real.sqrt_pos.mpr pp
  have yp : 0<y:=Real.sqrt_pos.mpr qp
  have rp : 0<R:=by dsimp [R];positivity
  have R2 : R^2=(2:ℝ)^1024:=by dsimp only [R];rw [←pow_mul]
  have xR : x≤R:= by
    apply (Real.sqrt_le_iff).mpr;exact ⟨rp.le,R2 ▸ (by exact_mod_cast pu.le)⟩
  have yR : y≤R:= by
    apply (Real.sqrt_le_iff).mpr;exact ⟨rp.le,R2 ▸ (by exact_mod_cast qu.le)⟩
  have square : (x*y)^2=(p:ℝ)*q:=by rw [mul_pow,Real.sq_sqrt pp.le,Real.sq_sqrt qp.le]
  have lower : (7*R^2)^2≤(10*(x*y))^2:=by
    rw [mul_pow (10:ℝ),square,R2,mul_pow,←pow_mul]
    have w : (2:ℝ)^2047≤(p:ℝ)*q:=by exact_mod_cast full
    linarith only [show (7:ℝ)^2*2^(1024*2)≤10^2*2^2047 by norm_num,w]
  have bound : 7*R^2≤10*(x*y):=le_of_sq_le_sq lower (by positivity)
  have gaps := mul_nonneg (sub_nonneg.mpr xR) (sub_nonneg.mpr yR)
  have cap : 210/x+210/y≤510/R:=by
    rw [div_add_div _ _ xp.ne' yp.ne',div_le_div_iff₀ (mul_pos xp yp) rp]
    nlinarith only [bound,gaps]
  have lp:=local_density A pl pu;have lq:=local_density B ql qu
  have adj : 0≤2*((ss p).card/(p:ℝ))*((ss q).card/(q:ℝ)):=by positivity
  have scaled : 510/R<1/(2:ℝ)^503:=by dsimp [R];norm_num
  change _ < 1 / (2:ℝ)^503
  dsimp only [rate]
  change ((ss p).card:ℝ)/p<210/x at lp
  change ((ss q).card:ℝ)/q<210/y at lq
  linarith only [lp,lq,adj,cap,scaled]

/-- A suitable coefficient pair exists for every eligible input, even if a
fixed rational-CM list has no separator there. Only the supersingular
positivity input at p is needed for this existence transfer. -/
theorem exists_separator (co : p.Coprime q) (lp : 3<p) (lq : 3<q) (sp : 0<(ss p).card) :
    (separates co).Nonempty := by
  apply Finset.card_pos.mp
  rw [(counts co lp lq).2]
  have z:=CubicHasseRandomCurvesOrdinary.ordinary lq
  have good : 0<q-(ss q).card:=by omega
  have a : 0<p-1:=by omega
  have b : 0<q-1:=by omega
  positivity

/-- At least one success in m independent draws from the same uniform good
sample. The union bound also applies if only the marginals are uniform. -/
theorem trials (A : Published p) (B : Published q) (pl : 2^1023≤p) (ql : 2^1023≤q)
    (pu : p<2^1024) (qu : q<2^1024) (full : 2^2047≤p*q) {m : ℕ} (runs : 0<m) :
    1-(1-rate p q)^m < m/(2:ℝ)^503 := by
  have c:=full_width A B pl ql pu qu full
  have le : -2≤ -rate p q:=by
    linarith only [c,show 1/(2:ℝ)^503≤2 by norm_num]
  have bern:=one_add_mul_le_pow le m
  have bound:=mul_lt_mul_of_pos_left c (show 0<(m:ℝ) by exact_mod_cast runs)
  rw [mul_one_div] at bound
  simp only [←sub_eq_add_neg,mul_neg] at bern
  linarith

end PrimeFactors.CubicHasseRandomCurvesBounds
