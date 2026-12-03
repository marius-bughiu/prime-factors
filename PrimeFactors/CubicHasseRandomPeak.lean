import PrimeFactors.CubicHasseDegreeGapMeasurement
import PrimeFactors.CubicHasseRandomCurvesBounds
import PrimeFactors.CubicHasseRandomCurvesContent

/-! Exact frequency of an all-zero word among uniform smooth models. Every
other word has a finite measured order and the three-candidate inverse. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomPeak

open Finset Polynomial CubicHasseRandomCurves CubicHasseRandomCurvesPopulation
open CubicHasseRandomCurvesContent CubicHasseRandomCurvesBounds CubicHasseGeneralPeak
open CubicHasseSeparation CubicHasseCoefficient CubicCoefficientSampling
open scoped Classical Polynomial
open private left_cast from PrimeFactors.CubicCoefficientSampling
open private right_cast smooth from PrimeFactors.CubicHasseRandomCurvesContent

set_option exponentiation.threshold 4096

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

def silent (co : p.Coprime q) := sample co (forms p (ss p)) (forms q (ss q))

private theorem branch_zero {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (op : Odd p) (oq : Odd q)
    (diff:p≠q) (band:q<2*p) (F : ℤ[X]) (u : Row (ZMod p)) (sm : delta u≠0)
    (eq : reduction F p=poly u) :
    (localPoly F p q).degree=⊥ ↔ own ((p-1)/2) u=0 := by
  obtain ⟨h,hp⟩:=op
  obtain ⟨k,hq⟩:=oq
  obtain ⟨dg,sep⟩:=smooth u sm
  have survive:=CubicHasseTranslationObstruction.partner_shift hq diff.symm band dg sep
  rw [local_degree,eq,show (q-1)/2=k by omega,show p-1=2*h by omega,show 2*h/2=h by omega,own]
  split_ifs with z
  · simp [z]
  · simp [z,survive]

/-- The measured word is zero precisely at pairs of supersingular labels.
This is checked at every starting integer on the same public cutoff. -/
theorem mem_silent (co : p.Coprime q) (lp : 3<p) (lq : 3<q) (diff:p≠q)
    (pq:p<2*q) (qp:q<2*p) {r : Row (ZMod (p*q))} (good:r∈population co) (s : ℤ) :
    r∈silent co ↔ measured (integerModel r) (p*q) s=⊥ := by
  obtain ⟨left,right⟩:=(mem_population co lp lq r).mp good
  have l : reduction (integerModel r) p=poly (rowCRT co r).1:=by
    simp only [integerModel,reduction,poly,left_cast,map_C,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
  have t : reduction (integerModel r) q=poly (rowCRT co r).2:=by
    simp only [integerModel,reduction,poly,right_cast,map_C,Polynomial.map_mul,Polynomial.map_add,
      Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
  have deg : (integerModel r).natDegree≤3:=by unfold integerModel;compute_degree
  have op:=(Fact.out : p.Prime).odd_of_ne_two (by omega)
  have oq:=(Fact.out : q.Prime).odd_of_ne_two (by omega)
  rw [exact_peak op oq diff pq qp _ deg,sup_eq_bot_iff,branch_zero op oq diff qp _ _ left l,
    branch_zero oq op diff.symm pq _ _ right t]
  simp [silent,sample,mem_forms lp,mem_forms lq,left,right,local_zero lp left,local_zero lq right]

/-- Every sample outside the all-zero event gives an observed natural order
whose three public candidates include at least one of the true primes. -/
theorem inverse (co:p.Coprime q) (lp:3<p) (lq:3<q) (diff:p≠q)
    (pq:p<2*q) (qp:q<2*p) {r : Row (ZMod (p*q))} (good:r∈population co)
    (present:r∉silent co) (s : ℤ) :
    ∃D:ℕ,measured (integerModel r) (p*q) s=(D:WithBot ℕ) ∧
      (p∈CubicHasseDegreeGapDecoder.candidates (p*q) D ∨
       q∈CubicHasseDegreeGapDecoder.candidates (p*q) D) := by
  obtain ⟨D,eq⟩:=WithBot.ne_bot_iff_exists.mp ((mem_silent co lp lq diff pq qp good s).not.mp present)
  have reduced (l : ℕ) [Fact l.Prime] : (reduction (integerModel r) l).natDegree=3 := by
    simp only [integerModel,reduction,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C]
    compute_degree <;> norm_num
  have deg : (integerModel r).natDegree≤3:=by unfold integerModel;compute_degree
  exact ⟨D,eq.symm,CubicHasseDegreeGapMeasurement.recover_factor
    ((Fact.out : p.Prime).odd_of_ne_two (by omega)) ((Fact.out : q.Prime).odd_of_ne_two (by omega))
    diff pq qp _ deg (reduced p) (reduced q) s eq.symm⟩

theorem probability (co:p.Coprime q) (lp:3<p) (lq:3<q) :
    ((silent co).card:ℝ)/(population co).card =
      ((ss p).card/(p:ℝ))*((ss q).card/(q:ℝ)) := by
  rw [silent,sample_card,form_count lp,form_count lq,(counts co lp lq).1]
  simp only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  have p1 : (p:ℝ)-1≠0:=by exact_mod_cast (show (p:ℤ)-1≠0 by omega)
  have q1 : (q:ℝ)-1≠0:=by exact_mod_cast (show (q:ℤ)-1≠0 by omega)
  have p0 : (p:ℝ)≠0:=by positivity
  have q0 : (q:ℝ)≠0:=by positivity
  field_simp [p0,q0,p1,q1];ring

/-- At most one part in 2^1008 of the uniform smooth sample has no
finite order, using the explicit prime-field class-number estimates. -/
theorem full_width (co:p.Coprime q) (P : Published p) (Q : Published q)
    (pl:2^1023≤p) (ql:2^1023≤q) (pu:p<2^1024) (qu:q<2^1024) (full:2^2047≤p*q) :
    ((silent co).card:ℝ)/(population co).card < 1/(2:ℝ)^1008 := by
  rw [probability co (by omega) (by omega)]
  have l:=local_density P pl pu
  have r:=local_density Q ql qu
  have pp:0<(p:ℝ):=by exact_mod_cast (Fact.out : p.Prime).pos
  have qp:0<(q:ℝ):=by exact_mod_cast (Fact.out : q.Prime).pos
  have sp:=Real.sqrt_pos.mpr pp
  have sq:=Real.sqrt_pos.mpr qp
  have alt:=mul_lt_mul_of_pos_left r (by positivity : 0<(210:ℝ)/Real.sqrt p)
  have hn : (2:ℝ)^2047≤(p:ℝ)*q:=by exact_mod_cast full
  have room : (44100*(2:ℝ)^1008)^2 < (2:ℝ)^2047 := by norm_num
  have prod : (Real.sqrt p*Real.sqrt q)^2=(p:ℝ)*q := by rw [mul_pow,Real.sq_sqrt pp.le,Real.sq_sqrt qp.le]
  have bound : 44100*(2:ℝ)^1008 < Real.sqrt p*Real.sqrt q := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [prod];exact room.trans_le hn
  calc
    _ ≤ (210/Real.sqrt p)*((ss q).card/(q:ℝ)) :=
      mul_le_mul_of_nonneg_right l.le (by positivity)
    _ < (210/Real.sqrt p)*(210/Real.sqrt q) := alt
    _ < _ := by
      rw [div_mul_div_comm,div_lt_div_iff₀ (mul_pos sp sq) (by positivity)]
      linarith only [bound]

end PrimeFactors.CubicHasseRandomPeak
