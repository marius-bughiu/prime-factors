import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Data.Real.Pi.Bounds
import PrimeFactors.OddGridThirteenCertificate

/-! Six positive rational evaluations give the integral of every odd
polynomial of degree at most eleven against the positive sine half-wave.
They bound the correlation attainable by the uniform polynomial criterion. -/
namespace PrimeFactors.OddGridDegreeElevenLimit

open Finset MeasureTheory Real

private def locations : Fin 6→ℕ := ![36,37,74,76,97,98]

private def numerator : Fin 6→ℕ :=
  ![568322682563228003267818211498340495,48307290084296097317271246364917760,
    319889134552658230752418259567500512,307582374891482733052147977919596267,
    563566306074859087174764439035985920,64073587692825042672048897662123680]

private def denom : ℕ := 1302401860372027461438356318167053240

noncomputable def node (j : Fin 6) : ℚ := locations j/100

noncomputable def weight (j : Fin 6) : ℚ := numerator j/denom

noncomputable def eval (c : Fin 6→ℝ) (x : ℝ) := ∑i : Fin 6, c i*x^(2*i.val+1)

private theorem exact_nodes : ∀ i : Fin 6,
    (∏j∈range i.val,(2*(j:ℚ)+2)/(2*j+3))=∑j : Fin 6,weight j*(node j)^(2*i.val+1) := by
  decide +kernel

private theorem price : 2*(∑j : Fin 6,weight j)<(11:ℚ)/12*(314/100) := by decide +kernel

/-- The six weighted evaluations give the exact positive-half-wave integral. -/
theorem quadrature (c : Fin 6→ℝ) :
    (∫ x in (0:ℝ)..π, eval c (sin x))=2*∑j : Fin 6,(weight j:ℝ)*eval c (node j:ℝ) := by
  let F (i : Fin 6) (x : ℝ) := c i*sin x^(2*i.val+1)
  have integrable (i : Fin 6) : IntervalIntegrable (F i) MeasureTheory.volume 0 π :=
    (continuous_const.mul (continuous_sin.pow _)).intervalIntegrable ..
  have sum := intervalIntegral.integral_finset_sum (s:=(univ : Finset (Fin 6))) (fun i _=>integrable i)
  change (∫x in (0:ℝ)..π, eval c (sin x)) = ∑i : Fin 6,∫x in (0:ℝ)..π, F i x at sum
  have local' (i : Fin 6) : (∫x in (0:ℝ)..π, F i x)=c i*(2*∑j : Fin 6,(weight j:ℝ)*(node j:ℝ)^(2*i.val+1)) := by
    have eq := congrArg (fun x : ℚ=>(x:ℝ)) (exact_nodes i)
    push_cast at eq
    rw [show (∫x in (0:ℝ)..π,F i x) = c i*(∫x in (0:ℝ)..π,sin x^(2*i.val+1)) from intervalIntegral.integral_const_mul ..,
      integral_sin_pow_odd,eq]
  rw [sum]; simp only [local',eval,mul_sum]
  rw [sum_comm]; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _; ring

/-- Bounding the polynomial at only six nodes already prevents a normalized
positive-half-wave correlation of 11/12. -/
theorem below_threshold (c : Fin 6→ℝ) (cap : ∀j,eval c (node j:ℝ)≤1) :
    (∫x in (0:ℝ)..π,eval c (sin x))/π < 11/12 := by
  rw [div_lt_iff₀ pi_pos,quadrature]
  have mono : (∑j : Fin 6,(weight j:ℝ)*eval c (node j:ℝ))≤∑j : Fin 6,(weight j:ℝ) := by
    apply sum_le_sum; intro j _
    apply mul_le_of_le_one_right _ (cap j)
    simp only [weight,Rat.cast_div,Rat.cast_natCast]; positivity
  have cut := (Rat.cast_lt (K:=ℝ)).mpr price
  push_cast at cut
  linarith only [cut,mono,pi_gt_d2]

/-- In particular, this applies to every polynomial bounded by one on [0,1]. -/
theorem uniform (c : Fin 6→ℝ) (bounded : ∀x : ℝ,0≤x → x≤1 → eval c x≤1) :
    (∫x in (0:ℝ)..π,eval c (sin x))/π < 11/12 := by
  apply below_threshold; intro j; apply bounded
  · simp only [node,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]; positivity
  · have all' : ∀ i : Fin 6,node i≤1 := by decide +kernel
    exact_mod_cast all' j

/-- The particular degree-thirteen polynomial passes the same continuum criterion. -/
theorem degree_thirteen_passes : 11/12 <
    (∫x in (0:ℝ)..π,OddGridThirteenCertificate.poly (sin x))/π := by
  let c (i : Fin 7) : ℚ := (OddGridThirteenCertificate.coeff i:ℚ)/OddGridThirteenCertificate.denominator
  have numeric : (11:ℚ)/12*(22/7)< ∑i : Fin 7,c i*(2*∏j∈range i.val,(2*(j:ℚ)+2)/(2*j+3)) := by
    decide +kernel
  have cut := (Rat.cast_lt (K:=ℝ)).mpr numeric
  push_cast at cut
  let F (i : Fin 7) (x : ℝ) := (c i:ℝ)*sin x^(2*i.val+1)
  have integrable (i : Fin 7) : IntervalIntegrable (F i) MeasureTheory.volume 0 π :=
    (continuous_const.mul (continuous_sin.pow _)).intervalIntegrable ..
  have expand (x : ℝ) : OddGridThirteenCertificate.poly (sin x)=∑i : Fin 7,F i x := by
    simp only [OddGridThirteenCertificate.poly,c,F,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      sum_div,div_mul_eq_mul_div]
  have row (i : Fin 7) : (∫x in (0:ℝ)..π,F i x)=(c i:ℝ)*(2*∏j∈range i.val,(2*(j:ℝ)+2)/(2*j+3)) := by
    rw [show (∫x in (0:ℝ)..π,F i x)=(c i:ℝ)*(∫x in (0:ℝ)..π,sin x^(2*i.val+1)) from intervalIntegral.integral_const_mul ..,
      integral_sin_pow_odd]
  simp_rw [expand]
  rw [lt_div_iff₀ pi_pos,intervalIntegral.integral_finset_sum (fun i _=>integrable i)]
  simp only [row]
  linarith only [cut,pi_lt_d4]

end PrimeFactors.OddGridDegreeElevenLimit
