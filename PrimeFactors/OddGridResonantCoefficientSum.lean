import PrimeFactors.OddGridRankOneSpectrum

/-! # Exact surviving Fourier coefficients for a product of any number of waves -/
namespace PrimeFactors.OddGridResonantCoefficientSum

open Finset OddGridRankOneSpectrum OddGridPolynomialCertificate OddPrefixSineWave
open scoped Classical

noncomputable def resonances {p k : ℕ} (a : Fin k→ZMod p) : Finset (Fin k→Mode) :=
  univ.filter fun f=>∑ i,(index (f i):ZMod p)*a i=0

private theorem product_character {p : ℕ} [NeZero p] {ι : Type*} (s : Finset ι) (x : ι→ZMod p) :
    (∏ i∈s,ZMod.stdAddChar (x i))=ZMod.stdAddChar (∑ i∈s,x i) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | insert j s h ih=>rw [prod_insert h,sum_insert h,ih,AddChar.map_add_eq_mul]

/-- Divide by p and by the known constant on the left to obtain the
normalized polynomial correlation. Exact before any rank assumption. -/
theorem exact_sum {p k : ℕ} [NeZero p] (a : Fin k→ZMod p) :
    (2*Complex.I*scale)^k*(∑ t : ZMod p, ∏ i,(poly (sine (t*a i)):ℂ))=
      (p:ℂ)*((∑ f∈resonances a,∏ i,signed (f i):ℤ):ℂ) := by
  let W (f : Fin k→Mode) : ℂ:=∏ i,(signed (f i):ℂ)
  let mode (f : Fin k→Mode) : ZMod p:=∑ i,(index (f i):ZMod p)*a i
  have point (t : ZMod p) : (2*Complex.I*scale)^k*(∏ i,(poly (sine (t*a i)):ℂ))=
      ∑ f : Fin k→Mode,W f*ZMod.stdAddChar (t*mode f) := by
    have e : (2*Complex.I*scale)^k=∏ _i : Fin k,(2*Complex.I*scale):=by simp
    rw [e,←prod_mul_distrib]
    simp_rw [fourier]
    rw [Fintype.prod_sum]
    apply sum_congr rfl; intro f _
    rw [prod_mul_distrib,product_character]
    apply congrArg ((W f)*·)
    congr 1; dsimp [mode]; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring
  rw [mul_sum]; simp only [point]
  rw [sum_comm]
  simp only [← mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p),ZMod.card]
  simp only [resonances,←sum_ite,Int.cast_sum,Int.cast_prod,Int.cast_ite,Int.cast_zero,mul_sum]
  rw [sum_filter]
  apply sum_congr rfl; intro f _
  by_cases z : mode f=0
  · change W f * ((if mode f=0 then p else 0 : ℕ):ℂ)=if mode f=0 then _ else 0
    simp [z,W,mul_comm]
  · change W f * ((if mode f=0 then p else 0 : ℕ):ℂ)=if mode f=0 then _ else 0
    simp [z]

/-- The measured degree-25 four-wave product is controlled by the
absolute sum of the resonant coefficient numerators over the known scale. -/
theorem four_bound {p : ℕ} [NeZero p] (a : Fin 4→ZMod p) :
    16*(scale:ℝ)^4*|∑ t : ZMod p, ∏ i,poly (sine (t*a i))| ≤
      (p:ℝ)*(∑ f∈resonances a,∏ i,amplitude (f i).2:ℕ) := by
  have eq:=exact_sum a
  have cn : (2*Complex.I*scale)^4=16*(scale:ℂ)^4 := by
    rw [mul_pow,mul_pow,show Complex.I^4=1 by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num]
    ring
  rw [cn] at eq
  have re : 16*(scale:ℝ)^4*(∑t : ZMod p,∏ i,poly (sine (t*a i)))=
      (p:ℝ)*((∑ f∈resonances a,∏ i,signed (f i):ℤ):ℝ) := by exact_mod_cast eq
  have bound : |∑ f∈resonances a,∏ i,signed (f i)|≤(∑ f∈resonances a,∏ i,amplitude (f i).2:ℕ) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_of_eq
    simp only [Finset.abs_prod,Nat.cast_sum,Nat.cast_prod,←Int.natCast_natAbs,signed_abs]
  have estimate:=mul_le_mul_of_nonneg_left (show |((∑ f∈resonances a,∏ i,signed (f i):ℤ):ℝ)|≤
      ((∑ f∈resonances a,∏ i,amplitude (f i).2:ℕ):ℝ) by exact_mod_cast bound) (show (0:ℝ)≤p by positivity)
  have are:=congrArg abs re
  rw [abs_mul,abs_of_nonneg (show 0≤16*(scale:ℝ)^4 by positivity),abs_mul,
    abs_of_nonneg (show (0:ℝ)≤p by positivity)] at are
  exact are.le.trans estimate

end PrimeFactors.OddGridResonantCoefficientSum
