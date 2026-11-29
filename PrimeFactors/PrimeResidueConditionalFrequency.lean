import PrimeFactors.PrimeResidueExceptionalSet

/-! # Conditional frequency at a square product class

Two distinct roots determine the numerator. The total number of pairs with
the specified product is the denominator. Both are kept in the estimate.
-/

namespace PrimeFactors.PrimeResidueConditionalFrequency

open MixedPrefixSample SumResiduePrimePairs PrimePairCollisionSpectrum PrimeResidueExceptionalSet
open private PrimeFactors.PrimeResidueExceptionalSet.sample_modulus from PrimeFactors.PrimeResidueExceptionalSet

/-- A root class of size x contributes x(x−1) ordered pairs of distinct
primes. The unit error here accounts for omitting equal primes. -/
private theorem root_mass {μ e x : ℝ} (mp : 0<μ) (ep : 0≤e) (small : e≤1/2)
    (wide : 1≤e*μ) (good : |x-μ|≤e*μ) :
    (1-3*e)*μ^2 ≤ x*(x-1) ∧ x*(x-1) ≤ (1+3*e)*μ^2 := by
  obtain ⟨lo,hi⟩ := abs_le.mp good
  have a : (1-e)*μ≤x := by linarith only [lo]
  have b : (1-2*e)*μ≤x-1 := by linarith only [lo,wide]
  have n : 0≤(1-2*e)*μ := mul_nonneg (by linarith only [small]) mp.le
  have nonneg : 0≤x := by linarith only [b,n]
  have c : x≤(1+e)*μ := by linarith only [hi]
  have lower := mul_le_mul a b n nonneg
  have upper := mul_le_mul c (le_trans (show x-1≤x by linarith) c)
    (by linarith only [b,n]) (nonneg.trans c)
  have esq := mul_nonneg (sq_nonneg e) (sq_nonneg μ)
  have er := mul_nonneg (show 0≤e*(1-e) from mul_nonneg ep (by linarith only [small])) (sq_nonneg μ)
  constructor <;> nlinarith only [lower,upper,esq,er]

/-- At a good square the population share of equal-residue pairs is
approximately 2/F. The same estimate covers small diagonal corrections in
the denominator as an explicit part of the input error. -/
theorem ratio {F μ e x y U V : ℝ}
    (fp : 0<F) (mp : 0<μ) (ep : 0≤e) (small : e≤1/2) (wide : 1≤e*μ)
    (left : |x-μ|≤e*μ) (right : |y-μ|≤e*μ)
    (numerator : U=x*(x-1)+y*(y-1))
    (denominator : |V-F*μ^2|≤e*(F*μ^2)) :
    0<V ∧ |F*U/(2*V)-1|≤8*e := by
  obtain ⟨xl,xh⟩ := root_mass mp ep small wide left
  obtain ⟨yl,yh⟩ := root_mass mp ep small wide right
  obtain ⟨dl,dh⟩ := abs_le.mp denominator
  have base : 0<F*μ^2 := by positivity
  have dlow : (1-e)*(F*μ^2)≤V := by linarith only [dl]
  have half : F*μ^2≤2*V := by
    have t := mul_le_mul_of_nonneg_right small base.le
    nlinarith only [dl,t]
  have vp : 0<V := by linarith only [base,half]
  have nl := mul_le_mul_of_nonneg_left (add_le_add xl yl) fp.le
  have nh := mul_le_mul_of_nonneg_left (add_le_add xh yh) fp.le
  rw [←numerator] at nl nh
  have paid := mul_le_mul_of_nonneg_left half ep
  refine ⟨vp,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ (by positivity : 0<2*V)).mpr
    nlinarith only [nl,dh,paid]
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ (by positivity : 0<2*V)).mpr
    nlinarith only [nh,dl,paid]

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
attribute [local irreducible] upperPrimes pairs hits samePairs productPairs

/-- For each square product residue outside the exceptional set the *actual*
conditional proportion is within a relative 2⁻¹¹⁷ of 2/φ(M). Each denominator
is the number of distinct prime pairs in this same observable class. -/
theorem observed_square (input : PrimePairTwistBound.LeeThetaInput) (r : (ZMod modulus)ˣ)
    (good : r^2∉squares sampleRoots) :
    let C := (samePairs upperPrimes (r^2)).card
    let D := (productPairs upperPrimes (r^2)).card
    0<D ∧ |(modulus.totient:ℝ)*C/(2*D)-1|≤1/(2:ℝ)^117 := by
  letI : Fact modulus.Prime := ⟨modulus_prime⟩
  let F : ℝ := modulus.totient
  let H : ℝ := upperPrimes.card
  let μ := H/F
  let e := 1/(2:ℝ)^120
  let C := (samePairs upperPrimes (r^2)).card
  let D := (productPairs upperPrimes (r^2)).card
  let n := fun t : (ZMod modulus)ˣ => classSize upperPrimes t
  obtain ⟨fp,fb,hb⟩ := PrimeFactors.PrimeResidueExceptionalSet.sample_modulus
  change 0<F at fp
  change F≤2^511 at fb
  change 5*2^1009≤H at hb
  have wide : (2:ℝ)^120 ≤ μ := by
    apply (le_div_iff₀ fp).mpr
    exact (mul_le_mul_of_nonneg_left fb (by positivity : 0≤(2:ℝ)^120)).trans
      ((by norm_num : (2:ℝ)^120*2^511≤5*2^1009).trans hb)
  have mu_pos : 0<μ := (by positivity : 0<(2:ℝ)^120).trans_le wide
  have enough : 1≤e*μ := by
    dsimp only [e]
    rw [one_div_mul_eq_div]
    exact (one_le_div (by positivity)).mpr wide
  obtain ⟨left,right⟩ := good_roots r good
  change |(n r:ℝ)-μ| ≤ μ/2^120 at left
  change |(n (-r):ℝ)-μ| ≤ μ/2^120 at right
  have mu_error : e*μ=μ/2^120 := by dsimp only [e]; ring
  have num' := sample_numerator r
  change 2*(C:ℝ)=(n r:ℝ)*(n r-1)+(n (-r):ℝ)*(n (-r)-1) at num'
  have den := sample_denominator input (r^2)
  have mean : H^2/F = F*μ^2 := by dsimp only [μ]; field_simp; ring
  change 2^471*|2*(D:ℝ)-H^2/F|<H^2/F at den
  rw [mean] at den
  have den' : |2*(D:ℝ)-F*μ^2| ≤ e*(F*μ^2) := by
    have paid := mul_le_mul_of_nonneg_right
      (by norm_num : (2:ℝ)^120≤2^471) (abs_nonneg (2*(D:ℝ)-F*μ^2))
    rw [show e*(F*μ^2) = (F*μ^2)/2^120 by dsimp only [e]; ring]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [paid,den])
  have result := ratio fp mu_pos (by dsimp only [e]; positivity)
    (by norm_num [e]) enough (mu_error ▸ left) (mu_error ▸ right) num' den'
  change 0<D ∧ |F*(C:ℝ)/(2*D)-1|≤1/(2:ℝ)^117
  have dpos : 0<(D:ℝ) := by linarith only [result.1]
  refine ⟨by exact_mod_cast dpos,?_⟩
  have eq : F*(2*(C:ℝ))/(2*(2*(D:ℝ)))=F*C/(2*D) := by ring
  have error := result.2
  rwa [eq,show 8*e=1/(2:ℝ)^117 by norm_num [e]] at error

end PrimeFactors.PrimeResidueConditionalFrequency
