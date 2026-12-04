import PrimeFactors.AffineCubicRootNorms
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! # The coefficient size of polynomial probes at a supplied cubic root

At a root of X²+X+1, the three residue classes of exponents give a linear
representative. The estimates concern the integers in that representative
and the sum of absolute coefficients of the original polynomial. -/
namespace PrimeFactors.CubicRootPolynomialHeight

open Polynomial Finset CubicBaseAgreement
open scoped Classical
open AffineCubicRootNorms (directNorm)
open private PrimeFactors.CubicBaseAgreement.agrees_mod from PrimeFactors.CubicBaseAgreement

/-- Signed coefficient sum of exponents in one residue class modulo three. -/
noncomputable def groupSum (P : ℤ[X]) (j : ℕ) : ℤ :=
  ∑ i ∈ P.support, if i%3=j then P.coeff i else 0

noncomputable def constant (P : ℤ[X]) := groupSum P 0-groupSum P 2
noncomputable def linear (P : ℤ[X]) := groupSum P 1-groupSum P 2
noncomputable def height (P : ℤ[X]) := max |constant P| |linear P|
noncomputable def mass (P : ℤ[X]) : ℤ := ∑ i∈P.support, |P.coeff i|

/-- Reduction in every characteristic, with no bound on the degree. -/
theorem reduce {R : Type*} [CommRing R] (P : ℤ[X]) (r : R) (root : r^2+r+1=0) :
    P.eval₂ (Int.castRingHom R) r = (constant P : R)+(linear P : R)*r := by
  have cube : r^3=1 := by linear_combination (r-1)*root
  have period (i : ℕ) : r^i=r^(i%3) := by
    conv_lhs => rw [←Nat.mod_add_div i 3,pow_add,pow_mul,cube,one_pow,mul_one]
  rw [eval₂_eq_sum,Polynomial.sum_def]
  unfold constant linear groupSum
  simp only [Int.cast_sub,Int.cast_sum,apply_ite Int.cast,Int.cast_zero,sub_mul,sum_mul,
    ←sum_sub_distrib,←sum_add_distrib,Int.coe_castRingHom]
  apply sum_congr rfl
  intro i _
  have cap := Nat.mod_lt i (by decide : 0<3)
  rw [period]
  interval_cases h : i%3 <;> simp [h]
  linear_combination (P.coeff i : R)*root

private theorem root_mod {N : ℕ} {r : ℤ} (h : RootAt N r) : (r:ZMod N)^2+r+1=0 := by
  apply (show ((r^2+r+1:ℤ):ZMod N)=(r:ZMod N)^2+r+1 by push_cast; rfl) ▸
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h)

theorem reduce_mod {N : ℕ} {r : ℤ} (root : RootAt N r) (P : ℤ[X]) :
    ((P.eval r : ℤ):ZMod N) = ((constant P + linear P * r : ℤ):ZMod N) := by
  have e := reduce P (r:ZMod N) (root_mod root)
  rw [Int.cast_add,Int.cast_mul]
  rw [←e]
  exact Polynomial.hom_eval₂ P (RingHom.id ℤ) (Int.castRingHom (ZMod N)) r

private theorem grouped_mass (P : ℤ[X]) :
    |groupSum P 0|+|groupSum P 1|+|groupSum P 2|≤mass P := by
  let piece (j i : ℕ) := if i%3=j then P.coeff i else 0
  have each (j : ℕ) : |groupSum P j| ≤ ∑ i∈P.support, |piece j i| := abs_sum_le_sum_abs ..
  refine (add_le_add (add_le_add (each 0) (each 1)) (each 2)).trans ?_
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have cap := Nat.mod_lt i (by decide : 0<3)
  interval_cases h : i%3 <;> simp [piece,h]

private theorem three_norm (u v w : ℤ) :
    (u-w)^2-(u-w)*(v-w)+(v-w)^2 ≤ (|u|+|v|+|w|)^2 := by
  have cross (a b : ℤ) : -(a*b)≤ |a| * |b| := by rw [←abs_mul]; exact neg_le_abs _
  nlinarith only [cross u v,cross u w,cross v w,sq_abs u,sq_abs v,sq_abs w,
    mul_nonneg (abs_nonneg u) (abs_nonneg v),mul_nonneg (abs_nonneg u) (abs_nonneg w),
    mul_nonneg (abs_nonneg v) (abs_nonneg w)]

/-- The direct coefficient norm cannot exceed either height estimate. -/
theorem norm_bounds (P : ℤ[X]) :
    directNorm (constant P) (linear P) ≤ 3*(height P)^2+3*height P+1 ∧
    directNorm (constant P) (linear P) ≤ (mass P+1)^2 := by
  let a := constant P
  let b := linear P
  let H := height P
  have ah : |a|≤H := le_max_left ..
  have bh : |b|≤H := le_max_right ..
  have shift (x : ℤ) : |x-1| ≤ |x|+1 := by simpa using abs_sub x 1
  have nonneg : 0≤H := (abs_nonneg a).trans ah
  have sh : |b-1| ≤ H+1 := (shift b).trans (by omega)
  constructor
  · have coarse : directNorm a b ≤ |a|^2+|a| * |b-1|+|b-1|^2 := by
      have cross := neg_le_abs (a*(b-1))
      rw [abs_mul] at cross
      unfold directNorm
      nlinarith only [cross,sq_abs a,sq_abs (b-1)]
    calc directNorm a b ≤ _ := coarse
         _ ≤ H^2+H*(H+1)+(H+1)^2 := by gcongr
         _ = _ := by ring
  · let U := groupSum P 0
    let V := groupSum P 1
    let W := groupSum P 2
    have bound := three_norm U (V-1) W
    have normEq : directNorm a b=(U-W)^2-(U-W)*((V-1)-W)+((V-1)-W)^2 := by
      dsimp only [directNorm,a,b,constant,linear,U,V,W]
      ring
    have total : |U|+|V|+|W|≤mass P := grouped_mass P
    have shV := shift V
    rw [show constant P=a from rfl,show linear P=b from rfl,normEq]
    exact bound.trans ((sq_le_sq₀ (by positivity) (by linarith [abs_nonneg U,abs_nonneg V,abs_nonneg W])).mpr
      (by linarith))

/-- The public gcd actually obtained from the polynomial evaluation. -/
noncomputable def reading (N : ℕ) (r : ℤ) (P : ℤ[X]) := N.gcd (P.eval r-r).natAbs

private theorem agrees_gcd {N : ℕ} {r : ℤ} {P : ℤ[X]} : Agrees (reading N r P) r (P.eval r) := by
  apply Int.natAbs_dvd_natAbs.mp
  simpa only [Int.natAbs_natCast] using Nat.gcd_dvd_right N (P.eval r-r).natAbs

/-- Any proper gcd divides a strictly positive coefficient norm. Only the
supplied reference has to be a cubic root for this obstruction. -/
theorem reading_norm {N : ℕ} {r : ℤ} (root : RootAt N r) (P : ℤ[X])
    (proper : reading N r P<N) :
    0<directNorm (constant P) (linear P) ∧
    (reading N r P : ℤ) ∣ directNorm (constant P) (linear P) := by
  let G := reading N r P
  have dN : G ∣ N := Nat.gcd_dvd_left ..
  have atG : RootAt G r := (show (G:ℤ) ∣ (N:ℤ) by exact_mod_cast dN).trans root
  have agree : Agrees G r (constant P+linear P*r) := by
    rw [PrimeFactors.CubicBaseAgreement.agrees_mod,←reduce_mod atG P]
    exact (PrimeFactors.CubicBaseAgreement.agrees_mod ..).mp agrees_gcd
  refine ⟨?_,AffineCubicRootNorms.direct_divides atG agree⟩
  by_contra! small
  let a := constant P
  let b := linear P
  change a^2-a*(b-1)+(b-1)^2≤0 at small
  have beq : b=1 := by
    by_contra ne
    nlinarith only [small,sq_pos_of_ne_zero (sub_ne_zero.mpr ne),sq_nonneg (2*a-(b-1))]
  have aeq : a=0 := by
    by_contra ne
    rw [beq] at small
    nlinarith only [small,sq_pos_of_ne_zero ne]
  have cast : ((P.eval r:ℤ):ZMod N)=(r:ZMod N) := by
    simpa only [show constant P=0 from aeq,show linear P=1 from beq,one_mul,zero_add] using reduce_mod root P
  have dvd := (PrimeFactors.CubicBaseAgreement.agrees_mod N r (P.eval r)).mpr cast
  have absD : N ∣ (P.eval r-r).natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd
  simp only [reading,Nat.gcd_eq_left absD,lt_self_iff_false] at proper

/-- For a semiprime, the smaller factor is a lower bound for the norm
whenever the public evaluation returns any proper factor. -/
theorem factor_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {r : ℤ} (root : RootAt (p*q) r)
    (P : ℤ[X]) (hit : 1<reading (p*q) r P) (proper : reading (p*q) r P<p*q) :
    ((min p q : ℕ):ℤ) ≤ directNorm (constant P) (linear P) := by
  let G := reading (p*q) r P
  obtain ⟨pos,dv⟩ := reading_norm root P proper
  have least := Nat.minFac_prime (by omega : G≠1)
  have into : G.minFac ∣ p*q := (Nat.minFac_dvd G).trans (Nat.gcd_dvd_left ..)
  have lower : min p q ≤ G := by
    rcases least.dvd_mul.mp into with left|right
    · have eq := (Nat.prime_dvd_prime_iff_eq least hp).mp left
      exact (min_le_left p q).trans (eq ▸ Nat.le_of_dvd (by omega) (Nat.minFac_dvd G))
    · have eq := (Nat.prime_dvd_prime_iff_eq least hq).mp right
      exact (min_le_right p q).trans (eq ▸ Nat.le_of_dvd (by omega) (Nat.minFac_dvd G))
  exact (show (min p q:ℕ) ≤ (G:ℤ) by exact_mod_cast lower).trans (Int.le_of_dvd pos dv)

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
/-- A proper gcd at 1024-bit prime width forces both a large reduced
coefficient and a large original coefficient mass, regardless of degree. -/
theorem full_width {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : 2^1023≤p) (ql : 2^1023≤q)
    {r : ℤ} (root : RootAt (p*q) r) (P : ℤ[X])
    (hit : 1<reading (p*q) r P) (proper : reading (p*q) r P<p*q) :
    2^510 < height P ∧ 2^511 < mass P := by
  have lower := (show (2:ℤ)^1023 ≤ (min p q:ℕ) by exact_mod_cast le_min pl ql).trans
    (factor_bound hp hq root P hit proper)
  obtain ⟨coef,massBound⟩ := norm_bounds P
  constructor
  · apply lt_of_not_ge
    intro small
    have hpos : 0≤height P := (abs_nonneg (constant P)).trans (le_max_left ..)
    have bound : 3*(height P)^2+3*height P+1 ≤ 3*((2:ℤ)^510)^2+3*2^510+1 := by gcongr
    exact (by decide +kernel : ¬(2:ℤ)^1023≤3*(2^510)^2+3*2^510+1) (lower.trans (coef.trans bound))
  · apply lt_of_not_ge
    intro small
    have pos : 0≤mass P := sum_nonneg fun _ _ => abs_nonneg _
    have bound : (mass P+1)^2 ≤ ((2:ℤ)^511+1)^2 := by gcongr
    exact (by decide +kernel : ¬(2:ℤ)^1023≤(2^511+1)^2) (lower.trans (massBound.trans bound))

end PrimeFactors.CubicRootPolynomialHeight
