import PrimeFactors.UniformLucasLocalExact
import PrimeFactors.UniformLucasNormPopulation
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Average probability that either prime divides the ordinary Lucas term,
with a possibly product-dependent unit trace and one uniformly drawn unit norm.
The harmonic factor comes from the first moment of the gcd of two signed
prime neighbors. -/
namespace PrimeFactors.UniformLucasLocalPopulation

open Finset MixedPrefixSample UniformLucasNormCount UniformLucasLocalCount
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private packed packed_inj packed_bounds half_bound from PrimeFactors.UniformLucasNormPopulation
open private lane lane_mem lane_card from PrimeFactors.CommonPredecessorTail

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible primes

/-- On any subset of the positive box, grouping the gcd by its exact
value gives a harmonic bound. Coordinates are stored offset by one to
reuse the signed-neighbor embedding. -/
theorem first_mass (U : ℕ) (S : Finset (ℕ×ℕ))
    (bounds : ∀z∈S, 1<z.1 ∧ z.1-1≤U ∧ 1<z.2 ∧ z.2-1≤U) :
    (∑ z∈S, (((z.1-1).gcd (z.2-1):ℕ):ℚ))≤(U:ℚ)^2*harmonic U := by
  let f (z : ℕ×ℕ) := (z.1-1).gcd (z.2-1)
  have into (z : ℕ×ℕ) (hz : z∈S) : f z∈Icc 1 U := by
    obtain ⟨a,b,c,h⟩:=bounds z hz
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega),(Nat.gcd_le_left _ (by omega)).trans b⟩
  have cap (d : ℕ) (hd : d∈Icc 1 U) :
      ∑ z∈S.filter (fun z=>f z=d), (f z:ℚ)≤(U:ℚ)^2*(d:ℚ)⁻¹ := by
    let L:=lane Nat.succ U d
    have sub : S.filter (fun z=>f z=d) ⊆ L×ˢL := by
      intro z hz
      obtain ⟨hm,he⟩:=mem_filter.mp hz
      obtain ⟨a,b,c,h⟩:=bounds z hm
      have dp:=(mem_Icc.mp hd).1
      dsimp only [L]
      rw [←he] at dp ⊢
      exact mem_product.mpr ⟨by
        simpa only [show (z.1-1).succ=z.1 by omega] using
          lane_mem Nat.succ (by omega : 0<z.1-1) b dp (Nat.gcd_dvd_left ..),by
        simpa only [show (z.2-1).succ=z.2 by omega] using
          lane_mem Nat.succ (by omega : 0<z.2-1) h dp (Nat.gcd_dvd_right ..)⟩
    have size:=card_le_card sub
    rw [card_product,←sq] at size
    have hi : ((S.filter (fun z=>f z=d)).card:ℚ)≤((U/d:ℕ):ℚ)^2 := by
      exact_mod_cast size.trans (Nat.pow_le_pow_left (lane_card ..) 2)
    have pos : (0:ℚ)<d := by exact_mod_cast (mem_Icc.mp hd).1
    calc
      _ = ∑ _z∈S.filter (fun z=>f z=d), (d:ℚ) :=
        sum_congr rfl fun _ hz=>by rw [(mem_filter.mp hz).2]
      _ = ((S.filter (fun z=>f z=d)).card:ℚ)*d := by simp
      _ ≤ ((U:ℚ)/d)^2*d := by
        apply mul_le_mul_of_nonneg_right _ pos.le
        exact hi.trans (pow_le_pow_left₀ (by positivity) Nat.cast_div_le _)
      _ = _ := by field_simp; ring
  calc
    _ = ∑ d∈Icc 1 U, ∑ z∈S.filter (fun z=>f z=d),(f z:ℚ) :=
      (sum_fiberwise_of_maps_to into (fun z=>(f z:ℚ))).symm
    _ ≤ ∑ d∈Icc 1 U,(U:ℚ)^2*(d:ℚ)⁻¹ := sum_le_sum cap
    _ = _ := by rw [←mul_sum,harmonic_eq_sum_Icc]

private theorem first_image {S : Finset (ℕ×ℕ)} {U : ℕ} (f : ℕ×ℕ→ℕ×ℕ)
    (inj : Set.InjOn f (↑S)) (bounds : ∀z∈S, 1<(f z).1 ∧ (f z).1-1≤U ∧ 1<(f z).2 ∧ (f z).2-1≤U) :
    (∑ z∈S, ((((f z).1-1).gcd ((f z).2-1):ℕ):ℚ))≤(U:ℚ)^2*harmonic U := by
  have h:=first_mass U (S.image f) (by
    rintro _ hz
    obtain ⟨z,hm,rfl⟩:=mem_image.mp hz
    exact bounds z hm)
  rwa [sum_image inj] at h

private theorem half_linear (s : Bool×Bool) (z : ℕ×ℕ) (hz : z∈eligible) :
    (((common z.1 z.2 s-1)/2:ℕ):ℚ)≤((((packed s z).1-1).gcd ((packed s z).2-1):ℕ):ℚ) :=
  Nat.cast_le.mpr ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (half_bound s z hz))

/-- Every sign choice gives an injective embedding of the halved signed
neighbors. This estimate sums over actual eligible prime pairs. -/
theorem sign_mass (s : Bool×Bool) :
    (∑ z∈eligible, (((common z.1 z.2 s-1)/2:ℕ):ℚ))≤(X:ℚ)^2*harmonic X :=
  (sum_le_sum (half_linear s)).trans (first_image (packed s)
    (packed_inj s (fun z hz=>⟨(eligible_props (z:=z) hz).1,(eligible_props (z:=z) hz).2.1⟩)) (packed_bounds s))

/-- Fractions are normalized by all unit norms, including draws on which
the discriminant is singular. Such draws do not satisfy the event. -/
noncomputable def rate (P : ℤ) (p q : ℕ) : ℚ := ((hits P p q).card:ℚ)/(p*q).totient

noncomputable def mean (trace : ℕ→ℤ) : ℚ :=
  (∑ z∈eligible, rate (trace (z.1*z.2)) z.1 z.2)/eligible.card

private theorem scale {z : ℕ×ℕ} (hz : z∈eligible) (P : ℤ) (unit : P.natAbs.Coprime (z.1*z.2)) :
    (X:ℚ)*rate P z.1 z.2≤(∑ s : Bool×Bool, (((common z.1 z.2 s-1)/2:ℕ):ℚ)) := by
  obtain ⟨p,q,lt⟩:=eligible_props hz
  obtain ⟨pl,_,pp⟩:=prime_props p
  obtain ⟨ql,_,qp⟩:=prime_props q
  have big : 2<X := by decide +kernel
  have xq : 0<(X:ℚ) := by exact_mod_cast (by omega : 0<X)
  let a:=z.1-1
  let b:=z.2-1
  let m:=∑ s : Bool×Bool,(common z.1 z.2 s-1)/2
  have count : 2*((hits P z.1 z.2).card:ℚ)≤(m:ℚ)*(b+a:ℕ) := by
    exact_mod_cast UniformLucasLocalExact.twice_bound P pp qp lt.ne (by omega) (by omega) unit
  have ab : 0<(a:ℚ)*(b:ℚ) := by exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt pp.one_lt) (Nat.sub_pos_of_lt qp.one_lt)
  have al : (X:ℚ)≤a := by exact_mod_cast pl
  have bl : (X:ℚ)≤b := by exact_mod_cast ql
  have ar : (X:ℚ)*b ≤ (a:ℚ)*b := mul_le_mul_of_nonneg_right al (by positivity)
  have br : (X:ℚ)*a ≤ (b:ℚ)*a := mul_le_mul_of_nonneg_right bl (by positivity)
  have scaled := mul_le_mul_of_nonneg_left count xq.le
  push_cast at scaled
  have coeff : (X:ℚ)*((b:ℚ)+a)≤2*((a:ℚ)*b) := by linarith only [ar,br]
  have rhs : (∑ s : Bool×Bool, (((common z.1 z.2 s-1)/2:ℕ):ℚ))=(m:ℚ) := by simp [m]
  rw [rhs,rate,Nat.totient_mul ((Nat.coprime_primes pp qp).mpr lt.ne),Nat.totient_prime pp,
    Nat.totient_prime qp,Nat.cast_mul,←mul_div_assoc,div_le_iff₀ ab]
  change _ ≤ (m:ℚ)*((a:ℚ)*b)
  nlinarith only [scaled,mul_le_mul_of_nonneg_left coeff (by positivity : 0≤(m:ℚ))]

private theorem mean_budget (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    (X:ℚ)*mean trace<2880*21000000 := by
  have logbound:=harmonic_le_one_add_log X
  rw [X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at logbound
  have realcap : (harmonic X:ℝ)≤720 := by
    change (harmonic (2^1023):ℝ)≤720
    apply logbound.trans
    norm_num1
    linarith only [Real.log_two_lt_d9]
  have cap : harmonic X≤720 := by exact_mod_cast realcap
  have total:=sum_le_sum (s:=eligible) fun z hz=>scale hz (trace (z.1*z.2)) (unit z hz)
  rw [←mul_sum,sum_comm] at total
  have mass:=sum_le_sum (s:=(univ : Finset (Bool×Bool))) fun s _=>sign_mass s
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_ofNat] at mass
  have den : (X:ℚ)^2<21000000*(eligible.card:ℚ) := by exact_mod_cast ChebyshevPrimeSample.eligible_count
  have ep : 0<(eligible.card:ℚ) := by nlinarith only [den,sq_nonneg (X:ℚ)]
  have xp : 0<(X:ℚ) := by exact_mod_cast (by decide +kernel : 0<X)
  have sx : (∑ z∈eligible, rate (trace (z.1*z.2)) z.1 z.2)≤2880*(X:ℚ) := by
    apply le_of_mul_le_mul_left (a:=(X:ℚ)) _ xp
    nlinarith only [total,mass,mul_le_mul_of_nonneg_left cap (sq_nonneg (X:ℚ))]
  rw [mean,←mul_div_assoc,div_lt_iff₀ ep]
  nlinarith only [den,mul_le_mul_of_nonneg_left sx xp.le]

theorem mean_lt (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    mean trace<1/(2:ℚ)^987 := by
  have num : (2:ℚ)^987*(2880*21000000)≤X := by exact_mod_cast (by decide +kernel :
    2^987*(2880*21000000)≤X)
  have h:=mean_budget trace unit
  have xp : (0:ℚ)<X := by exact_mod_cast (by decide +kernel : 0<X)
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left (a:=(X:ℚ)) _ (by positivity)
  nlinarith only [mul_lt_mul_of_pos_left h (by positivity : 0<(2:ℚ)^987),num]

/-- Every singular discriminant draw may also be counted as a success.
For each product at most (p−1)+(q−1) unit draws are singular. -/
noncomputable def singularRate (P : ℤ) (p q : ℕ) : ℚ :=
  (((p*q).totient-(UniformLucasNormExact.valid P (p*q)).card:ℕ):ℚ)/(p*q).totient

private theorem singular_scale {z : ℕ×ℕ} (hz : z∈eligible) (P : ℤ) (unit : P.natAbs.Coprime (z.1*z.2)) :
    (X:ℚ)*singularRate P z.1 z.2≤2 := by
  obtain ⟨p,q,lt⟩:=eligible_props hz
  obtain ⟨pl,_,pp⟩:=prime_props p
  obtain ⟨ql,_,qp⟩:=prime_props q
  have big : 2<X := by decide +kernel
  let a:=z.1-1
  let b:=z.2-1
  have phi : (z.1*z.2).totient=a*b := by rw [Nat.totient_mul ((Nat.coprime_primes pp qp).mpr lt.ne),
    Nat.totient_prime pp,Nat.totient_prime qp]
  have span : a*b-(z.1-2)*(z.2-2)≤b+a := by
    have ap : z.1-2+1=a := by dsimp [a];omega
    have bp : z.2-2+1=b := by dsimp [b];omega
    have eq:=(congrArg₂ Nat.mul ap bp)
    change (z.1-2+1)*(z.2-2+1)=a*b at eq
    rw [add_mul,mul_add,one_mul,mul_one] at eq
    omega
  have xq : 0<(X:ℚ) := by exact_mod_cast (by omega : 0<X)
  have ab : 0<(a:ℚ)*(b:ℚ) := by exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt pp.one_lt) (Nat.sub_pos_of_lt qp.one_lt)
  have al : (X:ℚ)≤a := by exact_mod_cast pl
  have bl : (X:ℚ)≤b := by exact_mod_cast ql
  have count : ((a*b-(z.1-2)*(z.2-2):ℕ):ℚ)≤(b:ℚ)+a := by exact_mod_cast span
  have ar : (X:ℚ)*b ≤ (a:ℚ)*b := mul_le_mul_of_nonneg_right al (by positivity)
  have br : (X:ℚ)*a ≤ (b:ℚ)*a := mul_le_mul_of_nonneg_right bl (by positivity)
  rw [singularRate,UniformLucasNormExact.valid_count P pp qp lt.ne (by omega) (by omega) unit,phi,
    Nat.cast_mul,←mul_div_assoc,div_le_iff₀ ab]
  nlinarith only [mul_le_mul_of_nonneg_left count xq.le,ar,br]

theorem including_singular_lt (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    mean trace+(∑ z∈eligible,singularRate (trace (z.1*z.2)) z.1 z.2)/eligible.card<1/(2:ℚ)^987 := by
  have h:=sum_le_sum (s:=eligible) fun z hz=>singular_scale hz (trace (z.1*z.2)) (unit z hz)
  rw [←mul_sum] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have den:=ChebyshevPrimeSample.eligible_count
  have ep : (0:ℚ)<eligible.card := by exact_mod_cast (show 0<eligible.card by omega)
  have av:=div_le_div_of_nonneg_right h ep.le
  rw [mul_div_assoc,mul_div_cancel_left₀ (2:ℚ) ep.ne'] at av
  have num : (2:ℚ)^987*(2880*21000000+2)≤X := by exact_mod_cast (by decide +kernel :
    2^987*(2880*21000000+2)≤X)
  have all:=add_lt_add_of_lt_of_le (mean_budget trace unit) av
  rw [←mul_add] at all
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left (a:=(X:ℚ)) _ (by positivity)
  nlinarith only [mul_lt_mul_of_pos_left all (by positivity : 0<(2:ℚ)^987),num]

/-- The same probability ceiling holds when sampling uniformly only
after both the norm and discriminant have passed their unit conditions. -/
theorem valid_mean_lt (trace : ℕ→ℤ) (unit : ∀z∈eligible,(trace (z.1*z.2)).natAbs.Coprime (z.1*z.2)) :
    (∑ z∈eligible,((hits (trace (z.1*z.2)) z.1 z.2).card:ℚ)/
      (UniformLucasNormExact.valid (trace (z.1*z.2)) (z.1*z.2)).card)/eligible.card<1/(2:ℚ)^987 := by
  have one (z : ℕ×ℕ) (hz : z∈eligible) (P : ℤ) (un : P.natAbs.Coprime (z.1*z.2)) :
      ((hits P z.1 z.2).card:ℚ)/(UniformLucasNormExact.valid P (z.1*z.2)).card≤
        rate P z.1 z.2+singularRate P z.1 z.2 := by
    obtain ⟨p,q,lt⟩:=eligible_props hz
    obtain ⟨pl,_,pp⟩:=prime_props p
    obtain ⟨ql,_,qp⟩:=prime_props q
    have big : 2<X := by decide +kernel
    let h:=(hits P z.1 z.2).card
    let v:=(UniformLucasNormExact.valid P (z.1*z.2)).card
    let u:=(z.1*z.2).totient
    have hv : h≤v := by
      apply card_le_card
      intro Q hQ
      obtain ⟨small,qn,dn,_⟩:=mem_hits.mp hQ
      exact mem_filter.mpr ⟨mem_range.mpr small,qn,dn⟩
    have vc : v=(z.1-2)*(z.2-2):=UniformLucasNormExact.valid_count P pp qp lt.ne (by omega) (by omega) un
    have uc : u=(z.1-1)*(z.2-1):=by simp [u,Nat.totient_mul ((Nat.coprime_primes pp qp).mpr lt.ne),
      Nat.totient_prime pp,Nat.totient_prime qp]
    have vu : v≤u:=by rw [vc,uc];exact Nat.mul_le_mul (by omega) (by omega)
    have vp : 0<v:=by rw [vc];exact Nat.mul_pos (by omega) (by omega)
    have scale:=mul_nonneg (sub_nonneg.mpr (show (h:ℚ)≤v by exact_mod_cast hv))
      (sub_nonneg.mpr (show (v:ℚ)≤u by exact_mod_cast vu))
    change (h:ℚ)/v≤(h:ℚ)/u+((u-v:ℕ):ℚ)/u
    rw [←add_div,Nat.cast_sub vu,div_le_div_iff₀ (by exact_mod_cast vp) (by exact_mod_cast vp.trans_le vu)]
    linarith only [scale]
  apply lt_of_le_of_lt _ (including_singular_lt trace unit)
  rw [mean,←add_div,←sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum fun z hz=>one z hz _ (unit z hz)) (by positivity)

/-- For any finite joint experiment with these product-conditional marginal
fractions, the chance of any hit is at most the sum of the mean rates.
No independence between the individual observations is needed. -/
theorem joint_union {ι Ω : Type*} [DecidableEq Ω] (I : Finset ι) (trace : ι→ℕ→ℤ)
    (event : (ℕ×ℕ)→ι→Finset Ω) (outcomes : (ℕ×ℕ)→ℕ)
    (marginal : ∀z∈eligible,∀i∈I,((event z i).card:ℚ)/outcomes z=rate (trace i (z.1*z.2)) z.1 z.2) :
    (∑ z∈eligible,((I.biUnion (event z)).card:ℚ)/outcomes z)/eligible.card≤∑ i∈I,mean (trace i) := by
  have one (z : ℕ×ℕ) (hz : z∈eligible) :
      ((I.biUnion (event z)).card:ℚ)/outcomes z≤∑ i∈I,rate (trace i (z.1*z.2)) z.1 z.2 := by
    rw [←sum_congr rfl (marginal z hz),←sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (by positivity)
  have total:=sum_le_sum one
  rw [sum_comm] at total
  simpa only [mean,sum_div] using div_le_div_of_nonneg_right total (show 0≤(eligible.card:ℚ) by positivity)

/-- Even 2^480 observations with the stated conditional marginals have
an average probability below 2^(-507) of producing at least one regular hit. -/
theorem many_lt {ι Ω : Type*} [DecidableEq Ω] (I : Finset ι) (draws : I.card=2^480)
    (trace : ι→ℕ→ℤ) (event : (ℕ×ℕ)→ι→Finset Ω) (outcomes : (ℕ×ℕ)→ℕ)
    (units : ∀i∈I,∀z∈eligible,(trace i (z.1*z.2)).natAbs.Coprime (z.1*z.2))
    (marginal : ∀z∈eligible,∀i∈I,((event z i).card:ℚ)/outcomes z=rate (trace i (z.1*z.2)) z.1 z.2) :
    (∑ z∈eligible,((I.biUnion (event z)).card:ℚ)/outcomes z)/eligible.card<1/(2:ℚ)^507 := by
  apply (joint_union I trace event outcomes marginal).trans_lt
  have pos : I.Nonempty:=card_pos.mp (by rw [draws];positivity)
  have cap:=sum_lt_sum_of_nonempty pos (fun i hi=>mean_lt (trace i) (units i hi))
  simp only [sum_const,nsmul_eq_mul,draws,Nat.cast_pow,Nat.cast_ofNat] at cap
  exact cap.trans_eq (by norm_num)

end PrimeFactors.UniformLucasLocalPopulation
