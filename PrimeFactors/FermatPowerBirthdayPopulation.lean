import PrimeFactors.FermatPowerBirthday
import PrimeFactors.CommonPredecessorTail
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! # Population limits for independent Fermat-power collisions

The finite sample is uniform on eligible sorted pairs of 1024-bit primes.
Within each product, the seeds are independent uniform units. Saturating the
conditional probabilities at one avoids paying more than once for rare large gcds. -/
namespace PrimeFactors.FermatPowerBirthdayPopulation

open Finset MixedPrefixSample FermatPowerBirthday
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Average conditional rate for the existing finite eligible sample. -/
noncomputable def mean (f : ℕ→ℕ→ℕ→ℝ) (m : ℕ) :=
  (∑ z∈eligible, f z.1 z.2 m)/(eligible.card:ℝ)

private def halfGcd (z : ℕ×ℕ) := (common z.1 z.2+1)/2

private theorem floor_tail (t : ℕ) (pos : 0<t) :
    2*t*(eligible.filter fun z=>t<halfGcd z).card≤X^2 := by
  have eq : (eligible.filter fun z=>t<halfGcd z)=CommonPredecessorTail.exceptional (2*t) := by
    ext z; simp only [CommonPredecessorTail.exceptional,mem_filter,halfGcd,common]
    apply and_congr_right; intro _
    omega
  rw [eq]; exact CommonPredecessorTail.tail t pos

private noncomputable def mass (k T : ℕ) := ∑ z∈eligible,(min (halfGcd z) T)^k

private theorem cap_one {ι : Type*} (S : Finset ι) (f : ι→ℕ) (k : ℕ) :
    (∑ z∈S,(min (f z) 1)^k)≤S.card := by
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
    sum_le_sum (s:=S) (fun z _=>pow_le_one₀ (Nat.zero_le _) (min_le_right (f z) 1) (n:=k))

private theorem mass_one (k : ℕ) : mass k 1≤eligible.card := cap_one eligible halfGcd k

private theorem layer_step {ι : Type*} (S : Finset ι) (f : ι→ℕ) (k t : ℕ) :
    (∑ z∈S,(min (f z) (t+1))^k)=(∑ z∈S,(min (f z) t)^k)+((t+1)^k-t^k)*(S.filter (fun z=>t<f z)).card := by
  have h (z : ι) : min (f z) (t+1) ^ k =
      min (f z) t ^ k+(if t<f z then (t+1)^k-t^k else 0) := by
    by_cases hz : t<f z
    · simp [min_eq_right (Nat.succ_le_iff.mpr hz),min_eq_right hz.le,hz,
        Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega : t≤t+1) k)]
    · simp [min_eq_left (show f z≤t+1 by omega),min_eq_left (by omega : f z≤t),hz]
  simp only [h,sum_add_distrib,Finset.sum_ite,Finset.sum_const_zero,add_zero,
    sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

private theorem increment (k t : ℕ) :
    mass k (t+1)=mass k t+((t+1)^k-t^k)*(eligible.filter (fun z=>t<halfGcd z)).card :=
  layer_step eligible halfGcd k t

private theorem first_mass (T : ℕ) :
    (mass 1 (T+1):ℝ)≤eligible.card+(X:ℝ)^2/2*(harmonic T:ℝ) := by
  induction T with
  | zero => simpa only [zero_add,harmonic_zero,Rat.cast_zero,mul_zero,add_zero]
              using (show (mass 1 1:ℝ)≤eligible.card by exact_mod_cast mass_one 1)
  | succ t ih =>
    rw [increment,harmonic_succ]; push_cast
    have H:=floor_tail (t+1) (by omega)
    have H' : (2*((t:ℝ)+1))*(eligible.filter fun z=>t+1<halfGcd z).card≤(X:ℝ)^2 := by exact_mod_cast H
    have scale : 0<2*((t:ℝ)+1):=by positivity
    have bound:=(le_div_iff₀' scale).mpr H'
    simpa [pow_one] using (show (mass 1 (t+1):ℝ)+(eligible.filter fun z=>t+1<halfGcd z).card≤
        eligible.card+(X:ℝ)^2/2*((harmonic t:ℝ)+((t:ℝ)+1)⁻¹) by
      have eq : (X:ℝ)^2/(2*((t:ℝ)+1))=(X:ℝ)^2/2*((t:ℝ)+1)⁻¹ := by rw [div_eq_mul_inv,mul_inv_rev]; ring
      rw [eq] at bound
      linarith only [ih,bound])

private theorem square_step {a b c t x : ℕ} (prev : 2*a≤2*c+3*t*x)
    (floorBound : 2*(t+1)*b≤x) :
    2*(a+(2*(t+1)+1)*b)≤2*c+3*(t+1)*x := by
  have coeff : 2*(2*(t+1)+1)≤3*(2*(t+1)):=by omega
  have h := (Nat.mul_le_mul_right b coeff).trans
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 3 floorBound)
  nlinarith only [prev,h]

private theorem square_total (M counts : ℕ→ℕ) (C Y : ℕ) (one : M 1≤C)
    (step : ∀ t, M (t+1)=M t+((t+1)^2-t^2)*counts t)
    (tail : ∀ t, 0<t→2*t*counts t≤Y) (T : ℕ) : 2*M (T+1)≤2*C+3*T*Y := by
  induction T with
  | zero => simpa only [zero_add,mul_zero,zero_mul,add_zero] using Nat.mul_le_mul_left 2 one
  | succ t ih =>
    rw [step]
    have delta : (t+1+1)^2-(t+1)^2=2*(t+1)+1 := by
      apply Nat.sub_eq_of_eq_add; ring
    rw [delta]
    exact square_step ih (tail (t+1) (by omega))

private theorem second_mass (T : ℕ) :
    2*mass 2 (T+1)≤2*eligible.card+3*T*X^2 :=
  square_total (mass 2) _ _ _ (mass_one 2) (increment 2) floor_tail T

private theorem clip_full {z : ℕ×ℕ} (hz : z∈eligible) :
    fullRate z.1 z.2 (2^480)*(2:ℝ)^1086≤2*(min (halfGcd z) (2^543):ℕ)^2 := by
  obtain ⟨p,q,_⟩:=eligible_props hz
  have H:=(rates_mul (by decide : 0<X) (prime_props p).1 (prime_props q).1 (2^480)).1
  have G : common z.1 z.2≤2*halfGcd z:=by unfold halfGcd; omega
  have R : ((common z.1 z.2:ℕ):ℝ)^2≤(2*(halfGcd z:ℝ))^2:=by exact_mod_cast Nat.pow_le_pow_left G 2
  by_cases small : halfGcd z≤2^543
  · rw [min_eq_left small]
    simp only [X,Nat.cast_pow,Nat.cast_ofNat] at H
    nlinarith only [H,R]
  · rw [min_eq_right (by omega)]; simp only [Nat.cast_pow,Nat.cast_ofNat]
    have h:=full_cap z.1 z.2 (2^480)
    linarith only [h]

private theorem clip_either {z : ℕ×ℕ} (hz : z∈eligible) :
    eitherRate z.1 z.2 (2^480)*(2:ℝ)^62≤(min (halfGcd z) (2^62):ℕ) := by
  obtain ⟨p,q,_⟩:=eligible_props hz
  have H:=(rates_mul (by decide : 0<X) (prime_props p).1 (prime_props q).1 (2^480)).2
  have G : common z.1 z.2≤2*halfGcd z:=by unfold halfGcd; omega
  by_cases small : halfGcd z≤2^62
  · rw [min_eq_left small]
    have R : (common z.1 z.2:ℝ)≤2*(halfGcd z:ℝ):=by exact_mod_cast G
    simp only [X,Nat.cast_pow,Nat.cast_ofNat] at H
    linarith only [H,R]
  · rw [min_eq_right (by omega)]; simp only [Nat.cast_pow,Nat.cast_ofNat]
    linarith only [either_cap z.1 z.2 (2^480)]

private theorem mass_mono (k T : ℕ) : mass k T≤mass k (T+1) :=
  sum_le_sum fun z _=>Nat.pow_le_pow_left (min_le_min_left (halfGcd z) (by omega)) k

private theorem base_count : (X:ℝ)^2<21000000*(eligible.card:ℝ) := by
  exact_mod_cast (show X^2<21000000*eligible.card from ChebyshevPrimeSample.eligible_count)

private theorem population_pos : (0:ℝ)<eligible.card := by
  nlinarith only [base_count,sq_nonneg (X:ℝ)]

private theorem pass_reciprocal {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    (FermatPassPopulation.passRate (p*q):ℝ)=1/((side p q:ℝ)*side q p) := by
  have nz:=Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  letI : NeZero (p*q):=⟨nz⟩
  have g : 0<common p q:=Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
  have eg : common q p=common p q:=Nat.gcd_comm ..
  have den : (p-1)*(q-1)=side p q*side q p*common p q^2 := by
    conv_lhs => rw [← side_mul (p:=p) (q:=q),←side_mul (p:=q) (q:=p),eg]
    ring
  simp only [FermatPassPopulation.passRate,dif_neg nz,FermatPassPopulation.pass_count hp hq ne,
    SingleBaseRepeat.unit_count hp hq ne, Rat.cast_div,Rat.cast_natCast,den,Nat.cast_mul,Nat.cast_pow,Rat.cast_mul,Rat.cast_pow]
  change (common p q:ℝ)^2/((side p q:ℝ)*side q p*(common p q:ℝ)^2)=_
  have scaled := mul_div_mul_right (1:ℝ) ((side p q:ℝ)*side q p) (show (common p q:ℝ)^2≠0 by positivity)
  simpa only [one_mul] using scaled

/-- A simpler bound for every sample size comes directly from the
existing mean pass rate, since the quotient of two uniform units is uniform. -/
theorem full_le_pass (m : ℕ) :
    mean fullRate m≤(m:ℝ)^2/2*(FermatPassPopulation.meanPass:ℝ) := by
  have point (z : ℕ×ℕ) (hz : z∈eligible) :
      fullRate z.1 z.2 m≤(m:ℝ)^2/2*(FermatPassPopulation.passRate (z.1*z.2):ℝ) := by
    obtain ⟨p,q,hpq⟩:=eligible_props hz
    have hp:=(prime_props p).2.2
    have hq:=(prime_props q).2.2
    have dp:=Nat.mul_pos (side_pos (q:=z.2) hp.one_lt) (side_pos (q:=z.1) hq.one_lt)
    have H:=birthday_mul dp m
    rw [Nat.cast_mul] at H
    rw [pass_reciprocal hp hq hpq.ne,mul_one_div,le_div_iff₀ (by exact_mod_cast dp)]
    unfold fullRate; linarith only [H]
  have h:=sum_le_sum (s:=eligible) point
  rw [←mul_sum] at h
  have h':=div_le_div_of_nonneg_right h population_pos.le
  simpa only [mean,FermatPassPopulation.meanPass,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,
    mul_div_assoc] using h'

theorem elementary_full_lt : mean fullRate (2^480)<1/(2:ℝ)^36 := by
  have h : (FermatPassPopulation.meanPass:ℝ)<1/(2:ℝ)^995 := by
    simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one] using
      (Rat.cast_lt (K:=ℝ)).mpr FermatPassPopulation.mean_lt
  apply (full_le_pass (2^480)).trans_lt
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [h]

private theorem full_arithmetic {s b c x : ℝ} (h : s*2^1086≤2*b)
    (m : 2*b≤2*c+3*2^543*x) (count : x<21000000*c) (pos : 0<c) :
    s<1/2^517*c := by
  norm_num at h m ⊢
  linarith only [h,m,count,pos]

private theorem either_arithmetic {s b c x hT : ℝ} (h : s*2^62≤b)
    (m : b≤c+x/2*hT) (cap : x/2*hT≤x/2*44) (count : x<21000000*c) (pos : 0<c) :
    s<1/2^33*c := by
  norm_num at h ⊢
  linarith only [h,m,cap,count,pos]

/-- The probability of any full collision in 2^480 independent draws is
less than 2^(-517), averaged over eligible products. -/
theorem full_lt : mean fullRate (2^480)<1/(2:ℝ)^517 := by
  have h := sum_le_sum (s:=eligible) (fun _ hz=>clip_full hz)
  rw [←sum_mul,←mul_sum] at h
  have cast : (∑ z∈eligible,((min (halfGcd z) (2^543):ℕ):ℝ)^2)=(mass 2 (2^543):ℝ) := by
    simp only [mass,Nat.cast_sum,Nat.cast_pow,pow_one]
  rw [cast] at h
  have m : (2:ℝ)*mass 2 (2^543)≤2*eligible.card+3*(2:ℝ)^543*(X:ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (mass_mono 2 (2^543))).trans (second_mass (2^543))
  unfold mean; apply (div_lt_iff₀ population_pos).mpr
  exact full_arithmetic h m base_count population_pos

/-- Every collision at either prime, including one-coordinate-only
collisions, has average probability less than 2^(-33). -/
theorem either_lt : mean eitherRate (2^480)<1/(2:ℝ)^33 := by
  have h := sum_le_sum (s:=eligible) (fun _ hz=>clip_either hz)
  rw [←sum_mul] at h
  have cast : (∑ z∈eligible,((min (halfGcd z) (2^62):ℕ):ℝ))=(mass 1 (2^62):ℝ) := by
    simp only [mass,Nat.cast_sum,Nat.cast_pow,pow_one]
  rw [cast] at h
  have hm := harmonic_le_one_add_log (2^62)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hm
  have cap : (harmonic (2^62):ℝ)<44 := hm.trans_lt (by norm_num1; linarith only [Real.log_two_lt_d9])
  have mm : (mass 1 (2^62):ℝ)≤mass 1 (2^62+1):=by exact_mod_cast mass_mono 1 (2^62)
  have m:=mm.trans (first_mass (2^62))
  have b:=mul_le_mul_of_nonneg_left cap.le (show 0≤(X:ℝ)^2/2 by positivity)
  unfold mean; apply (div_lt_iff₀ population_pos).mpr
  exact either_arithmetic h m b base_count population_pos

end PrimeFactors.FermatPowerBirthdayPopulation
