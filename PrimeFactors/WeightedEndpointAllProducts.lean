import PrimeFactors.FixedRatioFamilySieve
import PrimeFactors.FixedRatioPublicEdge
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.WeightedBands
import PrimeFactors.Multiplier
import Mathlib.Algebra.GeomSum

/-!
# Frequency of a correct rounded weighted sum over all eligible products

With U = 2^1024, the limiting weighted trace at q = U is bU + aN/U.
When its rounded value equals the genuine sum ap + bq, the factor pair
lies in a thin region bounded by a hyperbola. Divide the possible deficits
U − q into dyadic intervals. When the interval starts at or below 2^512,
sieve the range of p. Above that threshold, sieve the range of q.

The unit-error set covers floor, ceiling, and strict upward rounding. The
half-unit set includes both nearest-integer tie choices. Each population
bound fixes the two weights across the entire sample of eligible products.
-/
namespace PrimeFactors.WeightedEndpointAllProducts
open Finset MixedPrefixSample
open FixedRatioPublicEdge (U)
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
attribute [local irreducible] eligible primes sample ordered

/-- After multiplication by U, the endpoint error factors into two linear terms. -/
theorem identity (a b p q : ℝ) :
    (a*p+b*q)*(U:ℝ)-(b*(U:ℝ)^2+a*p*q)=((U:ℝ)-q)*(a*p-b*U) := by ring

/-- Counts both signs of the endpoint rounding error, including all ties. -/
noncomputable def near (a b : ℕ) := eligible.filter fun t =>
  |(a:ℝ)*t.1+b*t.2-(b*U+a*(t.1:ℝ)*t.2/U)|≤1

private theorem data {a b p q : ℕ} (h : (p,q)∈near a b) :
    p∈primes ∧ q∈primes ∧ q<U ∧ 0<q ∧
      ((U:ℝ)-q)*|(a:ℝ)*p-b*U|≤U := by
  obtain ⟨el,h⟩ := mem_filter.mp h
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_⟩
  rw [primes,mem_filter,mem_Ico] at qm
  have qu : q<U := by simpa only [X,U] using qm.1.2
  have diff : 0≤(U:ℝ)-q := sub_nonneg.mpr (by exact_mod_cast qu.le)
  refine ⟨qu,qm.2.pos,?_⟩
  have eq : ((a:ℝ)*p+b*q-(b*U+a*p*q/U))*U=((U:ℝ)-q)*(a*p-b*U) := by
    have un : (U:ℝ)≠0 := by norm_num [U]
    field_simp
    ring
  have bind := congrArg abs eq
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg U : 0≤(U:ℝ)),abs_of_nonneg diff] at bind
  change |(a:ℝ)*p+b*q-(b*U+a*p*q/U)|≤1 at h
  rw [←bind]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg U)

private noncomputable abbrev scale (j : ℕ) := (2:ℝ)^j
private noncomputable def Q (j : ℕ) := primes.filter fun q : ℕ =>
  (U:ℝ)-2*scale j≤q ∧ (q:ℝ)≤U-scale j
private noncomputable def P (a b j : ℕ) := primes.filter fun p : ℕ =>
  ((b:ℝ)*U-(U:ℝ)/scale j)/a≤p ∧ (p:ℝ)≤((b:ℝ)*U+(U:ℝ)/scale j)/a

private theorem covers {a b : ℕ} (ap : 0<a) :
    near a b⊆(range 1024).biUnion (fun j => P a b j ×ˢ Q j) := by
  rintro ⟨p,q⟩ h
  obtain ⟨pm,qm,qu,qp,small⟩ := data h
  let s := U-q
  have sn : 0<s := Nat.sub_pos_of_lt qu
  have su : s<2^1024 := by dsimp [s]; change _<U; omega
  let j := s.log2
  have jn : j<1024 := (Nat.log2_lt sn.ne').mpr su
  have low : 2^j≤s := (Nat.le_log2 sn.ne').mp le_rfl
  have high : s<2^(j+1) := Nat.lt_log2_self
  have sreal : (s:ℝ)=(U:ℝ)-q := Nat.cast_sub qu.le
  have loR : scale j≤(s:ℝ) := by dsimp only [scale]; exact_mod_cast low
  have hiR : (s:ℝ)<2*scale j := by
    dsimp only [scale]
    exact_mod_cast (show s<2*2^j by simpa only [pow_succ,Nat.mul_comm] using high)
  have sp : 0<scale j := by dsimp [scale]; positivity
  have ar : 0<(a:ℝ) := by exact_mod_cast ap
  have box := (mem_filter.mpr ⟨qm,show (U:ℝ)-2*scale j≤q ∧ (q:ℝ)≤U-scale j by
    rw [sreal] at hiR loR; constructor <;> linarith only [hiR,loR]⟩ : q∈Q j)
  have bound := (le_div_iff₀ sp).mpr (show |(a:ℝ)*p-b*U| * scale j≤U by
    rw [sreal] at loR
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right loR (abs_nonneg _)).trans small)
  obtain ⟨L,R⟩ := abs_le.mp bound
  refine mem_biUnion.mpr ⟨j,mem_range.mpr jn,mem_product.mpr ⟨mem_filter.mpr ⟨pm,?_,?_⟩,box⟩⟩
  · apply (div_le_iff₀ ar).mpr
    linarith only [L]
  · apply (le_div_iff₀ ar).mpr
    linarith only [R]

private theorem interval {S : Finset ℕ} {l h : ℝ} (ord : l≤h)
    (data : ∀ p∈S,p∈primes ∧ l≤p ∧ (p:ℝ)≤h) :
    (S.card:ℝ)≤h-l+1 ∧ (S.card:ℝ)≤(h-l+1)/11+2^323 := by
  refine ⟨PrimeFactors.card_le_real_diameter S (sub_nonneg.mpr ord) (by
    intro x hx y hy _
    linarith only [(data x hx).2.1,(data y hy).2.2]),?_⟩
  simpa only [Nat.cast_one,one_mul] using FixedRatioFamilySieve.single (p:=1) (by decide)
    ord S (by intro p hp; simpa only [Set.mem_Icc,Nat.cast_one,div_one] using data p hp)

private theorem per {a : ℕ} (ap : 0<a) (b j : ℕ) :
    ((P a b j ×ˢ Q j).card:ℝ) ≤ (2*(U:ℝ)/a)/11+scale j/11+2^838+(2*(U:ℝ)/a)/(11*scale j) := by
  let s := scale j
  let w := 2*(U:ℝ)/a/s
  have ar : 1≤(a:ℝ) := by exact_mod_cast ap
  have apos : 0<(a:ℝ) := by linarith only [ar]
  have sp : 0<s := by dsimp [s,scale]; positivity
  have wn : 0≤w := by dsimp only [w]; positivity
  have hQ := interval (S:=Q j) (l:=(U:ℝ)-2*s) (h:=(U:ℝ)-s) (by linarith only [sp])
    (fun _ m => mem_filter.mp m)
  rw [show (U:ℝ)-s-(U-2*s)=s by ring] at hQ
  let l := ((b:ℝ)*U-(U:ℝ)/s)/a
  let h := ((b:ℝ)*U+(U:ℝ)/s)/a
  have width : h-l=w := by dsimp only [h,l,w]; ring
  have hP := interval (S:=P a b j) (l:=l) (h:=h) (by linarith only [width,wn])
    (fun _ m => mem_filter.mp m)
  rw [width] at hP
  have ws : w*s=2*(U:ℝ)/a := by dsimp only [w]; field_simp; ring
  have div : w/11=(2*(U:ℝ)/a)/(11*s) := by dsimp only [w]; ring
  rw [card_product,Nat.cast_mul]
  change _ ≤ (2*(U:ℝ)/a)/11+s/11+2^838+(2*(U:ℝ)/a)/(11*s)
  by_cases small : j≤512
  · have cap : s≤(2:ℝ)^512 := pow_le_pow_right₀ (by norm_num) small
    have comp := mul_le_mul hP.2 hQ.1 (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ (w+1)/11*(s+1)+2^323*(s+1) := by linarith only [comp]
         _ ≤ _ := by
            nlinarith only [ws,div,cap,
              mul_le_mul_of_nonneg_left cap (by norm_num : 0≤(2:ℝ)^323)]
  · have cap : (2:ℝ)^512≤s := pow_le_pow_right₀ (by norm_num) (by omega : 512≤j)
    have wcap : w≤(2:ℝ)^513 := by
      apply (div_le_iff₀ sp).mpr
      apply (div_le_iff₀ apos).mpr
      have m := mul_le_mul_of_nonneg_right cap apos.le
      have c := mul_le_mul_of_nonneg_left ar (show 0≤(2:ℝ)^512 by norm_num)
      dsimp only [U]
      push_cast
      nlinarith only [m,c]
    have comp := mul_le_mul hP.1 hQ.2 (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ (w+1)*((s+1)/11+2^323) := comp
         _ ≤ _ := by
            nlinarith only [ws,div,wcap,mul_le_mul_of_nonneg_left wcap (by norm_num : 0≤(2:ℝ)^323)]

/-- Sum of the prime-count bounds over all 1,024 dyadic intervals for U − q. -/
theorem population {a : ℕ} (ap : 0<a) (b : ℕ) :
    ((near a b).card:ℝ)≤(2052*(U:ℝ)/a+U)/11+2^848 := by
  let c := 2*(U:ℝ)/a
  let w j := c/11+scale j/11+2^838+(c/11)*(1/2:ℝ)^j
  have cap := (card_le_card (covers (b:=b) ap)).trans card_biUnion_le
  have realcap : ((near a b).card:ℝ)≤∑ j∈range 1024,((P a b j ×ˢ Q j).card:ℝ) := by
    exact_mod_cast cap
  have bound : ((near a b).card:ℝ)≤∑ j∈range 1024, w j := by
    apply realcap.trans
    apply sum_le_sum
    intro j _
    apply (per ap b j).trans_eq
    dsimp only [w,c,scale]
    rw [div_pow,one_pow]
    ring
  have series := geom_sum_eq (by norm_num : (2:ℝ)≠1) 1024
  have first : ∑ j∈range 1024,scale j≤(U:ℝ) := by
    dsimp only [scale,U]
    push_cast
    rw [series]
    norm_num
  have last : ∑ j∈range 1024,(1/2:ℝ)^j≤2 := by
    rw [geom_sum_eq (by norm_num : (1/2:ℝ)≠1)]
    have pos : 0≤(1/2:ℝ)^1024 := by positivity
    linarith only [pos]
  simp only [w,c,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_div,←mul_sum] at bound
  have pos : 0≤2*(U:ℝ)/a/11 := by positivity
  change ((near a b).card:ℝ)≤(1024:ℝ)*(c/11)+(∑ j∈range 1024,scale j)/11+
    1024*2^838+(c/11)*(∑ j∈range 1024,(1/2:ℝ)^j) at bound
  calc _ ≤ _ := bound
       _ ≤ 1024*(c/11)+(U:ℝ)/11+1024*2^838+c/11*2 := by
          gcongr
       _ = _ := by dsimp only [c]; ring

private theorem rate {S : Finset (ℕ×ℕ)} {K e : ℕ} (cap : (S.card:ℝ)≤(K:ℝ)*U)
    (small : 21000000*(2^e*(K*U))≤2^2046) : 2^e*S.card<eligible.card := by
  have n : S.card≤K*U := by exact_mod_cast cap
  exact Nat.lt_of_mul_lt_mul_left (a:=21000000)
    (((Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^e) n)).trans small).trans_lt
      ChebyshevPrimeSample.eligible_count)

/-- Uniform over fixed positive first weights and all fixed nonnegative
second weights. The public product can be anywhere in the eligible sample. -/
theorem all_weights {a : ℕ} (ap : 0<a) (b : ℕ) : 2^990*(near a b).card<eligible.card := by
  apply rate (K:=188) _ (by decide +kernel)
  have nr : (2052*(U:ℝ))/a≤2052*U := div_le_self (by positivity) (by exact_mod_cast ap)
  exact (population ap b).trans (by dsimp only [U] at *; push_cast at *; linarith only [nr])

/-- Increasing the first weight tightens the strip in the smaller coordinate. -/
theorem weight_three {a : ℕ} (big : 3≤a) (b : ℕ) : 2^991*(near a b).card<eligible.card := by
  apply rate (K:=63) _ (by decide +kernel)
  have ar : 3≤(a:ℝ) := by exact_mod_cast big
  have nr : 2052*(U:ℝ)/a≤2052*U/3 := div_le_div_of_nonneg_left (by positivity) (by norm_num) ar
  exact (population (by omega) b).trans (by dsimp only [U] at *; push_cast at *; linarith only [nr])

/-- For rounding to a nearest integer, ties may go to either endpoint.
Doubling both weights converts its half-unit error to the previous event. -/
theorem nearest_iff {a b p q : ℕ} :
    (p,q)∈near (2*a) (2*b) ↔ (p,q)∈eligible ∧
      |(a:ℝ)*p+b*q-(b*U+a*p*q/U)|≤1/2 := by
  simp only [near,mem_filter,Nat.cast_mul,Nat.cast_ofNat]
  apply and_congr_right
  intro _
  have id : 2*(a:ℝ)*p+2*b*q-(2*b*U+2*a*p*q/U)=2*(a*p+b*q-(b*U+a*p*q/U)) := by ring
  rw [id,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  constructor <;> intro h <;> linarith

theorem nearest_three {a : ℕ} (big : 3≤a) (b : ℕ) : 2^992*(near (2*a) (2*b)).card<eligible.card := by
  apply rate (K:=32) _ (by decide +kernel)
  have ar : 6≤(((2*a:ℕ):ℝ)) := by exact_mod_cast (show 6≤2*a by omega)
  have nr : 2052*(U:ℝ)/(2*a:ℕ)≤2052*U/6 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) ar
  exact (population (by omega : 0<2*a) (2*b)).trans (by
    dsimp only [U] at *; push_cast at *; linarith only [nr])

/-- The real endpoint uses only the public product and fixed weights. -/
noncomputable def endpoint (a b N : ℕ) : ℝ := (b:ℝ)*U+(a:ℝ)*N/U

/-- Exact agreement of a chosen integer label with the true weighted sum. -/
noncomputable def matched (a b : ℕ) (choose : ℕ→ℤ) := eligible.filter fun t =>
  choose (t.1*t.2)=((a*t.1+b*t.2:ℕ):ℤ)

theorem matched_subset {a b : ℕ} {choose : ℕ→ℤ}
    (close : ∀ N, |(choose N:ℝ)-endpoint a b N|≤1) : matched a b choose⊆near a b := by
  rintro ⟨p,q⟩ h
  obtain ⟨el,eq⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨el,?_⟩
  have bound := close (p*q)
  rw [eq] at bound
  simpa only [endpoint,Int.cast_natCast,Int.cast_add,Int.cast_mul,Nat.cast_add,Nat.cast_mul,mul_assoc] using bound

theorem matched_nearest_subset {a b : ℕ} {choose : ℕ→ℤ}
    (close : ∀ N, |(choose N:ℝ)-endpoint a b N|≤1/2) :
    matched a b choose⊆near (2*a) (2*b) := by
  rintro ⟨p,q⟩ h
  obtain ⟨el,eq⟩ := mem_filter.mp h
  refine nearest_iff.mpr ⟨el,?_⟩
  have bound := close (p*q)
  rw [eq] at bound
  simpa only [endpoint,Int.cast_natCast,Int.cast_add,Int.cast_mul,Nat.cast_add,Nat.cast_mul,mul_assoc] using bound

/-- At a genuine label the natural square root is the absolute weighted gap.
The larger and smaller roots are the larger and smaller weighted factors;
their order depends on which of ap and bq is greater. -/
theorem genuine_roots {a b p q z : ℕ} (eq : z=a*p+b*q) :
    let d := (z^2-4*a*b*(p*q)).sqrt
    d=Nat.dist (a*p) (b*q) ∧ (z+d)/2=max (a*p) (b*q) ∧ (z-d)/2=min (a*p) (b*q) := by
  subst z
  dsimp only
  rw [multiplier_sum_square,Nat.add_sub_cancel_left,Nat.sqrt_eq']
  refine ⟨rfl,?_⟩
  rcases le_total (a*p) (b*q) with le|le
  · rw [Nat.dist_eq_sub_of_le le,max_eq_right le,min_eq_left le]
    omega
  · rw [Nat.dist_eq_sub_of_le_right le,max_eq_left le,min_eq_right le]
    omega

end PrimeFactors.WeightedEndpointAllProducts
