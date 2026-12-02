import PrimeFactors.AffinePowerMenuPopulation

/-! A union bound over all positive coefficient pairs for kN±c. The common
factor t of the coefficients scales the exponent, while the two primitive
coefficients have height at most H/t. The proof uses two subintervals of
each binary magnitude of t. -/
namespace PrimeFactors.AffinePowerUnrestrictedPopulation

open Finset MixedPrefixSample AffineExponentLanes AffinePowerLocalPopulation
open AffinePowerMenuPopulation
open private mem_coefficients union_weight from PrimeFactors.AffinePowerMenuPopulation

set_option exponentiation.threshold 8192
attribute [local irreducible] hitProducts eligible

/-- All signed affine exponents and all ratio choices within the two heights. -/
noncomputable def products (B K : ℕ) :=
  ((univ : Finset Bool) ×ˢ ((Icc 1 (2^K)) ×ˢ (Icc 1 (2^K)))).biUnion fun z =>
    hitProducts (affine z.1 z.2.1 z.2.2) B

private def lower (i : ℕ) : ℕ :=
  let v := 2^(i/2)
  if i%2=0 then v else v+v/2

private def upper (H i : ℕ) : ℕ := min (H+1) (lower (i+1))

private theorem lower_pos (i : ℕ) : 0<lower i := by
  have pos : 0<(2:ℕ)^(i/2) := pow_pos (by decide) _
  by_cases e : i%2=0
  · simpa only [lower,if_pos e] using pos
  · simp only [lower,if_neg e]
    exact pos.trans_le (Nat.le_add_right ..)

private theorem covers {K t : ℕ} (tp : 0<t) (ht : t≤2^K) :
    ∃ i<2*(K+1), lower i ≤ t ∧ t < upper (2^K) i := by
  let j := Nat.log 2 t
  let v := 2^j
  have lo : v≤t := Nat.pow_log_le_self _ tp.ne'
  have hi : t<v*2 := by simpa only [v,j,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1<2) t
  have jk : j≤K := (Nat.log_mono_right ht).trans_eq (Nat.log_pow (by decide) _)
  have first : lower (2*j)=v := by simp [lower,v]
  have middle : lower (2*j+1)=v+v/2 := by
    rw [lower,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
    simp [v]
  have last : lower (2*j+1+1)=v*2 := by
    rw [show 2*j+1+1=2*(j+1) by omega]
    simp [lower,v,pow_succ]
  by_cases h : t<v+v/2
  · exact ⟨2*j,by omega,first ▸ lo,lt_min (by omega) (middle ▸ h)⟩
  · exact ⟨2*j+1,by omega,middle ▸ (by omega),lt_min (by omega) (last ▸ hi)⟩

private abbrev Label := ℕ × Bool × ℕ × ℕ

private noncomputable def labels (H i : ℕ) : Finset Label :=
  (Ico (lower i) (upper H i)) ×ˢ ((univ : Finset Bool) ×ˢ coefficients (H/lower i))

private def scaled (z : Label) (n : ℕ) := z.1*affine z.2.1 z.2.2.1 z.2.2.2 n

private noncomputable def block (B H i : ℕ) :=
  (labels H i).biUnion fun z => hitProducts (scaled z) B

private theorem affine_scale (sg : Bool) (k c t n : ℕ) :
    affine sg (t*k) (t*c) n = t*affine sg k c n := by
  cases sg <;> simp [affine,Nat.mul_sub,Nat.mul_add,Nat.mul_assoc]

private theorem contained (B K : ℕ) :
    products B K ⊆ (range (2*(K+1))).biUnion (block B (2^K)) := by
  intro z hz
  obtain ⟨⟨sg,k,c⟩,hp,hz⟩ := mem_biUnion.mp hz
  obtain ⟨hk,hc⟩ := mem_product.mp (mem_product.mp hp).2
  obtain ⟨kp,ku⟩ := mem_Icc.mp hk
  obtain ⟨cp,cu⟩ := mem_Icc.mp hc
  let t := k.gcd c
  have tp : 0<t := Nat.gcd_pos_of_pos_left _ kp
  have tk : t ∣ k := Nat.gcd_dvd_left ..
  have tc : t ∣ c := Nat.gcd_dvd_right ..
  have ek : t*(k/t)=k := Nat.mul_div_cancel' tk
  have ec : t*(c/t)=c := Nat.mul_div_cancel' tc
  have small := (Nat.le_of_dvd kp tk).trans ku
  obtain ⟨i,ii,il,iu⟩ := covers tp small
  have bound {m : ℕ} (cap : m≤2^K) (eq : t*(m/t)=m) : m/t≤2^K/lower i := by
    apply (Nat.le_div_iff_mul_le (lower_pos i)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ il).trans (eq.le.trans cap)
  have coeff : (k/t,c/t) ∈ coefficients (2^K/lower i) := mem_coefficients.mpr
    ⟨⟨Nat.div_pos (Nat.le_of_dvd kp tk) tp,bound ku ek⟩,
      ⟨Nat.div_pos (Nat.le_of_dvd cp tc) tp,bound cu ec⟩,Nat.coprime_div_gcd_div_gcd tp⟩
  refine mem_biUnion.mpr ⟨i,mem_range.mpr ii,mem_biUnion.mpr ⟨(t,sg,k/t,c/t),
    mem_product.mpr ⟨mem_Ico.mpr ⟨il,iu⟩,mem_product.mpr ⟨mem_univ _,coeff⟩⟩,?_⟩⟩
  have eq : scaled (t,sg,k/t,c/t)=affine sg k c := by
    funext n
    change t*affine sg (k/t) (c/t) n=affine sg k c n
    rw [←affine_scale,ek,ec]
  rwa [eq]

private def coeffCap (h : ℕ) := 3*((h+1)/2)^2

private theorem coeff_bound (h : ℕ) : (coefficients h).card ≤ coeffCap h := by
  have sub : coefficients h ⊆ coefficients (2*((h+1)/2)) := by
    intro z hz
    obtain ⟨a,b,c⟩ := mem_coefficients.mp hz
    exact mem_coefficients.mpr ⟨⟨a.1,by omega⟩,⟨b.1,by omega⟩,c⟩
  exact (card_le_card sub).trans (coefficient_count _)

private def perScaled (B T t : ℕ) :=
  2*((2^B)^2*T^2*(2*((B*t)*(2*X)/1023)) + 2*(2*X)^2)

private def blockCost (B H i T : ℕ) :=
  (upper H i - lower i)*(2*coeffCap (H/lower i))*perScaled B T (upper H i-1) / T

private theorem per_mono {B T t u : ℕ} (h : t≤u) : perScaled B T t ≤ perScaled B T u := by
  unfold perScaled
  gcongr

private theorem block_count (B H i T : ℕ) (bs : 2^B≤X) (hs : H≤X) (tp : 0<T)
    (tu : T≤2*X) : (block B H i).card ≤ blockCost B H i T := by
  let lim := perScaled B T (upper H i - 1)
  have cap := union_weight (labels H i) (fun z => hitProducts (scaled z) B) T lim (by
    rintro ⟨t,sg,k,c⟩ hm
    obtain ⟨ht,hc⟩ := mem_product.mp hm
    obtain ⟨tl,th⟩ := mem_Ico.mp ht
    obtain ⟨hk,hc,cop⟩ := mem_coefficients.mp (mem_product.mp hc).2
    have unit : OneLane (affine sg k c) := one_lane sg hk.1 hc.1 cop (hc.2.trans ((Nat.div_le_self ..).trans hs))
    exact (scaled_two_sided_budget _ unit ((lower_pos i).trans_le tl) bs tp tu).trans
      (per_mono (Nat.le_pred_of_lt th)))
  have count : (labels H i).card ≤ (upper H i-lower i)*(2*coeffCap (H/lower i)) := by
    simp only [labels,card_product,Nat.card_Ico,card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (coeff_bound _))
  apply (Nat.le_div_iff_mul_le tp).mpr
  rw [Nat.mul_comm _ T]
  exact cap.trans (Nat.mul_le_mul_right _ count)

private def cutoff (L i : ℕ) := 2^(L-i/4)

/-- Compute a numeric sum without enumerating any primes or coefficients. -/
private def totalCost (L B H : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => totalCost L B H n + blockCost B H n (cutoff L n)

private theorem cost_eq (L B H n : ℕ) :
    ∑ i∈range n, blockCost B H i (cutoff L i) = totalCost L B H n := by
  induction n with
  | zero => simp [totalCost]
  | succ n ih => rw [sum_range_succ,ih,totalCost]

private theorem total_count {L B K : ℕ} (ls : 2^L≤2*X) (bs : 2^B≤X) (hs : 2^K≤X) :
    (products B K).card ≤ totalCost L B (2^K) (2*(K+1)) := by
  rw [←cost_eq]
  refine ((card_le_card (contained B K)).trans card_biUnion_le).trans (sum_le_sum (fun i _ =>
    block_count _ _ _ _ bs hs (pow_pos (by decide) _) ?_))
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le L (i/4))).trans ls

private theorem normalize {s c n V : ℕ} (bound : s≤c)
    (price : (21000000*2^V)*c≤2^2046) (den : 2^2046<21000000*n) :
    2^V*s<n := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←Nat.mul_assoc]
  exact ((Nat.mul_le_mul_left _ bound).trans price).trans_lt den

/-- All signed affine exponents with positive coefficients ≤2^64, with no
coprimality condition, and all positive rational heights ≤2^256. -/
theorem unrestricted : 2^97*(products 256 64).card < eligible.card :=
  normalize (s:=(products 256 64).card) (c:=totalCost 257 256 (2^64) (2*(64+1)))
    (n:=eligible.card) (V:=97) (total_count (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) ChebyshevPrimeSample.eligible_count

/-- With both the coefficient and ratio height at most 65,536. -/
theorem unrestricted16 : 2^435*(products 16 16).card < eligible.card :=
  normalize (s:=(products 16 16).card) (c:=totalCost 499 16 (2^16) (2*(16+1)))
    (n:=eligible.card) (V:=435) (total_count (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) ChebyshevPrimeSample.eligible_count

/-- The factor 7 in both coefficients makes an actual difference on this
small product. The corresponding primitive exponent is tested in classroom. -/
theorem classroom_scaled :
    affine false 7 7 667 = 4662 ∧ (3:ZMod 667)^4662=202 ∧
    (2:ZMod 667)^4662=144 ∧ Nat.gcd (202-144) 667=29 := by
  refine ⟨by decide,?_,?_,by decide⟩ <;> reduce_mod_char

end PrimeFactors.AffinePowerUnrestrictedPopulation
