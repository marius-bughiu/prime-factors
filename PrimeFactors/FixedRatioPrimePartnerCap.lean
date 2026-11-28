import PrimeFactors.QuotientStripFixedRationalMirror
import PrimeFactors.FractionalRoughProjection
import PrimeFactors.WeightedCrowdingEstimates

/-!
# An interval sieve for prime pairs in the fixed 3:2 trace band

Fix the smaller prime. Every partner whose genuine weighted sum lies in the
wide enclosure, including partners on the reflected arc, belongs to one
interval of length `2^524`. Counting the integers coprime to the primorial
through 463 gives an unconditional upper bound. A separate comparison takes
the published Brun–Titchmarsh interval inequality as an explicit hypothesis.
-/

namespace PrimeFactors.FixedRatioPrimePartnerCap
open Finset MixedPrefixSample QuotientStripFixedRationalPrimeBand QuotientStripFixedRationalMirror
open NegativeCharacterPrimeCover (units)
open private PrimeFactors.QuotientStripFixedRationalMirror.info PrimeFactors.QuotientStripFixedRationalMirror.normalize
  from PrimeFactors.QuotientStripFixedRationalMirror
open private PrimeFactors.FractionalRoughProjection.interval_count from PrimeFactors.FractionalRoughProjection
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] occurrences hits primes eligible

private abbrev length : ℕ := 2^524
private noncomputable def wheel := quotientBudgetWheel 463
attribute [local irreducible] primorial
private theorem wheel_spec : 0<wheel ∧ 11*wheel.totient<wheel ∧ wheel<2^641 := by
  unfold wheel
  exact ⟨primorial_pos 463,quotientBudget_primorial_constants.2.2.2.2⟩
attribute [local irreducible] wheel

/-- An open-left interval of the specified integer length contains the
whole partner set, including its smallest prime. -/
private theorem partner_interval {p : ℕ} (S : Finset ℕ) (nonempty : S.Nonempty)
    (all : ∀ q∈S, (p,q)∈occurrences) :
    ∃ n : ℕ, X≤n+1 ∧ S⊆(Ioc n (n+length)).filter Nat.Prime := by
  let l := S.min' nonempty
  let h := S.max' nonempty
  obtain ⟨pm,lm,_,low,_⟩ := PrimeFactors.QuotientStripFixedRationalMirror.info (all l (min'_mem _ _))
  have top := (PrimeFactors.QuotientStripFixedRationalMirror.info (all h (max'_mem _ _))).2.2.2.2
  rw [primes,mem_filter,mem_Ico] at pm lm
  have pos : (0:ℝ)<p := by exact_mod_cast pm.2.pos
  have cap : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pm.1.2.le.trans (by decide +kernel : 2*X≤2^1024)
  have width : (h:ℝ)+1≤(l:ℝ)+(2:ℝ)^524 := by
    have a := (le_div_iff₀ pos).mp low
    have b := (div_le_iff₀ pos).mp top
    dsimp only [radius] at a b
    push_cast at a b
    linarith only [a,b,cap]
  have room : h+1≤l+length := by exact_mod_cast width
  have lpos : 0<l := lm.2.pos
  refine ⟨l-1,by omega,?_⟩
  intro q qm
  have qpr := (PrimeFactors.QuotientStripFixedRationalMirror.info (all q qm)).2.1
  rw [primes,mem_filter] at qpr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have lowQ := min'_le _ _ qm; omega,
    by have hiQ := le_max' _ _ qm; omega⟩,qpr.2⟩

/-- The same Möbius discrepancy at each endpoint gives an upper bound in
an arbitrary translated interval. -/
private theorem unit_upper (n y : ℕ) {W : ℕ} (wp : 0<W) :
    (((Ioc n (n+y)).filter (·.Coprime W)).card:ℝ)≤(y:ℝ)*W.totient/W+4*Real.sqrt W := by
  have upper := (abs_le.mp (CoprimePrefixDiscrepancy.discrepancy (n+y) wp)).2
  have lower := (abs_le.mp (CoprimePrefixDiscrepancy.discrepancy n wp)).1
  have parts : (((Ioc n (n+y)).filter (·.Coprime W)).card:ℝ)+(units W n).card=(units W (n+y)).card := by
    exact_mod_cast PrimeFactors.FractionalRoughProjection.interval_count W n (n+y) (Nat.le_add_right ..)
  rw [Nat.cast_add,add_mul,add_div] at upper
  linarith only [upper,lower,parts]

/-- This bound on prime partners is unconditional and includes the second
quadratic root of the weighted trace. -/
theorem elementary_partners {p : ℕ} (S : Finset ℕ) (all : ∀ q∈S, (p,q)∈occurrences) :
    S.card≤3*2^519 := by
  rcases S.eq_empty_or_nonempty with emp|nonempty
  · simp [emp]
  obtain ⟨n,start,sub⟩ := partner_interval S nonempty all
  obtain ⟨wp,ratio,upper⟩ := wheel_spec
  have unitsSub : S⊆(Ioc n (n+length)).filter (·.Coprime wheel) := by
    intro q qm
    obtain ⟨qi,prime⟩ := mem_filter.mp (sub qm)
    have large := (by decide +kernel : (2:ℕ)^641≤X).trans (start.trans (mem_Ioc.mp qi).1)
    exact mem_filter.mpr ⟨qi,prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wp (upper.trans_le large))⟩
  have u := unit_upper n length wp
  have denom : (0:ℝ)<wheel := by exact_mod_cast wp
  have fraction : (wheel.totient:ℝ)/wheel≤1/11 := by
    apply (div_le_iff₀ denom).mpr
    have r : 11*(wheel.totient:ℝ)<wheel := by exact_mod_cast ratio
    linarith only [r]
  have root : Real.sqrt wheel≤(2:ℝ)^321 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have cap : (wheel:ℝ)<2^641 := by exact_mod_cast upper
    exact cap.le.trans (by norm_num)
  have budget : ((S.card:ℕ):ℝ)≤(3:ℝ)*2^519 := by
    have mass : (S.card:ℝ)≤((Ioc n (n+length)).filter (·.Coprime wheel)).card := by
      exact_mod_cast card_le_card unitsSub
    rw [mul_div_assoc] at u
    have dens := mul_le_mul_of_nonneg_left fraction (show 0≤(length:ℝ) by positivity)
    apply (mass.trans u).trans
    calc _ ≤ (length:ℝ)*(1/11)+4*2^321 := add_le_add dens (mul_le_mul_of_nonneg_left root (by norm_num))
         _ ≤ _ := by norm_num [length]
  exact_mod_cast budget

/-- Using the stated short-interval Brun–Titchmarsh inequality in place of
the elementary wheel gives a smaller cap in the identical interval. -/
theorem bt_partners (bt : WeightedCrowdingEstimates.BrunTitchmarsh) {p : ℕ} (S : Finset ℕ)
    (all : ∀ q∈S, (p,q)∈occurrences) : S.card≤3*2^515 := by
  rcases S.eq_empty_or_nonempty with emp|nonempty
  · simp [emp]
  obtain ⟨n,start,sub⟩ := partner_interval S nonempty all
  have np : 0<n := by
    have sz : 2≤X := by decide +kernel
    omega
  have B := bt n length np (by decide +kernel)
  have eqn := WeightedCrowdingEstimates.count_eq n (n+length) (Nat.le_add_right ..)
  rw [←eqn,Nat.cast_add,add_sub_cancel_left] at B
  have lg : (350:ℝ)≤Real.log (length:ℝ) := by
    rw [show (length:ℝ)=(2:ℝ)^524 by norm_num [length],Real.log_pow]
    norm_num1
    linarith only [Real.log_two_gt_d9]
  have bound : (2:ℝ)*length/Real.log (length:ℝ)≤3*2^515 := by
    apply (div_le_iff₀ ((by norm_num : (0:ℝ)<350).trans_le lg)).mpr
    calc _ ≤ (3*2^515:ℝ)*350 := by norm_num [length]
         _ ≤ _ := mul_le_mul_of_nonneg_left lg (by positivity)
  apply (card_le_card sub).trans
  exact_mod_cast (B.trans_le bound).le

private theorem normalize_partners {H e : ℕ}
    (bound : ∀ p : ℕ, ∀ S : Finset ℕ, (∀ q∈S, (p,q)∈occurrences) → S.card≤H)
    (scale : 41056*(2^e*H)≤X) :
    2^e*occurrences.card<eligible.card ∧ 2^e*(hits 15).card<eligible.card := by
  let Q p := primes.filter fun q => (p,q)∈occurrences
  have cover : occurrences⊆primes.biUnion (fun p => (Q p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨pm,qm,_⟩ := PrimeFactors.QuotientStripFixedRationalMirror.info hm
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,hm⟩ : q∈Q p)⟩
  have count := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun p _ =>
    card_image_le.trans (bound p (Q p) (fun q qm => (mem_filter.mp qm).2))))
  have rare := PrimeFactors.QuotientStripFixedRationalMirror.normalize count scale
  exact ⟨rare,(Nat.mul_le_mul_left _ (card_le_card includes_hits)).trans_lt rare⟩

theorem elementary : 2^487*occurrences.card<eligible.card ∧ 2^487*(hits 15).card<eligible.card :=
  normalize_partners (fun _ => elementary_partners) (by decide +kernel)

theorem brun_titchmarsh (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    2^491*occurrences.card<eligible.card ∧ 2^491*(hits 15).card<eligible.card :=
  normalize_partners (fun _ => bt_partners bt) (by decide +kernel)

end PrimeFactors.FixedRatioPrimePartnerCap
