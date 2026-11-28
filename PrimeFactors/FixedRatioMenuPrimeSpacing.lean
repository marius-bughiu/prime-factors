import PrimeFactors.FixedRatioMenuSpacing

/-!
# Prime partners at arbitrary positions in the fixed 3:2 trace band

A menu gives a finite set of zero-based offsets for each smaller prime. It can change
with that prime, and the same menu applies to all its possible larger partners. A pair
counts when its true weighted sum is present at one of these unscreened positions.
Both square-root branches contribute, including the reflected branch outside the ratio band.

The partner estimate applies Brun–Titchmarsh to each sign separately. Padding each
integer interval by 2^496 makes its logarithm at least 340, even for a single partner.
The population bound also takes the finite Chebyshev theta estimates in `RangeTable`
as a premise. Both analytic inputs are stated explicitly in the theorem signatures.
-/

namespace PrimeFactors.FixedRatioMenuPrimeSpacing
open Finset Real MixedPrefixSample FixedRatioMenuSpacing
open FixedRatioBandPopulationShare (RangeTable)
open FixedRatioBudgetFrequency (pool)
open InteriorBatchPopulation (U)
open private PrimeFactors.FixedRatioMenuSpacing.signed PrimeFactors.FixedRatioMenuSpacing.span_side
  PrimeFactors.FixedRatioMenuSpacing.increment_nonneg PrimeFactors.FixedRatioMenuSpacing.reached_data from PrimeFactors.FixedRatioMenuSpacing
open private PrimeFactors.FixedRatioBudgetFrequency.rank_data from PrimeFactors.FixedRatioBudgetFrequency
open scoped Classical
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
attribute [local irreducible] eligible primes sample ordered pool
private abbrev H : ℕ := 2^512
private abbrev padding : ℕ := 2^496

private theorem prime_side (bt : WeightedCrowdingEstimates.BrunTitchmarsh) {t : ℝ} {u : Bool} {k : ℕ}
    (S : Finset ℕ) (band : ∀ q∈S,q.Prime ∧ q≤U ∧ √(k:ℝ)≤PrimeFactors.FixedRatioMenuSpacing.signed t u q ∧
      PrimeFactors.FixedRatioMenuSpacing.signed t u q<√((k:ℝ)+1)) :
    170*(S.card:ℝ) ≤ √2*(H:ℝ)*increment k+1+padding := by
  have nn := PrimeFactors.FixedRatioMenuSpacing.increment_nonneg k
  rcases S.eq_empty_or_nonempty with rfl|ne
  · simp only [card_empty,Nat.cast_zero,mul_zero]; positivity
  let l := S.min' ne
  let h := S.max' ne
  have lh : l≤h := min'_le _ _ (max'_mem ..)
  obtain ⟨lp,ltop,lowL,highL⟩ := band l (min'_mem ..)
  obtain ⟨_,htop,lowH,highH⟩ := band h (max'_mem ..)
  have hull : ∀ q∈Icc l h,q≤U ∧ √(k:ℝ)≤PrimeFactors.FixedRatioMenuSpacing.signed t u q ∧
      PrimeFactors.FixedRatioMenuSpacing.signed t u q<√((k:ℝ)+1) := by
    intro q qm
    obtain ⟨lq,qh⟩ := mem_Icc.mp qm
    refine ⟨qh.trans htop,?_⟩
    have lo := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (l:ℝ)≤q by exact_mod_cast lq))
      (Real.sqrt_nonneg (2:ℝ))
    have hi := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (q:ℝ)≤h by exact_mod_cast qh))
      (Real.sqrt_nonneg (2:ℝ))
    cases u <;> simp only [PrimeFactors.FixedRatioMenuSpacing.signed,Bool.false_eq_true,if_false,if_true] at * <;>
      constructor <;> linarith only [lo,hi,lowL,highL,lowH,highH]
  have len := PrimeFactors.FixedRatioMenuSpacing.span_side _ hull
  rw [show √(U:ℝ)=H from (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by norm_num [U,H])] at len
  let y := (Icc l h).card + padding
  let n := l-1
  have np : 0<n := by dsimp [n]; have := lp.one_lt; omega
  have pad : padding≤y := Nat.le_add_left ..
  have yp := (by decide +kernel : 1<padding).trans_le pad
  have sub : S⊆(Ioc n (n+y)).filter Nat.Prime := by
    intro q qm
    have lq : l≤q := min'_le _ _ qm
    have qh : q≤h := le_max' _ _ qm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,(band q qm).1⟩ <;>
      simp only [n,y,Nat.card_Icc] <;> have := lp.one_lt <;> omega
  have log : (340:ℝ)≤Real.log y := by
    apply le_trans _ (Real.log_le_log (by positivity : (0:ℝ)<2^496) (by exact_mod_cast pad))
    rw [Real.log_pow]; norm_num1; linarith only [Real.log_two_gt_d9]
  have b := bt n y np yp
  rw [←WeightedCrowdingEstimates.count_eq n (n+y) (by omega),Nat.cast_add,add_sub_cancel_left] at b
  have val := (lt_div_iff₀ ((by norm_num : (0:ℝ)<340).trans_le log)).mp b
  have cnt : (S.card:ℝ)≤((Ioc n (n+y)).filter Nat.Prime).card := by exact_mod_cast card_le_card sub
  have lg := mul_le_mul_of_nonneg_left log (Nat.cast_nonneg (((Ioc n (n+y)).filter Nat.Prime).card) : (0:ℝ)≤_)
  have paid : 170*(S.card:ℝ)≤y := by linarith only [lg,val,cnt]
  rw [show (y:ℝ)=((Icc l h).card:ℝ)+padding by dsimp [y]; push_cast; rfl] at paid
  exact paid.trans (add_le_add_right len _)

/-- For prime partners at most 2^1024, the total length term grows with the square root
of the number of selected shells. The second term pays for padding on both sides. -/
theorem prime_spacing (bt : WeightedCrowdingEstimates.BrunTitchmarsh) {t : ℝ} (L S : Finset ℕ)
    (band : ∀ q∈S,q.Prime ∧ q≤U ∧ ∃ k∈L, (k:ℝ)≤(√2*(√(q:ℝ)-t))^2 ∧ (√2*(√(q:ℝ)-t))^2<(k:ℝ)+1) :
    170*(S.card:ℝ) ≤ 2*√2*(H:ℝ)*√(L.card:ℝ)+2*(1+(padding:ℝ))*L.card := by
  let shell (k : ℕ) := S.filter fun q : ℕ => (k:ℝ)≤(√2*(√(q:ℝ)-t))^2 ∧ (√2*(√(q:ℝ)-t))^2<(k:ℝ)+1
  have each (k : ℕ) : 170*((shell k).card:ℝ)≤2*(√2*(H:ℝ)*increment k+1+padding) := by
    let side (u : Bool) := (shell k).filter fun q : ℕ => if u then t≤√(q:ℝ) else ¬t≤√(q:ℝ)
    have part (u : Bool) := prime_side bt (t:=t) (u:=u) (k:=k) (side u) (by
      intro q qm
      obtain ⟨sm,one⟩ := mem_filter.mp qm
      obtain ⟨mem,low,high⟩ := mem_filter.mp sm
      have pos : 0≤PrimeFactors.FixedRatioMenuSpacing.signed t u q := by
        cases u
        · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (le_of_not_ge (by simpa using one)))
        · exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (by simpa using one))
      have sq : (PrimeFactors.FixedRatioMenuSpacing.signed t u q)^2=(√2*(√(q:ℝ)-t))^2 := by
        cases u
        · simp [PrimeFactors.FixedRatioMenuSpacing.signed]; ring
        · rfl
      rw [←sq] at low high
      exact ⟨(band q mem).1,(band q mem).2.1,Real.sqrt_le_iff.mpr ⟨pos,low⟩,(Real.lt_sqrt pos).mpr high⟩)
    have size := filter_card_add_filter_neg_card_eq_card (s:=shell k) (fun q : ℕ => t≤√(q:ℝ))
    have counts : ((shell k).card:ℝ)=(side true).card+(side false).card := by exact_mod_cast size.symm
    linarith only [counts,part true,part false]
  have sub : S⊆L.biUnion shell := by
    intro q qm
    obtain ⟨_,_,k,km,lo,hi⟩ := band q qm
    exact mem_biUnion.mpr ⟨k,km,mem_filter.mpr ⟨qm,lo,hi⟩⟩
  have charge : (S.card:ℝ)≤∑ k∈L, ((shell k).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  calc
    _ ≤ 170*(∑ k∈L, ((shell k).card:ℝ)) := mul_le_mul_of_nonneg_left charge (by norm_num)
    _ = ∑ k∈L, 170*((shell k).card:ℝ) := mul_sum ..
    _ ≤ ∑ k∈L, 2*(√2*(H:ℝ)*increment k+1+padding) := sum_le_sum fun k _ => each k
    _ = 2*√2*(H:ℝ)*(∑ k∈L, increment k)+2*(1+(padding:ℝ))*L.card := by
      simp only [mul_add,←mul_assoc,sum_add_distrib,←mul_sum,mul_one,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left (sum_increments L) (by positivity)) _

private theorem all_within {L : ℕ→Finset ℕ} {p q w : ℕ} (wp : 1≤w) (wc : w≤15)
    (m : (p,q)∈reached w L) : (p,q)∈FixedRatioBudgetFrequency.ranks w (2048^2) := by
  obtain ⟨el,lab,k,_,rk⟩ := mem_filter.mp m
  have el' := el
  rw [eligible,sample,mem_filter] at el'
  obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp el'.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have size : p*q<2^2048 := (Nat.mul_lt_mul_of_lt_of_le pm.1.2 qm.1.2.le (by decide +kernel : 0<2*X)).trans_le
    (by decide +kernel : 2*X*(2*X)≤2^2048)
  have cap := QuotientStripFixedRationalPrimeBand.label_bound (Nat.mul_pos pm.2.pos qm.2.pos) size wp wc
  have lim : 8192*w^2 ≤ 2048^2 := (Nat.mul_le_mul_left 8192 (Nat.pow_le_pow_left wc 2)).trans
    (by decide +kernel : 8192*15^2≤2048^2)
  have bound := cap.trans lim
  have range := mem_Icc.mp lab
  rw [QuotientStripFixedRationalPrimeBand.labels,QuotientStripAdaptiveTrace.enclosure,Int.card_Icc] at bound
  have pos : 1≤FixedRatioBandRanks.position p q w := by change FixedRatioBandRanks.position p q w=(k:ℤ)+1 at rk; omega
  have upper : FixedRatioBandRanks.position p q w≤(2048^2:ℕ) := by
    unfold FixedRatioBandRanks.position
    dsimp only [Prod.fst,Prod.snd] at bound range
    omega
  exact mem_filter.mpr ⟨el,lab,pos,upper⟩

private theorem first_pool {L : ℕ→Finset ℕ} {p q w : ℕ} (wp : 1≤w) (wc : w≤15)
    (m : (p,q)∈reached w L) : p∈pool :=
  (PrimeFactors.FixedRatioBudgetFrequency.rank_data wp wc (s:=2048) (by decide) (by decide +kernel)
    (all_within wp wc m)).2.2.1

private theorem analytic_small (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {L : ℕ→Finset ℕ} {w s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s) (hs : s≤2048)
    (budget : ∀ p∈pool,(L p).card≤s^2) : 2^507*(reached w L).card < s*eligible.card := by
  let row (p : ℕ) := primes.filter fun q => (p,q)∈reached w L
  have cover : reached w L⊆pool.biUnion (fun p => (row p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ qm
    obtain ⟨_,second,_⟩ := PrimeFactors.FixedRatioMenuSpacing.reached_data wp wc qm
    exact mem_biUnion.mpr ⟨p,first_pool wp wc qm,mem_image_of_mem _ (mem_filter.mpr ⟨second,qm⟩ : q∈row p)⟩
  have price (p : ℕ) (pm : p∈pool) : (row p).card≤3*H*s/170 := by
    have bound := prime_spacing bt (t:=√(3*(p:ℝ)/2)) (L p) (row p) (by
      intro q qm
      have data := PrimeFactors.FixedRatioMenuSpacing.reached_data wp wc (mem_filter.mp qm).2
      have pr := data.2.1
      rw [primes,mem_filter] at pr
      exact ⟨pr.2,data.2.2⟩)
    have lim : ((L p).card:ℝ)≤(s:ℝ)^2 := by exact_mod_cast budget p pm
    have root := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg s,lim⟩
    have R : √(2:ℝ)≤29/20 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have coeff := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left R (by norm_num : (0:ℝ)≤2)) (Nat.cast_nonneg H : (0:ℝ)≤H)
    have leading := mul_le_mul coeff root (Real.sqrt_nonneg _) (by positivity)
    have scaled : 20*(1+(padding:ℝ))*s≤H :=
      (mul_le_mul_of_nonneg_left (show (s:ℝ)≤2048 by exact_mod_cast hs) (by positivity)).trans (by norm_num [padding,H])
    have slack := mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg s : (0:ℝ)≤s)
    have paid : 170*((row p).card:ℝ)≤3*(H:ℝ)*s := calc
      _ ≤ _ := bound
      _ ≤ 2*((29:ℝ)/20)*H*s+2*(1+(padding:ℝ))*(s:ℝ)^2 :=
        add_le_add leading (mul_le_mul_of_nonneg_left lim (by positivity))
      _ ≤ _ := by linear_combination slack/10
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [Nat.mul_comm]
    exact_mod_cast paid
  have mass := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun p pm => card_image_le.trans (price p pm))
  have cap : 7500*170*(reached w L).card ≤ U*(3*H*s) := calc
    _ ≤ (7500*170)*(pool.card*(3*H*s/170)) := Nat.mul_le_mul_left _ mass
    _ = (7500*pool.card)*(170*(3*H*s/170)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (FixedRatioBudgetFrequency.pool_price A) (Nat.mul_div_le _ _)
  apply Nat.lt_of_mul_lt_mul_left (a:=7500*170)
  calc
    _ = 2^507*((7500*170)*(reached w L).card) := by ac_rfl
    _ ≤ 2^507*(U*(3*H*s)) := Nat.mul_le_mul_left _ cap
    _ = (2^507*(U*(3*H)))*s := by ac_rfl
    _ ≤ ((7500*170)*2^2025)*s := Nat.mul_le_mul_right _ (by decide +kernel)
    _ < ((7500*170)*eligible.card)*s := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (FixedRatioBandPopulationShare.eligible_size A).1 (by decide)) sp
    _ = _ := by ac_rfl

/-- If each smaller prime has at most `s^2` selected offsets, fewer than a proportion
`s / 2^507` of eligible pairs place their true label at a selected position. -/
theorem analytic (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {L : ℕ→Finset ℕ} {w s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s)
    (budget : ∀ p∈pool,(L p).card≤s^2) : 2^507*(reached w L).card < s*eligible.card := by
  by_cases small : s≤2048
  · exact analytic_small A bt wp wc sp small budget
  have sub : reached w L ⊆ FixedRatioBudgetFrequency.ranks w (2048^2) := by
    rintro ⟨p,q⟩ qm
    exact all_within wp wc qm
  exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt
    ((FixedRatioBudgetFrequency.analytic (w:=w) (s:=2048) A bt wp wc (by decide) (by decide +kernel)).trans_le
      (Nat.mul_le_mul_right _ (by omega : 2048≤s)))

end PrimeFactors.FixedRatioMenuPrimeSpacing
