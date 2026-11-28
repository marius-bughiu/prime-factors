import PrimeFactors.FixedRatioFirstLabelPopulation

/-!
# Frequency of an early genuine label in a fixed (3,2) row

A budget counts consecutive integer labels before congruence screening.
The event includes genuine sums represented by either quadratic root,
even when the actual ratio is outside the supplied band. For budgets
of the form s² the exact rank inequality bounds the partner interval
length by 3·2^512·s. Counting all integers gives the elementary result.
The sharper result counts primes using the unconditional theta table and
the published Brun–Titchmarsh inequality.
-/
namespace PrimeFactors.FixedRatioBudgetFrequency
open Finset MixedPrefixSample FixedRatioBandRanks
open QuotientStripFixedRationalPrimeBand (radius labels)
open FixedRatioBandPopulationShare (RangeTable)
open FixedRatioBandUnconditionalIntervals (mem_segment)
open InteriorBatchPopulation (U)
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes ordered sample

private abbrev H : ℕ := 2^512
private abbrev tick : ℕ := 2^1014
/-- A fixed interval containing every possible smaller prime in the budget range. -/
noncomputable def pool := FixedRatioBandUnconditionalIntervals.segment (588*tick:ℕ) (684*tick:ℕ)

/-- Eligible pairs whose genuine sum is present and occurs among the first
B consecutive integer labels, counting from one with no screening. -/
noncomputable def ranks (w B : ℕ) := eligible.filter fun z =>
  ((3*z.1+2*z.2:ℕ):ℤ)∈labels (z.1*z.2) w ∧ 1≤position z.1 z.2 w ∧ position z.1 z.2 w≤B

private theorem rank_data {p q w s : ℕ} (wp : 1≤w) (wc : w≤15) (spos : 0<s) (small : s≤2^500)
    (m : (p,q)∈ranks w (s^2)) :
    p∈primes ∧ q∈primes ∧ p∈pool ∧ |3*(p:ℤ)-2*q| < 3*(H:ℤ)*s := by
  obtain ⟨el,label,rk⟩ := mem_filter.mp m
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,cut,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_⟩
  rw [primes,mem_filter,mem_Ico] at pm qm
  have pU := pm.1.2.trans_eq (by decide +kernel : 2*X=U)
  have qU := qm.1.2.trans_eq (by decide +kernel : 2*X=U)
  have pp := pm.2.pos
  have qp := qm.2.pos
  have big : (2:ℝ)^1023≤Real.sqrt ((p*q:ℕ):ℝ) := (Real.le_sqrt (by positivity) (by positivity)).mpr
    ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast (show 2^2047≤p*q from cut)))
  have rlo : (1:ℝ)/2^505≤radius w := by
    dsimp only [radius]
    exact div_le_div_of_nonneg_right (by exact_mod_cast wp) (by positivity)
  have rcap : radius w≤1/2 := by
    dsimp only [radius]
    have w' : (w:ℝ)≤15 := by exact_mod_cast wc
    linarith only [w']
  have room := mul_le_mul big rlo (by positivity : (0:ℝ)≤1/2^505) (Real.sqrt_nonneg _)
  have budget : s^2≤3*p+2*q := by
    have n := (Nat.pow_le_pow_left small 2).trans (by decide +kernel : (2^500)^2≤X)
    omega
  have rank := (within_budget (Nat.mul_pos pp qp) rcap ((by norm_num : (6:ℝ)≤2^1023*(1/2^505)).trans room) budget label).mp rk
  have ac : 0<(s:ℤ) := by exact_mod_cast spos
  have pc : (p:ℤ)<U := by exact_mod_cast pU
  have qc : (q:ℤ)<U := by exact_mod_cast qU
  push_cast at rank
  have gap {k : ℕ} (weight : 2*(3*(p:ℤ)+2*q)≤(k:ℤ)^2*(U:ℤ)) :
      |3*(p:ℤ)-2*q| < (k:ℤ)*H*s := by
    have bound := mul_le_mul_of_nonneg_left weight (sq_nonneg (s:ℤ))
    have sq : |3*(p:ℤ)-2*q|^2 < ((k:ℤ)*H*s)^2 := by
      rw [sq_abs]
      have u : (U:ℤ)=(H:ℤ)^2 := by norm_num [U,H]
      rw [u] at bound
      nlinarith only [rank,bound,sq_nonneg ((s:ℤ)^2)]
    exact (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg
      (mul_nonneg (Int.natCast_nonneg k) (Int.natCast_nonneg H)) (Int.natCast_nonneg s))).mp sq
  have rough0 : |3*(p:ℤ)-2*q| < 4*(H:ℤ)*s := gap (k:=4) (by
    change 2*(3*(p:ℤ)+2*q)≤16*(U:ℤ)
    linarith only [pc,qc,Int.natCast_nonneg U])
  have rough := abs_lt.mp rough0
  have tpos := Int.natCast_nonneg tick
  have lever : 4*(H:ℤ)*s≤tick := by
    exact_mod_cast (Nat.mul_le_mul_left (4*H) small).trans (by decide +kernel : 4*H*2^500≤tick)
  have pmax : p≤684*tick := by
    have endcap : (U:ℤ)=1024*tick := by norm_num [U,tick]
    rw [endcap] at qc
    exact_mod_cast (show (p:ℤ)≤684*tick by linarith only [rough.2,lever,qc,tpos])
  have pmin : 588*tick<p := by
    apply Nat.lt_of_not_ge
    intro low
    have px : (p:ℤ)≤588*tick := by exact_mod_cast low
    have qx : q≤883*tick := by exact_mod_cast (show (q:ℤ)≤883*tick by linarith only [rough.1,lever,px,tpos])
    exact (not_lt_of_ge cut) ((Nat.mul_le_mul low qx).trans_lt (by decide +kernel))
  have hard : 2*(3*(p:ℤ)+2*q)≤(3:ℤ)^2*U := by
    have pcap : (p:ℤ)≤684*tick := by exact_mod_cast pmax
    have top : 2*(3*(684*(tick:ℤ))+2*U)≤(3:ℤ)^2*U := by norm_num [U,tick]
    linarith only [top,pcap,qc]
  exact ⟨mem_segment.mpr ⟨pm.2,pU.le,by exact_mod_cast pmin,by exact_mod_cast pmax⟩,gap hard⟩

private theorem interval {p w s : ℕ} {S : Finset ℕ} (wp : 1≤w) (wc : w≤15)
    (sp : 0<s) (hs : s≤2^500) (mem : ∀ q∈S,(p,q)∈ranks w (s^2)) (ne : S.Nonempty) :
    ∃ n : ℕ, 0<n ∧ S⊆(Ioc n (n+3*H*s)).filter Nat.Prime := by
  let l := S.min' ne
  have lm : l∈S := min'_mem ..
  obtain ⟨_,lprime,_,lg⟩ := rank_data wp wc sp hs (mem _ lm)
  rw [primes,mem_filter,mem_Ico] at lprime
  have two : 2≤l := (by decide +kernel : 2≤X).trans lprime.1.1
  refine ⟨l-1,by omega,?_⟩
  intro q qm
  obtain ⟨_,qprime,_,qg⟩ := rank_data wp wc sp hs (mem q qm)
  rw [primes,mem_filter] at qprime
  have lq := min'_le S q qm
  have bot := (abs_lt.mp qg).1
  have top := (abs_lt.mp lg).2
  have d : q<l+3*H*s := by
    exact_mod_cast (show (q:ℤ)<l+3*H*s by linarith only [bot,top])
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by change l-1<q; change l≤q at lq; omega,by omega⟩,qprime.2⟩

private theorem count {P : Finset ℕ} {w s C : ℕ}
    (first : ∀ p q,(p,q)∈ranks w (s^2) → p∈P ∧ q∈primes)
    (each : ∀ p : ℕ, ∀ S : Finset ℕ, (∀ q∈S,(p,q)∈ranks w (s^2)) → S.card≤C) :
    (ranks w (s^2)).card≤P.card*C := by
  let choices (p : ℕ) := primes.filter fun q => (p,q)∈ranks w (s^2)
  have cover : ranks w (s^2) ⊆ P.biUnion (fun p => (choices p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨pm,qm⟩ := first p q hm
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,hm⟩ : q∈choices p)⟩
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun p _ =>
    card_image_le.trans (each p (choices p) (fun _ h => (mem_filter.mp h).2))))

/-- An unconditional bound linear in s on the share attained by s² labels. -/
theorem elementary {w s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s) (hs : s≤2^500) :
    2^494*(ranks w (s^2)).card<s*eligible.card := by
  have frequency := count (P:=primes) (w:=w) (s:=s) (C:=3*H*s)
    (fun _ _ hm => ⟨(rank_data wp wc sp hs hm).1,(rank_data wp wc sp hs hm).2.1⟩) (by
      intro p S mem
      rcases S.eq_empty_or_nonempty with empty|nonempty
      · simp [empty]
      obtain ⟨n,_,sub⟩ := interval wp wc sp hs mem nonempty
      exact (card_le_card (sub.trans (filter_subset ..))).trans (by simp))
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  have sc := Nat.mul_le_mul_right (primes.card*s) (by decide +kernel : 41056*(2^494*(3*H))≤X)
  calc
    _ ≤ 41056*(2^494*(primes.card*(3*H*s))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ frequency)
    _ = (41056*(2^494*(3*H)))*(primes.card*s) := by ac_rfl
    _ ≤ X*(primes.card*s) := sc
    _ = s*(X*primes.card) := by ac_rfl
    _ < s*(41056*eligible.card) := Nat.mul_lt_mul_of_pos_left SquareRootPhasePopulation.marginal sp
    _ = _ := by ac_rfl

/-- Table 14 bounds the smaller-prime interval independently of the budget. -/
theorem pool_price (A : RangeTable) : 7500*pool.card≤U := by
  have h := FixedRatioBandPopulationShare.segment_upper A (x:=(588*tick:ℕ)) (y:=(684*tick:ℕ))
    (by norm_num [tick]) (by norm_num [tick]) (by norm_num [tick])
  change 709*(pool.card:ℝ)<(1+2/10^12)*(684*tick:ℕ)-(1-2/10^12)*(588*tick:ℕ) at h
  have upper : (7500:ℝ)*pool.card≤(2:ℝ)^1024 := by
    norm_num [tick] at h
    linarith only [h]
  exact_mod_cast upper

/-- Table 14 bounds the smaller-prime pool; Brun–Titchmarsh counts partners in
the translated interval forced by the exact rank. -/
theorem analytic {w s : ℕ} (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    (wp : 1≤w) (wc : w≤15) (sp : 0<s) (hs : s≤2^500) :
    2^507*(ranks w (s^2)).card<s*eligible.card := by
  let k := 3*H*s
  have pos : 1<k := (by decide +kernel : 1<3*H).trans_le (Nat.le_mul_of_pos_right _ sp)
  have mass (p : ℕ) (S : Finset ℕ) (ok : ∀ q∈S,(p,q)∈ranks w (s^2)) : S.card≤k/176 := by
    rcases S.eq_empty_or_nonempty with empty|nonempty
    · simp [empty]
    obtain ⟨n,np,sub⟩ := interval wp wc sp hs ok nonempty
    have size := bt n k np pos
    have count := WeightedCrowdingEstimates.count_eq n (n+k) (by omega)
    rw [←count,Nat.cast_add,add_sub_cancel_left] at size
    have length : H≤k := (by decide +kernel : H≤3*H).trans (Nat.le_mul_of_pos_right _ sp)
    have lg : (352:ℝ)≤Real.log k := by
      apply le_trans _ (Real.log_le_log (by positivity : (0:ℝ)<2^512) (by exact_mod_cast length))
      rw [Real.log_pow]; norm_num1; linarith only [Real.log_two_gt_d9]
    have scaled := (lt_div_iff₀ ((by norm_num : (0:ℝ)<352).trans_le lg)).mp size
    have card : (S.card:ℝ)≤((Ioc n (n+k)).filter Nat.Prime).card := by exact_mod_cast card_le_card sub
    have pay : (S.card:ℝ)*176≤(k:ℝ) := by
      linarith only [scaled,card,mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (((Ioc n (n+k)).filter Nat.Prime).card) : _≤_)]
    exact (Nat.le_div_iff_mul_le (by decide)).mpr (by exact_mod_cast pay)
  have freq := count (P:=pool) (C:=k/176) (fun _ _ hm =>
    ⟨(rank_data wp wc sp hs hm).2.2.1,(rank_data wp wc sp hs hm).2.1⟩) mass
  have mult := Nat.mul_le_mul (pool_price A) (Nat.mul_div_le k 176)
  have capacity : (7500*176)*(ranks w (s^2)).card ≤ U*k := calc
    _ ≤ (7500*176)*(pool.card*(k/176)) := Nat.mul_le_mul_left _ freq
    _ = (7500*pool.card)*(176*(k/176)) := by ac_rfl
    _ ≤ _ := mult
  apply Nat.lt_of_mul_lt_mul_left (a:=7500*176)
  calc
    _ = 2^507*((7500*176)*(ranks w (s^2)).card) := by ac_rfl
    _ ≤ 2^507*(U*k) := Nat.mul_le_mul_left _ capacity
    _ = (2^507*(U*(3*H)))*s := by dsimp [k]; ac_rfl
    _ ≤ ((7500*176)*2^2025)*s := Nat.mul_le_mul_right _ (by decide +kernel)
    _ < ((7500*176)*eligible.card)*s := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (FixedRatioBandPopulationShare.eligible_size A).1 (by decide)) sp
    _ = _ := by ac_rfl

private theorem remove_one (a d : ℕ) (h : a<1*d) : a<d := by simpa only [one_mul] using h

attribute [local irreducible] ranks

/-- In the narrow band the elementary share upper bounds for budgets one
and 65,536 (= 256²) are 2⁻⁴⁹⁴ and 2⁻⁴⁸⁶, respectively. -/
theorem elementary_examples :
    2^494*(ranks 5 (1^2)).card<eligible.card ∧ 2^486*(ranks 5 (256^2)).card<eligible.card := by
  have scale (a d : ℕ) (h : 2^494*a<256*d) : 2^486*a<d := by omega
  exact ⟨remove_one _ _ (elementary (w:=5) (s:=1) (by decide) (by decide) (by decide) (by decide +kernel)),
    scale _ _ (elementary (w:=5) (s:=256) (by decide) (by decide) (by decide) (by decide +kernel))⟩

/-- With the two stated unconditional literature estimates, fewer than one
in 2^507 eligible pairs is reached at the first label and fewer than one
in 2^499 is reached within the first 65,536 labels. -/
theorem analytic_examples (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    2^507*(ranks 5 (1^2)).card<eligible.card ∧ 2^499*(ranks 5 (256^2)).card<eligible.card := by
  have scale (a d : ℕ) (h : 2^507*a<256*d) : 2^499*a<d := by omega
  exact ⟨remove_one _ _ (analytic (w:=5) (s:=1) A bt (by decide) (by decide) (by decide) (by decide +kernel)),
    scale _ _ (analytic (w:=5) (s:=256) A bt (by decide) (by decide) (by decide) (by decide +kernel))⟩

end PrimeFactors.FixedRatioBudgetFrequency
