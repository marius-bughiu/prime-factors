import PrimeFactors.FixedRatioEdgeDecodeFrequency
import PrimeFactors.FixedRatioBandPopulationShare
import PrimeFactors.MeanSquarePrimePartners

/-!
# Correct decodes among prime products in the public edge window

The denominator here contains exactly the eligible ordered prime pairs whose product
meets both public cutoffs. For smaller primes between 11U/16 and 13U/16, take
partner intervals just above the lower product cutoff divided by the smaller prime.
Every pair counted this way is in the denominator.

Cully-Hugill and Dudek, Theorem 1, bound the integral of the squared short-interval
error in the Chebyshev theta function under RH. Their estimate applies for X ≥ 10^8
and 0 < η ≤ 10^(-8). This proof uses X = U = 2^1024 and η = 2^(-525). Distinct
smaller primes have disjoint unit intervals around their reciprocal centers, so
the integral bounds how many of them can have few partners. The independent
macroscopic count of smaller primes uses the finite Table 14 input from
Broadbent, Kadiri, Lumley, Ng and Wilk. Both estimates are explicit premises.
The same population and fraction bounds follow from any proof that the integral
is below 2^1999. This threshold is 2^(-23) times η²U³.

<https://arxiv.org/pdf/2206.00433#page=2>
<https://arxiv.org/pdf/2002.11068v2#page=31>
-/

namespace PrimeFactors.FixedRatioEdgeDenominator
open Finset MeasureTheory MixedPrefixSample FixedRatioPublicEdge
open scoped Classical
open MeanSquarePrimePartners (mass window)
open FixedRatioBandPopulationShare (RangeTable)
open FixedRatioBandUnconditionalIntervals (segment mem_segment)
open private PrimeFactors.FixedRatioBandPopulationShare.cells from PrimeFactors.FixedRatioBandPopulationShare

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

private abbrev H : ℕ := 2^499
private noncomputable abbrev η : ℝ := 1/2^525
private noncomputable def K : ℝ := (U:ℝ)^2/(lower+delta)
private noncomputable def center (p : ℕ) := K/(p:ℝ)
private noncomputable def slab (p : ℕ) := Set.Ico (center p) (center p+1)
/-- Prime anchors in the half-open interval (11U/16, 13U/16]. -/
noncomputable def anchors := segment (704*2^1014:ℕ) (832*2^1014:ℕ)
/-- Prime partners above the lower product cutoff divided by p, within 2^499+1. -/
noncomputable def partners (p : ℕ) := window (center p) (center p+H+1)
/-- Anchors with fewer than 2^489 partners in the chosen interval. -/
noncomputable def poor := anchors.filter (fun p => (partners p).card < 2^489)
/-- Squared difference between the theta mass and the length of the relative interval. -/
noncomputable def errorSq (t : ℝ) := (mass t (t+η*t)-η*t)^2
/-- Theorem 1 of Cully-Hugill and Dudek, under RH, at X=2^1024 and eta=2^-525. -/
def Estimate : Prop := IntegrableOn errorSq (Set.Icc 1 (U:ℝ)) ∧
  (∫ t in Set.Icc 1 (U:ℝ), errorSq t) < 202*η*(U:ℝ)^2*(Real.log U)^2

/-- A sufficient finite mean-square bound at the same integration range and relative width. -/
def FiniteEstimate : Prop := IntegrableOn errorSq (Set.Icc 1 (U:ℝ)) ∧
  (∫ t in Set.Icc 1 (U:ℝ), errorSq t) < 2^1999

attribute [local irreducible] eligible sample primes ordered anchors partners poor window mass errorSq

private theorem anchor_bounds {p : ℕ} (pm : p∈anchors) :
    p.Prime ∧ 11*(U:ℝ)/16 ≤ p ∧ (p:ℝ) ≤ 13*(U:ℝ)/16 := by
  rw [anchors] at pm
  obtain ⟨pr,_,lo,hi⟩ := mem_segment.mp pm
  exact ⟨pr,(by norm_num [U] : 11*(U:ℝ)/16=(704*2^1014:ℕ)).trans_le lo.le,
    hi.trans_eq (by norm_num [U])⟩

/-- These inequalities keep the partner interval inside the factor range and both product cutoffs. -/
private theorem partner_interval_bounds {p : ℕ} (pm : p∈anchors) :
    4*(U:ℝ)/5 ≤ center p ∧ center p+H+1<U ∧ (p:ℝ)<center p ∧
    lower*(K+p*((H:ℝ)+1))<(U:ℝ)^2 := by
  obtain ⟨pr,low,top⟩ := anchor_bounds pm
  have pos : 0<(p:ℝ) := by exact_mod_cast pr.pos
  have b0 : 4*(U:ℝ)/5*(13*(U:ℝ)/16)≤K := by norm_num [K,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have b1 : K<((U:ℝ)-(H+1))*(11*(U:ℝ)/16) := by norm_num [K,U,H,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have b2 : (13*(U:ℝ)/16)^2<K := by norm_num [K,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have b3 : lower*(K+13*(U:ℝ)/16*((H:ℝ)+1))<(U:ℝ)^2 := by norm_num [K,U,H,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have left := (le_div_iff₀ pos).mpr ((mul_le_mul_of_nonneg_left top (by positivity)).trans b0)
  have right := (div_lt_iff₀ pos).mpr (b1.trans_le (mul_le_mul_of_nonneg_left low
    (by norm_num [U,H] : 0≤(U:ℝ)-(H+1))))
  refine ⟨left,?_,(lt_div_iff₀ pos).mpr ?_,?_⟩
  · change K/(p:ℝ)+H+1<U
    linarith only [right]
  · rw [←sq]
    exact (pow_le_pow_left₀ pos.le top 2).trans_lt b2
  · exact (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right top (by positivity)) K)
      (by norm_num [lower,QuotientStripFixedRationalPrimeBand.radius] : 0≤lower)).trans_lt b3

/-- The reciprocal centers of distinct anchors are at least one apart since p·q ≤ K. -/
private theorem separation {p q : ℕ} (hp : p∈anchors) (hq : q∈anchors) (pq : p<q) :
    center q+1≤center p := by
  have pp : 0<(p:ℝ) := by exact_mod_cast (anchor_bounds hp).1.pos
  have qp : 0<(q:ℝ) := by exact_mod_cast (anchor_bounds hq).1.pos
  have products := mul_le_mul (anchor_bounds hp).2.2 (anchor_bounds hq).2.2 qp.le (by positivity)
  have pcap : (p:ℝ)*q≤K := products.trans (by norm_num [K,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius])
  have sep : 1≤(q:ℝ)-(p:ℝ) := by
    have h : (p:ℝ)+1≤q := by exact_mod_cast pq
    linarith
  have kp : 0≤K := by norm_num [K,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have room := mul_le_mul_of_nonneg_left sep kp
  change K/q+1≤K/p
  have plus : K/q+1=(K+q)/q := by field_simp
  rw [plus]
  apply (div_le_div_iff₀ qp pp).mpr
  nlinarith only [room,pcap]

private theorem slab_bounds {p : ℕ} (pm : p∈anchors) {t : ℝ} (tm : t∈slab p) :
    4*(U:ℝ)/5≤t ∧ t≤U := by
  obtain ⟨lower,upper,_⟩ := partner_interval_bounds pm
  exact ⟨lower.trans tm.1,by have h := tm.2; change t<center p+1 at h; linarith only [h,upper,Nat.cast_nonneg (α:=ℝ) H]⟩

private theorem log_cap {q : ℕ} (top : q≤2*U) (pos : 0<q) : Real.log q≤711 := by
  have log := Real.log_le_log (by exact_mod_cast pos : (0:ℝ)<q)
    (by exact_mod_cast top : (q:ℝ)≤(2:ℝ)^1025)
  rw [Real.log_pow] at log
  norm_num1 at log
  linarith only [log,Real.log_two_lt_d9]

/-- A deficient prime count forces a large squared error at each point of the unit interval. -/
private theorem large_error {p : ℕ} (hp : p∈poor) {t : ℝ} (ht : t∈slab p) :
    (2:ℝ)^990 ≤ errorSq t := by
  obtain ⟨member,small⟩ := mem_filter.mp (by simpa only [poor] using hp)
  obtain ⟨tl,tu⟩ := slab_bounds member ht
  have scale : η*(U:ℝ)=H := by norm_num [η,U,H]
  have incl : window t (t+η*t) ⊆ partners p := by
    intro q hq
    rw [partners,window]
    obtain ⟨bounds,prime,lo,hi⟩ := mem_filter.mp (by simpa only [window] using hq)
    have upper := mul_le_mul_of_nonneg_left tu (by positivity : 0≤η)
    rw [scale] at upper
    exact mem_filter.mpr ⟨bounds,prime,lt_of_le_of_lt ht.1 lo,hi.trans (by linarith only [ht.2,upper])⟩
  have weight : mass t (t+η*t) ≤ ((window t (t+η*t)).card:ℝ)*711 := by
    rw [mass]
    calc
      _ ≤ ∑ _q∈window t (t+η*t), (711:ℝ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hq,prime,_⟩ := mem_filter.mp (by simpa only [window] using hq)
        exact log_cap (mem_Icc.mp hq).2 prime.pos
      _ = _ := by simp
  have size : ((window t (t+η*t)).card:ℝ) < (2:ℝ)^489 := by
    exact_mod_cast (card_le_card incl).trans_lt small
  have floor := mul_le_mul_of_nonneg_left tl (by positivity : 0≤η)
  have lower : (2:ℝ)^495 ≤ η*t-mass t (t+η*t) := by
    calc _ ≤ η*(4*(U:ℝ)/5) - (2:ℝ)^489*711 := by norm_num [η,U]
         _ ≤ _ := sub_le_sub floor (weight.trans (mul_le_mul_of_nonneg_right size.le (by norm_num)))
  have sq := pow_le_pow_left₀ (by positivity) lower 2
  unfold errorSq
  nlinarith only [sq]

/-- Each poor anchor contributes at least 2^990 on its disjoint unit interval. -/
theorem poor_cost (int : IntegrableOn errorSq (Set.Icc 1 (U:ℝ))) :
    (poor.card:ℝ)*2^990 ≤ ∫ t in Set.Icc 1 (U:ℝ), errorSq t := by
  let domain := Set.Icc (1:ℝ) (U:ℝ)
  have subset (p) (hp : p∈poor) : slab p ⊆ domain := by
    intro t ht
    obtain ⟨lo,hi⟩ := slab_bounds (Finset.mem_filter.mp (by simpa only [poor] using hp)).1 ht
    exact ⟨le_trans (by norm_num [U]) lo,hi⟩
  have disj : Set.Pairwise (poor : Set ℕ) (fun p q => Disjoint (slab p) (slab q)) := by
    intro p pm q qm neq
    apply Set.disjoint_left.mpr
    intro t hp hq
    obtain ⟨pl,ph⟩ := hp
    obtain ⟨ql,qh⟩ := hq
    have pa := (mem_filter.mp (by simpa only [poor] using pm)).1
    have qa := (mem_filter.mp (by simpa only [poor] using qm)).1
    rcases lt_or_gt_of_ne neq with lt|gt
    · linarith only [separation pa qa lt,pl,qh]
    · linarith only [separation qa pa gt,ql,ph]
  have integrate (p) (hp : p∈poor) : IntegrableOn errorSq (slab p) := int.mono_set (subset p hp)
  have one (p) (hp : p∈poor) : (2:ℝ)^990 ≤ ∫ t in slab p, errorSq t := by
    have h := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ico
      (by simp [Real.volume_Ico]) (fun t ht => large_error hp (show t ∈ slab p from ht)) (integrate p hp)
    simpa [Real.volume_real_Ico] using h
  have into : (⋃ p ∈ poor, slab p) ⊆ domain := Set.iUnion₂_subset subset
  calc
    _ = ∑ _p ∈ poor, (2:ℝ)^990 := by simp
    _ ≤ ∑ p ∈ poor, ∫ t in slab p, errorSq t := Finset.sum_le_sum (fun p hp => one p hp)
    _ = ∫ t in ⋃ p ∈ poor, slab p, errorSq t := (integral_finset_biUnion poor
        (fun _ _ => measurableSet_Ico) disj integrate).symm
    _ ≤ _ := setIntegral_mono_set int (ae_of_all _ (fun t => by unfold errorSq; exact sq_nonneg _)) into.eventuallyLE

private theorem chd_bound : 202*η*(U:ℝ)^2*(Real.log U)^2 < (2:ℝ)^1550 := by
  have L : Real.log (U:ℝ) ≤ 711 := log_cap (q:=U) (by omega) (by norm_num [U])
  have Lsq := pow_le_pow_left₀ (Real.log_nonneg (by norm_num [U])) L 2
  exact (mul_le_mul_of_nonneg_left Lsq (by positivity : 0≤202*η*(U:ℝ)^2)).trans_lt
    (by norm_num [η,U])

/-- Cully-Hugill and Dudek’s bound implies the weaker finite premise. -/
theorem finite_of_estimate (est : Estimate) : FiniteEstimate :=
  ⟨est.1, est.2.trans (chd_bound.trans (by norm_num))⟩

private theorem exceptions_below {k : ℕ} (int : IntegrableOn errorSq (Set.Icc 1 (U:ℝ)))
    (upper : (∫ t in Set.Icc 1 (U:ℝ), errorSq t) < (k:ℝ)*2^990) : poor.card < k := by
  have count := (mul_lt_mul_right (by positivity : (0:ℝ)<2^990)).mp ((poor_cost int).trans_lt upper)
  exact_mod_cast count

/-- The published RH estimate limits the number of poor anchors to fewer than 2^560. -/
theorem exceptional_count (estimate : Estimate) : poor.card < 2^560 :=
  exceptions_below estimate.1 ((estimate.2.trans chd_bound).trans_le (by norm_num))

/-- An integral below 2^1999 leaves fewer than 2^1009 poor anchors. -/
theorem exceptional_count_of_finite (est : FiniteEstimate) : poor.card < 2^1009 :=
  exceptions_below est.1 (est.2.trans_le (by norm_num))

/-- All eligible ordered pairs satisfying both product-only cutoffs, including the lower edge. -/
noncomputable def inputs := eligible.filter fun t =>
  Edge (t.1*t.2) ∧ lower*((t.1:ℝ)*t.2)<(U:ℝ)^2

private theorem member {p q : ℕ} (hp : p∈anchors) (hq : q∈partners p) : (p,q)∈inputs := by
  rw [partners,window] at hq
  obtain ⟨_,pr,lo,hi⟩ := mem_filter.mp hq
  obtain ⟨_,limit,incr,upper⟩ := partner_interval_bounds hp
  obtain ⟨pp,pl,_⟩ := anchor_bounds hp
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have pq : p<q := by exact_mod_cast incr.trans lo
  have qu : q<U := by exact_mod_cast hi.trans_lt limit
  have pmin : X≤p := by exact_mod_cast (show (X:ℝ)≤11*(U:ℝ)/16 by norm_num [X,U]).trans pl
  have ep : 0<lower+delta := by norm_num [lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have positive : 0≤lower := by norm_num [lower,QuotientStripFixedRationalPrimeBand.radius]
  have pqlo : K < (p:ℝ)*q := by
    have z := (div_lt_iff₀ pp').mp lo
    simpa only [mul_comm] using z
  have pqhi : (p:ℝ)*q ≤ K+p*((H:ℝ)+1) := by
    have le := mul_le_mul_of_nonneg_left hi pp'.le
    have identity : (p:ℝ)*center p=K := mul_div_cancel₀ K pp'.ne'
    linarith only [le,identity]
  have full : 2*X^2≤p*q := by
    exact_mod_cast (show (2:ℝ)*X^2≤K by norm_num [X,K,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]).trans pqlo.le
  have qm : q<2*X := qu
  have ppr : p∈primes := by
    rw [primes,mem_filter]
    exact ⟨mem_Ico.mpr ⟨pmin,pq.trans qm⟩,pp⟩
  have qpr : q∈primes := by
    rw [primes,mem_filter]
    exact ⟨mem_Ico.mpr ⟨pmin.trans pq.le,qm⟩,pr⟩
  apply mem_filter.mpr
  refine ⟨?_,?_,(mul_le_mul_of_nonneg_left pqhi positive).trans_lt upper⟩
  · rw [eligible,sample,mem_filter]
    exact ⟨mem_ordered.mpr ⟨ppr,qpr,pq.ne,full,trivial⟩,pq⟩
  · have value := (div_le_iff₀ ep).mp pqlo.le
    change (U:ℝ)^2≤(lower+delta)*((p*q:ℕ):ℝ)
    rw [Nat.cast_mul,mul_comm (lower+delta)]
    exact value

/-- Admitted pairs whose smaller prime is between 11U/16 and 13U/16, inclusively. -/
noncomputable def anchorInputs := inputs.filter fun t => 11*U≤16*t.1 ∧ 16*t.1≤13*U

/-- Throughout the anchor interval, the true sum exceeds the public base
2U + floor(3pq/U) by at least U/560. The upper product cutoff alone provides
the required distance of q below U. -/
theorem offset_of_anchor {p q : ℕ} (hm : (p,q)∈anchorInputs) :
    U+560*(2*U+3*(p*q)/U) ≤ 560*(3*p+2*q) := by
  obtain ⟨inc,lo,_⟩ := mem_filter.mp hm
  obtain ⟨_,_,upper⟩ := mem_filter.mp inc
  have pmin : 11*(U:ℝ)/16 ≤ p := by
    have h : 11*(U:ℝ)≤16*(p:ℝ) := by exact_mod_cast lo
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa only [mul_comm (p:ℝ) 16] using h)
  have qmax : (q:ℝ) < 34*(U:ℝ)/35 := by
    apply lt_of_not_ge
    intro hq
    have prod := mul_le_mul pmin hq (by positivity : (0:ℝ)≤34*(U:ℝ)/35) (Nat.cast_nonneg p)
    have room : (U:ℝ)^2 < lower*((11*(U:ℝ)/16)*(34*(U:ℝ)/35)) := by
      norm_num [U,lower,QuotientStripFixedRationalPrimeBand.radius]
    have more := mul_le_mul_of_nonneg_left prod
      (by norm_num [lower,QuotientStripFixedRationalPrimeBand.radius] : 0≤lower)
    exact (not_lt_of_ge (room.trans_le more).le) upper
  have pl : 11*(U:ℤ)≤16*(p:ℤ) := by exact_mod_cast lo
  have qu : 35*(q:ℤ) ≤ 34*(U:ℤ) := by
    exact_mod_cast (show 35*(q:ℝ)≤34*(U:ℝ) by simpa only [mul_comm (q:ℝ) 35] using ((lt_div_iff₀ (by norm_num : (0:ℝ)<35)).mp qmax).le)
  have low : (U:ℤ)≤16*(3*(p:ℤ)-2*U) := by omega
  have high : (U:ℤ)≤35*((U:ℤ)-q) := by omega
  have product := mul_le_mul low high (Int.natCast_nonneg U) ((Int.natCast_nonneg U).trans low)
  let f := 3*(p*q)/U
  have div : (f:ℤ)*(U:ℤ)≤3*((p:ℤ)*q) := by exact_mod_cast Nat.div_mul_le_self (3*(p*q)) U
  have total : ((U:ℤ)+560*(2*U+(f:ℤ)))*U ≤ (560*(3*(p:ℤ)+2*q))*U := by
    nlinarith only [product,div]
  exact_mod_cast (mul_le_mul_right (by norm_num [U] : (0:ℤ)<U)).mp total

private theorem member_anchor {p q : ℕ} (hp : p∈anchors) (hq : q∈partners p) :
    (p,q)∈anchorInputs := by
  obtain ⟨_,lo,hi⟩ := anchor_bounds hp
  have lo' : 11*(U:ℝ)≤16*(p:ℝ) := by
    simpa only [mul_comm (p:ℝ) 16] using (div_le_iff₀ (by norm_num : (0:ℝ)<16)).mp lo
  have hi' : 16*(p:ℝ)≤13*(U:ℝ) := by
    simpa only [mul_comm (p:ℝ) 16] using (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mp hi
  exact mem_filter.mpr ⟨member hp hq,by exact_mod_cast lo',by exact_mod_cast hi'⟩

private noncomputable def good := anchors \ poor
private noncomputable def rows := good.sigma partners
attribute [local irreducible] inputs good rows

/-- Table 14 leaves more than 2^1011 good anchors after discarding all exceptions.
Each good anchor supplies at least 2^489 different partners. -/
theorem anchor_population_of_finite (est : FiniteEstimate) (A : RangeTable) : 2^1500 < anchorInputs.card := by
  have base := (PrimeFactors.FixedRatioBandPopulationShare.cells A (i:=704) (j:=832) (by decide) (by decide) (by decide)).1
  have anchor_count : (832-704)*2^1014/711≤anchors.card := by rw [anchors]; exact base
  have extra : 2^1011+2^1009≤(832-704)*2^1014/711 := by decide +kernel
  have exc := exceptional_count_of_finite est
  have enough : 2^1011<good.card := by
    rw [good]
    have le := card_le_card_sdiff_add_card (s:=anchors) (t:=poor)
    clear base
    omega
  have many (p : ℕ) (pm : p∈good) : 2^489≤(partners p).card := by
    rw [good] at pm
    obtain ⟨inside,out⟩ := mem_sdiff.mp pm
    apply Nat.le_of_not_lt
    intro sm
    exact out (by rw [poor]; exact mem_filter.mpr ⟨inside,sm⟩)
  have size : 2^1500<rows.card := calc
    _ = 2^1011*2^489 := by decide +kernel
    _ < good.card*2^489 := Nat.mul_lt_mul_of_pos_right enough (by decide +kernel)
    _ = ∑ _p∈good,2^489 := by simp
    _ ≤ ∑ p∈good,(partners p).card := sum_le_sum many
    _ = rows.card := by rw [rows,card_sigma]
  have into : rows.card ≤ anchorInputs.card := by
    apply card_le_card_of_injOn (s:=rows) (fun z => (z.1,z.2))
    · intro z zm
      rw [rows,mem_sigma] at zm
      rw [good] at zm
      exact member_anchor (mem_sdiff.mp zm.1).1 zm.2
    · rintro ⟨p,q⟩ _ ⟨p',q'⟩ _ eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
  exact size.trans_le into

/-- The published estimate supplies the same anchor population. -/
theorem anchor_population (est : Estimate) (A : RangeTable) : 2^1500 < anchorInputs.card :=
  anchor_population_of_finite (finite_of_estimate est) A

/-- More than 2^1500 admitted prime pairs face a gap of at least U/560 labels. -/
theorem offset_population_of_finite (est : FiniteEstimate) (A : RangeTable) :
    2^1500 < (inputs.filter fun t =>
      U+560*(2*U+3*(t.1*t.2)/U) ≤ 560*(3*t.1+2*t.2)).card := by
  apply (anchor_population_of_finite est A).trans_le
  apply card_le_card
  rintro ⟨p,q⟩ hm
  exact mem_filter.mpr ⟨(mem_filter.mp hm).1,offset_of_anchor hm⟩

theorem offset_population (est : Estimate) (A : RangeTable) :
    2^1500 < (inputs.filter fun t =>
      U+560*(2*U+3*(t.1*t.2)/U) ≤ 560*(3*t.1+2*t.2)).card :=
  offset_population_of_finite (finite_of_estimate est) A

/-- The counted anchor pairs also give a lower bound on the entire two-cutoff window. -/
theorem population_of_finite (est : FiniteEstimate) (A : RangeTable) : 2^1500 < inputs.card :=
  (anchor_population_of_finite est A).trans_le (card_le_card (filter_subset ..))

theorem population (est : Estimate) (A : RangeTable) : 2^1500 < inputs.card :=
  population_of_finite (finite_of_estimate est) A

/-- Among the ordered pairs meeting both public cutoffs, fewer than one in 2^507
decode correctly. This includes any correct output whose label falls outside the row. -/
theorem conditional_fraction_of_finite (est : FiniteEstimate) (A : RangeTable) :
    2^507*decoded.card < inputs.card :=
  ((Nat.mul_le_mul_left _ decoded_cap).trans
    (by decide +kernel : 2^507*((19*2^493)*(21*2^491))≤2^1500)).trans_lt (population_of_finite est A)

theorem conditional_fraction (est : Estimate) (A : RangeTable) :
    2^507*decoded.card < inputs.card :=
  conditional_fraction_of_finite (finite_of_estimate est) A

end PrimeFactors.FixedRatioEdgeDenominator
