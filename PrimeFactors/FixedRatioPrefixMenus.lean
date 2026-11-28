import PrimeFactors.FixedRatioMenuPrimeSpacing
import PrimeFactors.QuotientStripFixedRationalMirror

/-!
# Fixed 3:2 rank menus chosen from leading product bits

For each smaller prime and observed product prefix, choose a finite set of unscreened
rank offsets. At fixed smaller prime, the products whose genuine trace can appear lie
in a short interval, including labels attained by the reflected trace root. Bounding the
number of prefix cells met by this interval lets us charge all selected ranks to one
menu per smaller prime. The elementary count uses integer spacing. The sharper prime
count takes the finite Chebyshev theta table and Brun–Titchmarsh as explicit premises.
-/

namespace PrimeFactors.FixedRatioPrefixMenus
open Finset MixedPrefixSample FixedRatioBandRanks QuotientStripFixedRationalPrimeBand
open QuotientStripFixedRationalMirror QuotientStripTraceWitnesses QuotientStripAdaptiveTrace
open QuotientStripTraceWidth
open FixedRatioMenuSpacing (reached)
open FixedRatioBudgetFrequency (pool)
open FixedRatioBandPopulationShare (RangeTable)
open private PrimeFactors.QuotientStripFixedRationalMirror.nonzero_live from
  PrimeFactors.QuotientStripFixedRationalMirror
open private PrimeFactors.FixedRatioMenuPrimeSpacing.first_pool from PrimeFactors.FixedRatioMenuPrimeSpacing
open private PrimeFactors.FixedRatioMenuPrimeSpacing.all_within from PrimeFactors.FixedRatioMenuPrimeSpacing
open private PrimeFactors.FixedRatioMenuSpacing.reached_data from PrimeFactors.FixedRatioMenuSpacing
open InteriorBatchPopulation (U)
open Real
open scoped Classical
set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
attribute [local irreducible] eligible pool primes reached sample ordered

private abbrev P : ℕ := 684*2^1014
/-- Integer upper bound for the product span at a fixed smaller prime in band w. -/
def diameter (w : ℕ) : ℕ := 935713*w*2^1523

/-- Actual and reflected trace values share this slightly asymmetric envelope. -/
private theorem location {w p q : ℕ} (wc : w≤15) (pp : 0<p) (qp : 0<q)
    (label : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w) :
    3/2-radius w≤(q:ℝ)/p ∧ (q:ℝ)/p≤3/2+radius w+(radius w)^2 := by
  let K := Real.sqrt ((p*q:ℕ):ℝ)
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp qp)
  have eq : K^2=(p:ℝ)*q := by
    dsimp only [K]
    rw [Real.sq_sqrt (Nat.cast_nonneg _),Nat.cast_mul]
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp
  have qp' : 0<(q:ℝ) := by exact_mod_cast qp
  have nn : 0≤radius w := by unfold radius; positivity
  have lim : radius w≤1/2 := by
    unfold radius
    exact (div_le_div_of_nonneg_right (by exact_mod_cast wc : (w:ℝ)≤15) (by positivity)).trans (by norm_num)
  have one : 1≤3/2-radius w := by linarith
  have ord : 3/2-radius w≤3/2+radius w := by linarith
  have live := PrimeFactors.QuotientStripFixedRationalMirror.nonzero_live (by positivity : ((3*p+2*q:ℕ):ℤ)≠0) label
  obtain ⟨x,_,xp,tr,ratio⟩ := realizes_live kp one ord live
  have same : trace K 3 2 x=trace K 3 2 p := by
    rw [tr]
    unfold trace
    rw [eq]
    push_cast
    field_simp
    ring
  have envelope' := envelope nn one (div_pos qp' pp') (by
    obtain h|h := two_values kp (by decide : 0<3+2) xp pp' same
    · left
      convert ratio using 1
      rw [h,eq]; field_simp; ring
    · right
      convert ratio using 1
      rw [h,eq]; norm_num; field_simp; ring)
  exact ⟨envelope'.1,envelope'.2.trans (overshoot one)⟩

private theorem product_span {p q v w : ℕ} (wc : w≤15) (pp : 0<p) (pmax : p≤P)
    (qp : 0<q) (vp : 0<v)
    (ql : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w) (vl : ((3*p+2*v:ℕ):ℤ)∈labels (p*v) w) :
    p*q≤p*v+diameter w := by
  have pos : 0<(p:ℝ) := by exact_mod_cast pp
  have pc : (p:ℝ)≤P := by exact_mod_cast pmax
  have cap := mul_self_le_mul_self pos.le pc
  have low := (le_div_iff₀ pos).mp (location wc pp vp vl).1
  have high := (div_le_iff₀ pos).mp (location wc pp qp ql).2
  have bound : (p:ℝ)*q ≤ p*v+(2*radius w+(radius w)^2)*(p*p) := by
    linear_combination (p:ℝ)*high + (p:ℝ)*low
  have rpos : 0≤radius w := by unfold radius; positivity
  have replace := mul_le_mul_of_nonneg_left cap (show 0≤2*radius w+(radius w)^2 by positivity)
  have al : (w:ℝ)*(w:ℝ)≤15*w := mul_le_mul_of_nonneg_right (by exact_mod_cast wc) (Nat.cast_nonneg w)
  have price : (2*radius w+(radius w)^2)*(P*P)≤(diameter w:ℝ) := by
    simp only [radius,P,diameter,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    nlinarith only [al,Nat.cast_nonneg (α:=ℝ) w]
  exact_mod_cast bound.trans (add_le_add_left (replace.trans price) _)

/-- Eligible partners whose true sum actually lies in the rounded trace enclosure. -/
noncomputable def partners (w p : ℕ) := primes.filter fun q =>
  (p,q)∈eligible ∧ ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w
/-- Prefix quotients of products with such a partner. Each cell has width D. -/
noncomputable def words (w D p : ℕ) := (partners w p).image fun q => p*q/D

/-- The number of distinct prefix words at a given smaller prime is at most h+1
when h cells cover the entire possible product diameter. -/
theorem words_card {p w D h : ℕ} (wp : 1≤w) (wc : w≤15) (dp : 0<D)
    (fit : diameter w≤h*D) : (words w D p).card≤h+1 := by
  let Q := partners w p
  rcases Q.eq_empty_or_nonempty with empt|ne
  · change partners w p=∅ at empt
    simp [words,empt]
  let v := Q.min' ne
  have vm : v∈Q := min'_mem ..
  have get {q : ℕ} (m : q∈Q) : 0<q ∧ (p,q)∈eligible ∧ ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w := by
    obtain ⟨qm,rest⟩ := mem_filter.mp m
    rw [primes,mem_filter] at qm
    exact ⟨qm.2.pos,rest⟩
  have V := get vm
  have full : ∃ k : ℕ, position p v w = (k:ℤ)+1 := by
    have range := mem_Icc.mp V.2.2
    have nonneg : 0≤position p v w-1 := by
      unfold position
      omega
    exact ⟨(position p v w-1).toNat,by rw [Int.toNat_of_nonneg nonneg]; omega⟩
  obtain ⟨k,rk⟩ := full
  have fm : (p,v)∈reached w (fun _ => {k}) := by
    rw [reached,mem_filter]
    exact ⟨V.2.1,V.2.2,k,mem_singleton_self _,rk⟩
  have pm := PrimeFactors.FixedRatioMenuPrimeSpacing.first_pool wp wc fm
  rw [pool] at pm
  have info := FixedRatioBandUnconditionalIntervals.mem_segment.mp pm
  have pc : p≤P := by exact_mod_cast info.2.2.2
  let base := p*v/D
  have sub : words w D p⊆Icc base (base+h) := by
    intro z hz
    obtain ⟨q,qm,rfl⟩ := mem_image.mp hz
    have dat := get qm
    have order : v≤q := min'_le _ _ qm
    have span := product_span wc info.1.pos pc dat.1 V.1 dat.2.2 V.2.2
    have top : p*q/D≤(p*v+h*D)/D := Nat.div_le_div_right (span.trans (Nat.add_le_add_left fit _))
    rw [Nat.add_mul_div_right _ _ dp] at top
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (Nat.mul_le_mul_left _ order),top⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)

/-- The menu selected by the observed word contains the true sum's zero-based offset. -/
def selected (w D : ℕ) (L : ℕ→ℕ→Finset ℕ) (t : ℕ×ℕ) : Prop :=
  ((3*t.1+2*t.2:ℕ):ℤ)∈labels (t.1*t.2) w ∧ ∃ k∈L t.1 (t.1*t.2/D), position t.1 t.2 w=(k:ℤ)+1

/-- Eligible pairs selected by a menu depending on the smaller prime and the observed word. -/
noncomputable def adapt (w D : ℕ) (L : ℕ→ℕ→Finset ℕ) := eligible.filter (selected w D L)

private theorem reduce {w D : ℕ} (L : ℕ→ℕ→Finset ℕ) :
    adapt w D L ⊆ reached w (fun p => (words w D p).biUnion (L p)) := by
  rintro ⟨p,q⟩ hm
  rw [adapt,mem_filter] at hm
  obtain ⟨el,lab,k,km,rk⟩ := hm
  have e := el
  rw [eligible,sample,mem_filter] at e
  have qp := (mem_ordered.mp e.1).2.1
  have qm : q∈partners w p := mem_filter.mpr ⟨qp,el,lab⟩
  have word : p*q/D∈words w D p := mem_image_of_mem (fun a => p*a/D) qm
  rw [reached,mem_filter]
  exact ⟨el,lab,k,mem_biUnion.mpr ⟨_,word,km⟩,rk⟩

/-- If at most h+1 prefix cells meet the product span, a budget B per cell can
be charged as at most (h+1)B offsets at one smaller prime. -/
theorem analytic (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {L : ℕ→ℕ→Finset ℕ} {w D h B s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s) (dp : 0<D)
    (fit : diameter w≤h*D) (capacity : (h+1)*B≤s^2)
    (budget : ∀ p∈pool, ∀ t∈words w D p,(L p t).card≤B) :
    2^507*(adapt w D L).card<s*eligible.card := by
  apply (Nat.mul_le_mul_left _ (card_le_card (reduce L))).trans_lt
  apply FixedRatioMenuPrimeSpacing.analytic A bt wp wc sp
  intro p pm
  exact (card_biUnion_le_card_mul _ _ _ (budget p pm)).trans
    ((Nat.mul_le_mul_right _ (words_card wp wc dp fit)).trans capacity)

/-- A bound on the same event using only the elementary count of integer partners. -/
theorem elementary {L : ℕ→ℕ→Finset ℕ} {w D h B s : ℕ} (wp : 1≤w) (wc : w≤15)
    (sp : 0<s) (sc : s≤2^500) (dp : 0<D) (fit : diameter w≤h*D) (capacity : (h+1)*B≤s^2)
    (budget : ∀ p∈primes, ∀ t∈words w D p,(L p t).card≤B) :
    2^494*(adapt w D L).card<s*eligible.card := by
  apply (Nat.mul_le_mul_left _ (card_le_card (reduce L))).trans_lt
  apply FixedRatioMenuSpacing.elementary wp wc sp sc
  intro p pm
  exact (card_biUnion_le_card_mul _ _ _ (budget p pm)).trans
    ((Nat.mul_le_mul_right _ (words_card wp wc dp fit)).trans capacity)

/-- Observing the first `e` bits in a padded 2,048-bit representation. -/
def step (e : ℕ) : ℕ := 2^(2048-e)

private theorem step_anti {a b : ℕ} (h : a≤b) : step b≤step a :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h 2048)

private theorem two_fit {w e : ℕ} (sparse : (w≤15 ∧ e≤501) ∨ (w≤5 ∧ e≤502)) :
    diameter w≤1*step e := by
  rw [one_mul]
  rcases sparse with h|h
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 935713 h.1)).trans
      ((by decide +kernel : diameter 15 ≤ step 501).trans (step_anti h.2))
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 935713 h.1)).trans
      ((by decide +kernel : diameter 5 ≤ step 502).trans (step_anti h.2))

theorem two_words {e w : ℕ} (wp : 1≤w) (wc : w≤15)
    (precision : (w≤15 ∧ e≤501) ∨ (w≤5 ∧ e≤502)) (p : ℕ) :
    (words w (step e) p).card≤2 :=
  words_card wp wc (by unfold step; positivity) (two_fit precision)

theorem examples_512 (p : ℕ) :
    (words 5 (step 512) p).card≤573 ∧ (words 15 (step 512) p).card≤1715 := by
  exact ⟨words_card (h:=572) (by decide) (by decide) (by decide +kernel) (by decide +kernel),
    words_card (h:=1714) (by decide) (by decide) (by decide +kernel) (by decide +kernel)⟩

private abbrev H : ℕ := 2^512
private abbrev pad : ℕ := 2^496

/-- Two menus of s² ranks fit the same power-of-two bound as a single such
menu, because the single-menu constant has slack from rounding down the exponent. -/
private theorem union_frequency (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {L : ℕ→Finset ℕ} {w s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s)
    (budget : ∀ p∈pool,(L p).card≤2*s^2) : 2^507*(reached w L).card<s*eligible.card := by
  by_cases small : s≤2048
  swap
  · have sub : reached w L ⊆ FixedRatioBudgetFrequency.ranks w (2048^2) := by
      rintro ⟨p,q⟩ qm
      exact PrimeFactors.FixedRatioMenuPrimeSpacing.all_within wp wc qm
    exact (Nat.mul_le_mul_left _ (card_le_card sub)).trans_lt
      ((FixedRatioBudgetFrequency.analytic (w:=w) (s:=2048) A bt wp wc (by decide) (by decide +kernel)).trans_le
        (Nat.mul_le_mul_right _ (by omega : 2048≤s)))
  let row (p : ℕ) := primes.filter fun q => (p,q)∈reached w L
  have cover : reached w L⊆pool.biUnion (fun p => (row p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ qm
    obtain ⟨_,second,_⟩ := PrimeFactors.FixedRatioMenuSpacing.reached_data wp wc qm
    exact mem_biUnion.mpr ⟨p,PrimeFactors.FixedRatioMenuPrimeSpacing.first_pool wp wc qm,
      mem_image_of_mem _ (mem_filter.mpr ⟨second,qm⟩ : q∈row p)⟩
  have price (p : ℕ) (pm : p∈pool) : (row p).card≤9*H*s/340 := by
    have bound := FixedRatioMenuPrimeSpacing.prime_spacing bt (t:=√(3*(p:ℝ)/2)) (L p) (row p) (by
      intro q qm
      have data := PrimeFactors.FixedRatioMenuSpacing.reached_data wp wc (mem_filter.mp qm).2
      have pr := data.2.1
      rw [primes,mem_filter] at pr
      exact ⟨pr.2,data.2.2⟩)
    have lim : ((L p).card:ℝ)≤2*(s:ℝ)^2 := by exact_mod_cast budget p pm
    have root : √((L p).card:ℝ)≤√2*s := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,lim.trans_eq ?_⟩
      rw [mul_pow,Real.sq_sqrt (by norm_num : 0≤(2:ℝ))]
    have lead := mul_le_mul_of_nonneg_left root (show (0:ℝ)≤2*√2*H by positivity)
    have coeff : 2*√2*(H:ℝ)*(√2*s)=4*H*s := by
      linear_combination 2*(H:ℝ)*s*(Real.sq_sqrt (by norm_num : 0≤(2:ℝ)))
    rw [coeff] at lead
    have scaled : 8*(1+(pad:ℝ))*s≤H :=
      (mul_le_mul_of_nonneg_left (show (s:ℝ)≤2048 by exact_mod_cast small) (by positivity)).trans (by norm_num [pad,H])
    have slack := mul_le_mul_of_nonneg_right scaled (Nat.cast_nonneg s : (0:ℝ)≤s)
    have paid : 340*((row p).card:ℝ)≤9*(H:ℝ)*s := by
      have cost := add_le_add lead (mul_le_mul_of_nonneg_left lim (by positivity : (0:ℝ)≤2*(1+pad)))
      change 170*((row p).card:ℝ) ≤ 2*√2*(H:ℝ)*√((L p).card:ℝ)+2*(1+(pad:ℝ))*(L p).card at bound
      linear_combination 2*bound + 2*cost + slack
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [Nat.mul_comm]
    exact_mod_cast paid
  have mass := (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ fun p pm => card_image_le.trans (price p pm))
  have cap : 7500*340*(reached w L).card ≤ U*(9*H*s) := calc
    _ ≤ (7500*340)*(pool.card*(9*H*s/340)) := Nat.mul_le_mul_left _ mass
    _ = (7500*pool.card)*(340*(9*H*s/340)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (FixedRatioBudgetFrequency.pool_price A) (Nat.mul_div_le _ _)
  apply Nat.lt_of_mul_lt_mul_left (a:=7500*340)
  calc
    _ = 2^507*((7500*340)*(reached w L).card) := by ac_rfl
    _ ≤ 2^507*(U*(9*H*s)) := Nat.mul_le_mul_left _ cap
    _ = (2^507*(U*(9*H)))*s := by ac_rfl
    _ ≤ ((7500*340)*2^2025)*s := Nat.mul_le_mul_right _ (by decide +kernel)
    _ < ((7500*340)*eligible.card)*s := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (FixedRatioBandPopulationShare.eligible_size A).1 (by decide)) sp
    _ = _ := by ac_rfl

/-- At most 501 leading bits, or 502 for widths up to 5, preserve the dyadic
success upper bound for a single menu. The two menus may be chosen independently. -/
theorem two_word_analytic (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {L : ℕ→ℕ→Finset ℕ} {e w s : ℕ} (wp : 1≤w) (wc : w≤15) (sp : 0<s)
    (precision : (w≤15 ∧ e≤501) ∨ (w≤5 ∧ e≤502))
    (budget : ∀ p∈pool, ∀ t∈words w (step e) p,(L p t).card≤s^2) :
    2^507*(adapt w (step e) L).card < s*eligible.card := by
  apply (Nat.mul_le_mul_left _ (card_le_card (reduce L))).trans_lt
  apply union_frequency A bt wp wc sp
  intro p pm
  exact (card_biUnion_le_card_mul _ _ _ (budget p pm)).trans
    (Nat.mul_le_mul_right _ (two_words wp wc precision p))

end PrimeFactors.FixedRatioPrefixMenus
