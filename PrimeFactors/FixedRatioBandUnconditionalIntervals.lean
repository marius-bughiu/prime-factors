import PrimeFactors.QuotientStripFixedRationalPrimeBand

/-!
# Unconditional literature estimates for two fixed 3:2 bands

Broadbent, Kadiri, Lumley, Ng and Wilk, *Sharper bounds for the Chebyshev
function θ(x)*, Theorem 1, Table 14, row log X₀ = 700 (arXiv:2002.11068v2,
p. 31), give the two endpoint inequalities below without RH. Lean takes
their evaluations at the indicated finite collection of endpoints as its
sole analytic premise. [Table 14](https://arxiv.org/pdf/2002.11068v2#page=31)
-/

namespace PrimeFactors.FixedRatioBandUnconditionalIntervals
open Finset QuotientStripFixedRationalPrimeBand
open InteriorBatchPopulation (U)
open MixedPrefixSample (X eligible primes)
open private anchor_mem anchor_real sum_partners mem_partners from PrimeFactors.QuotientStripFixedRationalPrimeBand
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes anchors

private abbrev leftAnchor : ℕ := 19*(U/32)
private abbrev rightAnchor : ℕ := 5*(U/8)
private noncomputable abbrev rad (e : ℕ) : ℝ := 1/2^e
noncomputable def left (p e : ℕ) : ℝ := (p:ℝ)*(3/2-rad e)
noncomputable def right (p e : ℕ) : ℝ := (p:ℝ)*(3/2+rad e)

private noncomputable abbrev m : ℝ := 19765/10^16
private noncomputable abbrev M : ℝ := 19764/10^16
private noncomputable abbrev eps : ℝ := 2/10^12

/-- Exactly the endpoints needed for the two anchor counts and partner counts. -/
def Endpoint (x : ℝ) : Prop := x=leftAnchor ∨ x=rightAnchor ∨
  ∃ p∈anchors, ∃ e : ℕ, (e=33 ∨ e=38) ∧ (x=left p e ∨ x=right p e)

private noncomputable def below (x : ℝ) : Finset ℕ := (Icc 0 U).filter fun q : ℕ => q.Prime ∧ (q:ℝ)≤x
/-- The ordinary θ(x) at x≤U, with the upper endpoint included. -/
noncomputable def theta (x : ℝ) : ℝ := ∑ q∈below x, Real.log q
/-- Table 14's asymmetric margins at a single real endpoint. -/
def Table14At (x : ℝ) : Prop := (1-m)*x < theta x ∧ theta x < (1+M)*x

/-- The finite list of estimates used for the incidence lower bounds. -/
def Table14 : Prop := ∀ x : ℝ, Endpoint x → Table14At x

private theorem range_bound {p e : ℕ} (pm : p∈anchors) (exp : e=33 ∨ e=38) :
    7*((2:ℝ)^1024/8)≤left p e ∧ left p e≤right p e ∧ right p e<(2:ℝ)^1024 := by
  obtain ⟨pl,ph⟩ := anchor_real pm
  rcases exp with rfl|rfl <;> unfold left right <;> dsimp only [rad] <;>
    refine ⟨?_,?_,?_⟩ <;> linarith only [pl,ph]

theorem endpoint_range {x : ℝ} (hx : Endpoint x) : (2:ℝ)^1023≤x ∧ x≤(2:ℝ)^1024 := by
  rcases hx with rfl|rfl|⟨p,pm,e,he,same⟩
  · norm_num [U]
  · norm_num [U]
  · obtain ⟨lo,ord,hi⟩ := range_bound pm he
    have l : (2:ℝ)^1023≤left p e := (by norm_num : (2:ℝ)^1023≤7*(2^1024/8)).trans lo
    rcases same with rfl|rfl
    · exact ⟨l,ord.trans hi.le⟩
    · exact ⟨l.trans ord,hi.le⟩

/-- A uniform published bound specializes to the finitely many required instances. -/
theorem table14_of_range (h : ∀ x : ℝ, (2:ℝ)^1023≤x → x≤(2:ℝ)^1024 → Table14At x) :
    Table14 := fun x hx => h x (endpoint_range hx).1 (endpoint_range hx).2

/-- All endpoints meet the published threshold and the cap in the θ sum. -/
theorem endpoint_scope {x : ℝ} (hx : Endpoint x) : 700<Real.log x ∧ x≤(U:ℝ) := by
  have range := endpoint_range hx
  have log := Real.log_le_log (by positivity) range.1
  rw [Real.log_pow] at log
  norm_num1 at log
  exact ⟨by linarith only [log,Real.log_two_gt_d9],by exact_mod_cast range.2⟩

/-- The primes in (x,y] with the finite summation cap U. -/
noncomputable def segment (x y : ℝ) := below y \ below x

theorem mem_segment {x y : ℝ} {q : ℕ} :
    q∈segment x y ↔ q.Prime ∧ q≤U ∧ x<(q:ℝ) ∧ (q:ℝ)≤y := by
  constructor
  · intro qm
    obtain ⟨ym,xm⟩ := mem_sdiff.mp qm
    obtain ⟨cap,pr,hi⟩ := mem_filter.mp ym
    exact ⟨pr,(mem_Icc.mp cap).2,lt_of_not_ge (fun h => xm (mem_filter.mpr ⟨cap,pr,h⟩)),hi⟩
  · rintro ⟨pr,cap,lo,hi⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,cap⟩,pr,hi⟩,
      fun qm => (not_le_of_gt lo) (mem_filter.mp qm).2.2⟩

theorem segment_spec {x y : ℝ} {q : ℕ} (qm : q∈segment x y) :
    q.Prime ∧ x<q ∧ (q:ℝ)≤y := ⟨(mem_segment.mp qm).1,(mem_segment.mp qm).2.2⟩

theorem sum_segment {x y : ℝ} (ord : x≤y) :
    (∑ q∈segment x y, Real.log q)+theta x=theta y := by
  apply sum_sdiff
  intro q qm
  obtain ⟨cm,pr,low⟩ := mem_filter.mp qm
  exact mem_filter.mpr ⟨cm,pr,low.trans ord⟩

/-- Subtract θ at two endpoints and charge each prime at most log U < 710. -/
theorem interval_count_of_bounds {x y : ℝ} (xp : 0<x) (ord : x≤y) (yl : y≤(U:ℝ))
    (xl : Table14At x) (yh : Table14At y) :
    (1-2/10^12)*y-(1+2/10^12)*x < ((segment x y).card:ℝ)*710 := by
  have identity := sum_segment ord
  have cap : Real.log (U:ℝ)≤710 := by
    simp only [U,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [Real.log_two_lt_d9]
  have total : (∑ q∈segment x y,Real.log q) ≤ ((segment x y).card:ℝ)*710 := calc
    _ ≤ ∑ _q∈segment x y,(710:ℝ) := sum_le_sum fun q qm =>
      (Real.log_le_log (by exact_mod_cast (segment_spec qm).1.pos)
        ((segment_spec qm).2.2.trans yl)).trans cap
    _ = _ := by simp
  have upper := xl.2
  have lower := yh.1
  dsimp only [m,M] at upper lower
  linarith only [xp,ord,upper,lower,identity,total]

private theorem interval_count (A : Table14) {x y : ℝ} (xl : Endpoint x) (yh : Endpoint y)
    (ord : x≤y) : (1-eps)*y-(1+eps)*x < ((segment x y).card:ℝ)*710 :=
  interval_count_of_bounds ((by positivity : (0:ℝ)<2^1023).trans_le (endpoint_range xl).1)
    ord (endpoint_scope yh).2 (A x xl) (A y yh)

/-- The larger public prime interval contains more than 2^1009 anchors. -/
theorem anchor_supply (A : Table14) : 2^1009<anchors.card := by
  have h := interval_count A (x:=(leftAnchor:ℝ)) (y:=(rightAnchor:ℝ))
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (by norm_num [U])
  have sub : segment leftAnchor rightAnchor⊆anchors := by
    intro q qm
    obtain ⟨pr,lo,hi⟩ := segment_spec qm
    rw [anchors,InteriorBatchPopulation.firstPrimes,mem_filter]
    exact ⟨mem_Icc.mpr ⟨by exact_mod_cast lo.le,by exact_mod_cast hi⟩,pr⟩
  have inc : ((segment leftAnchor rightAnchor).card:ℝ)≤anchors.card := by exact_mod_cast card_le_card sub
  have numerical : (2:ℝ)^1009*710 ≤ (1-eps)*rightAnchor-(1+eps)*leftAnchor := by norm_num [U,eps]
  exact_mod_cast (lt_of_mul_lt_mul_right (numerical.trans_lt (h.trans_le
    (mul_le_mul_of_nonneg_right inc (by norm_num)))) (by norm_num : (0:ℝ)≤710))

private theorem radius_eq {e : ℕ} (he : e=33 ∨ e=38) : radius (2^(505-e))=rad e := by
  rcases he with rfl|rfl <;> norm_num [radius,rad]

private theorem segment_hit {p e q : ℕ} (pm : p∈anchors) (he : e=33 ∨ e=38)
    (qm : q∈segment (left p e) (right p e)) : (p,q)∈hits (2^(505-e)) := by
  obtain ⟨pl,ph,pp⟩ := anchor_mem pm
  obtain ⟨ql,_,qh⟩ := range_bound pm he
  obtain ⟨qp,lo,hi⟩ := segment_spec qm
  have qlo : 7*(U/8)≤q := by
    have low := ql.trans lo.le
    norm_num [U] at low ⊢
    exact_mod_cast low
  have qhi : q<2*X := by
    have h := hi.trans_lt qh
    norm_num [X] at h ⊢
    exact_mod_cast h
  have pq := ph.trans_lt ((by decide +kernel : 5*(U/8)<7*(U/8)).trans_le qlo)
  have p0 := (by decide +kernel : X≤19*(U/32)).trans pl
  have pr : p∈primes := by rw [primes]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p0,pq.trans qhi⟩,pp⟩
  have qr : q∈primes := by rw [primes]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p0.trans pq.le,qhi⟩,qp⟩
  have size := (by decide +kernel : 2*X^2≤(19*(U/32))*(7*(U/8))).trans (Nat.mul_le_mul pl qlo)
  have realpos : (0:ℝ)<p := by exact_mod_cast pp.pos
  apply mem_hits.mpr
  refine ⟨?_,?_,?_⟩
  · rw [eligible,MixedPrefixSample.sample]
    exact mem_filter.mpr ⟨MixedPrefixSample.mem_ordered.mpr ⟨pr,qr,pq.ne,size,trivial⟩,pq⟩
  · rw [radius_eq he]
    exact (le_div_iff₀ realpos).2 (by simpa only [left,mul_comm] using lo.le)
  · rw [radius_eq he]
    exact (div_le_iff₀ realpos).2 (by simpa only [right,mul_comm] using hi)

private theorem partners_count (A : Table14) {p e k : ℕ} (pm : p∈anchors) (he : e=33 ∨ e=38)
    (coefficient : 0≤2*rad e-3*eps)
    (enough : (k:ℝ)*710 < 19*((2:ℝ)^1024/32)*(2*rad e-3*eps)) :
    k<(partners (2^(505-e)) p).card := by
  have diff := interval_count A (x:=left p e) (y:=right p e)
    (Or.inr (Or.inr ⟨p,pm,e,he,Or.inl rfl⟩)) (Or.inr (Or.inr ⟨p,pm,e,he,Or.inr rfl⟩))
    (range_bound pm he).2.1
  have sub : segment (left p e) (right p e)⊆partners (2^(505-e)) p := fun _ qm => mem_partners (segment_hit pm he qm)
  have eqn : (1-eps)*right p e-(1+eps)*left p e=(p:ℝ)*(2*rad e-3*eps) := by unfold left right; ring
  rw [eqn] at diff
  have bound := enough.trans_le (mul_le_mul_of_nonneg_right (anchor_real pm).1 coefficient)
  have actual : k<(segment (left p e) (right p e)).card := by
    exact_mod_cast lt_of_mul_lt_mul_right (bound.trans diff) (by norm_num : (0:ℝ)≤710)
  exact actual.trans_le (card_le_card sub)

/-- At radius 2⁻³⁸ the endpoint differences give more than 2^974 partners per
anchor; at radius 2⁻³³ they give more than 2^981. -/
theorem partner_supply (A : Table14) {p : ℕ} (pm : p∈anchors) :
    2^974<(partners (2^467) p).card ∧ 2^981<(partners (2^472) p).card := by
  exact ⟨partners_count A (e:=38) pm (Or.inr rfl) (by norm_num [rad,eps]) (by norm_num [rad,eps]),
    partners_count A (e:=33) pm (Or.inl rfl) (by norm_num [rad,eps]) (by norm_num [rad,eps])⟩

/-- The same explicitly defined sorted, full-width prime sample as the narrower
RH bands, counted using the local unconditional literature premise alone. -/
theorem population (A : Table14) :
    2^1983<(hits (2^467)).card ∧ 2^1990<(hits (2^472)).card := by
  have base := anchor_supply A
  constructor
  · calc (2:ℕ)^1983 = 2^1009*2^974 := by decide +kernel
         _ < anchors.card*2^974 := Nat.mul_lt_mul_of_pos_right base (by positivity)
         _ ≤ _ := sum_partners _ _ (fun _ pm => (partner_supply A pm).1.le)
  · calc (2:ℕ)^1990 = 2^1009*2^981 := by decide +kernel
         _ < anchors.card*2^981 := Nat.mul_lt_mul_of_pos_right base (by positivity)
         _ ≤ _ := sum_partners _ _ (fun _ pm => (partner_supply A pm).2.le)

/-- Subtracting even the original asymmetric endpoint bounds yields a
nonpositive lower estimate at radius 2⁻³⁹ and a positive one at 2⁻³⁸. -/
theorem subtraction_cutoff {p : ℕ} (pp : 0<p) :
    (1-m)*right p 39-(1+M)*left p 39<0 ∧ 0<(1-m)*right p 38-(1+M)*left p 38 := by
  have pos : (0:ℝ)<p := by exact_mod_cast pp
  unfold left right
  dsimp only [m,M,rad]
  constructor <;> linarith only [pos]

private theorem rad_half {e : ℕ} (he : e=33 ∨ e=38) : rad e≤1/2 := by
  rcases he with rfl|rfl <;> norm_num [rad]

private theorem label_cap {N e t : ℕ} (np : 0<N) (size : N<2^2048) (he : e=33 ∨ e=38)
    (budget : (2:ℝ)^1024*2*rad e^2/4 ≤ (t:ℝ)) : (labels N (2^(505-e))).card ≤ t := by
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have small : Real.sqrt N<(2:ℝ)^1024 := (Real.sqrt_lt' (by positivity)).2
    (by exact_mod_cast (show N<(2^1024)^2 by simpa only [←pow_mul] using size))
  have wr : 0<rad e := by unfold rad; positivity
  have arc := QuotientStripRationalTrace.arc_radius (a:=3) (b:=2)
    (lo:=3/2-rad e) (hi:=3/2+rad e) (r:=rad e) kp
    (by linarith only [rad_half he]) (by linarith only [wr]) (by decide)
    (by push_cast; linarith only [wr]) (by push_cast; linarith only [wr])
    (by push_cast; ring_nf; norm_num) (by push_cast; ring_nf; norm_num)
  have span := QuotientStripAdaptiveTrace.rounded_of_pairwise (by positivity) arc
  have strict : Real.sqrt N*2*rad e^2/4 < (t:ℝ) := calc
    _ < (2:ℝ)^1024*2*rad e^2/4 := by gcongr
    _ ≤ _ := budget
  have bound : QuotientStripTraceWidth.upperTrace (Real.sqrt N) (3/2-rad e) (3/2+rad e) 3 2 -
      QuotientStripTraceWidth.lowerTrace (Real.sqrt N) (3/2-rad e) (3/2+rad e) 3 2 < (t:ℤ) := by
    exact_mod_cast span.trans_lt strict
  rw [labels,radius_eq he,QuotientStripAdaptiveTrace.enclosure,Int.card_Icc]
  omega

/-- The two wider bands yield much larger worst-case trace enclosures. -/
theorem label_limits {N : ℕ} (np : 0<N) (size : N<2^2048) :
    (labels N (2^467)).card≤2^947 ∧ (labels N (2^472)).card≤2^957 := by
  exact ⟨label_cap (e:=38) np size (Or.inr rfl) (by norm_num [rad]),
    label_cap (e:=33) np size (Or.inl rfl) (by norm_num [rad])⟩

/-- Each counted pair contributes its genuine weighted sum to this enclosure. -/
theorem true_trace {e p q : ℕ} (he : e=33 ∨ e=38) (covered : (p,q)∈hits (2^(505-e))) :
    ((3*p+2*q:ℕ):ℤ)∈labels (p*q) (2^(505-e)) := by
  obtain ⟨_,lo,hi⟩ := mem_hits.mp covered
  obtain ⟨prime,other,_⟩ := hit_spec covered
  have pp := prime.pos
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp
  have half : radius (2^(505-e))≤1/2 := by rw [radius_eq he]; exact rad_half he
  apply QuotientStripAdaptiveTrace.factor_mem 3 2
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp other.pos))
    (by linarith only [half]) (by unfold radius; positivity) pp
    (by rw [Real.sq_sqrt (by positivity),Nat.cast_mul]) ((le_div_iff₀ pp').1 lo) ((div_le_iff₀ pp').1 hi)

end PrimeFactors.FixedRatioBandUnconditionalIntervals
