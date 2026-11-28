import Mathlib.Data.Complex.ExponentialBounds
import PrimeFactors.InteriorBatchPopulation
import PrimeFactors.MixedPrefixSample
import PrimeFactors.QuotientStripRationalTrace

/-!
# Prime partners and trace counts for the fixed weights (3,2)

Dudek, Grenié and Molteni, *Primes in explicit short intervals on RH*,
Theorem 1.1 (https://arxiv.org/pdf/1503.05403), give two open intervals at
each real center x ≥ 2. The wider interval contains at least √x primes
and the narrower one contains at least one prime, assuming RH. We take
only their finite specialization at the centers 3p/2 as an analytic premise.
-/
namespace PrimeFactors.QuotientStripFixedRationalPrimeBand

open Finset
open InteriorBatchPopulation (U firstPrimes Counts)
open MixedPrefixSample (eligible primes X)
open QuotientStripAdaptiveTrace (enclosure)
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

noncomputable def radius (w : ℕ) : ℝ := w/2^505
noncomputable def hits (w : ℕ) : Finset (ℕ×ℕ) := eligible.filter fun t =>
  (t.2:ℝ)/t.1 ∈ Set.Icc (3/2-radius w) (3/2+radius w)
noncomputable def anchors : Finset ℕ := firstPrimes (19*(U/32)) (5*(U/8))
noncomputable def center (p : ℕ) : ℝ := 3*(p:ℝ)/2
noncomputable def span (c x : ℝ) : ℝ := (c*Real.log x+2)*Real.sqrt x

theorem mem_hits {w p q : ℕ} : (p,q)∈hits w ↔ (p,q)∈eligible ∧
    (q:ℝ)/p ∈ Set.Icc (3/2-radius w) (3/2+radius w) := Finset.mem_filter

/-- Precisely the two finite specializations of Theorem 1.1 used below.
The coefficients absorb the paper's 2/log(x) term into the constant 2. -/
structure DGMAtCenters : Prop where
  wide (p : ℕ) (member : p∈anchors) : ∃ Q : Finset ℕ,
    Real.sqrt (center p) ≤ Q.card ∧ ∀ q∈Q, q.Prime ∧ |(q:ℝ)-center p|<span (3/2) (center p)
  narrow (p : ℕ) (member : p∈anchors) : ∃ q : ℕ,
    q.Prime ∧ |(q:ℝ)-center p|<span (1/2) (center p)

attribute [local irreducible] eligible primes anchors hits

private theorem anchor_mem {p : ℕ} (pm : p∈anchors) :
    19*(U/32)≤p ∧ p≤5*(U/8) ∧ p.Prime := by
  obtain ⟨bounds,pr⟩ := mem_filter.mp (by simpa only [anchors,firstPrimes] using pm)
  exact ⟨(mem_Icc.mp bounds).1,(mem_Icc.mp bounds).2,pr⟩

theorem anchor_count (C : Counts) : 2^1009<anchors.card := by
  have h := C.lower (19*(U/32)) (5*(U/8)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [←anchors] at h
  by_contra! small
  exact (by decide +kernel : ¬5*(U/8)-19*(U/32) ≤ 710*(2^1009+57*2^512))
    (h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right small _)))

private theorem anchor_real {p : ℕ} (pm : p∈anchors) :
    19*((2:ℝ)^1024/32)≤p ∧ (p:ℝ)≤5*(2^1024/8) := by
  obtain ⟨lo,hi,_⟩ := anchor_mem pm
  norm_num [U] at lo hi ⊢
  exact ⟨by exact_mod_cast lo,by exact_mod_cast hi⟩

/-- Both published interval radii fit inside their respective fixed ratio bands. -/
theorem radii {p : ℕ} (pm : p∈anchors) :
    2≤center p ∧ (2:ℝ)^511≤Real.sqrt (center p) ∧
    span (3/2) (center p)≤1067*2^512 ∧ 1067*2^512<(p:ℝ)*radius 15 ∧
    span (1/2) (center p)≤357*2^512 ∧ 357*2^512<(p:ℝ)*radius 5 := by
  obtain ⟨pl,ph⟩ := anchor_real pm
  have xl : (2:ℝ)^1022≤center p := by unfold center; linarith only [pl]
  have xh : center p≤(2:ℝ)^1024 := by unfold center; linarith only [ph]
  have two : 2≤center p := (by norm_num : (2:ℝ)≤2^1022).trans xl
  have sl : (2:ℝ)^511≤Real.sqrt (center p) :=
    (Real.le_sqrt (by positivity) (by linarith only [two])).mpr ((by norm_num : ((2:ℝ)^511)^2≤2^1022).trans xl)
  have sh : Real.sqrt (center p)≤2^512 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,xh.trans (by norm_num)⟩
  have lg := Real.log_le_log (by linarith only [two] : 0<center p) xh
  rw [Real.log_pow] at lg
  norm_num1 at lg
  have wide : 3/2*Real.log (center p)+2≤1067 := by linarith only [lg,Real.log_two_lt_d9]
  have narrow : 1/2*Real.log (center p)+2≤357 := by linarith only [lg,Real.log_two_lt_d9]
  refine ⟨two,sl,mul_le_mul wide sh (Real.sqrt_nonneg _) (by norm_num),?_,
    mul_le_mul narrow sh (Real.sqrt_nonneg _) (by norm_num),?_⟩ <;>
    unfold radius <;> push_cast <;> linarith only [pl]

private theorem close_hit {p q w : ℕ} (pm : p∈anchors) (qp : q.Prime)
    (near : |(q:ℝ)-center p|<1067*2^512) (within : |(q:ℝ)-center p|<(p:ℝ)*radius w) :
    (p,q)∈hits w := by
  obtain ⟨pl,ph,pp⟩ := anchor_mem pm
  obtain ⟨prl,prh⟩ := anchor_real pm
  obtain ⟨cl,ch⟩ := abs_lt.mp near
  unfold center at cl ch
  have qlo : 7*(U/8)≤q := by
    have h : 7*((2:ℝ)^1024/8)≤q := by linarith only [prl,cl]
    norm_num [U] at h ⊢
    exact_mod_cast h
  have qhi : q<2*X := by
    have h : (q:ℝ)<2^1024 := by linarith only [prh,ch]
    norm_num [X] at h ⊢
    exact_mod_cast h
  have pq := ph.trans_lt ((by decide +kernel : 5*(U/8)<7*(U/8)).trans_le qlo)
  have pfl := (by decide +kernel : X≤19*(U/32)).trans pl
  have pr : p∈primes := by
    rw [primes]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pfl,pq.trans qhi⟩,pp⟩
  have qr : q∈primes := by
    rw [primes]
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨pfl.trans pq.le,qhi⟩,qp⟩
  have prod := (by decide +kernel : 2*X^2≤(19*(U/32))*(7*(U/8))).trans (Nat.mul_le_mul pl qlo)
  have inc : (p,q)∈eligible := by
    rw [eligible,MixedPrefixSample.sample]
    exact mem_filter.mpr ⟨MixedPrefixSample.mem_ordered.mpr ⟨pr,qr,pq.ne,prod,trivial⟩,pq⟩
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp.pos
  obtain ⟨lo,hi⟩ := abs_lt.mp within
  unfold center at lo hi
  exact mem_hits.mpr ⟨inc,(le_div_iff₀ pp').2 (by linarith only [lo]),
    (div_le_iff₀ pp').2 (by linarith only [hi])⟩

noncomputable def partners (w p : ℕ) := primes.filter fun q => (p,q)∈hits w

private theorem mem_partners {w p q : ℕ} (hit : (p,q)∈hits w) : q∈partners w p := by
  have e := (mem_hits.mp hit).1
  rw [eligible,MixedPrefixSample.sample] at e
  have prime := (MixedPrefixSample.mem_ordered.mp (mem_filter.mp e).1).2.1
  exact mem_filter.mpr ⟨prime,hit⟩

/-- The DGM intervals give many distinct partners for every anchor in the wide
band, and a partner for every anchor in the narrow band. -/
theorem partners_lower (D : DGMAtCenters) {p : ℕ} (pm : p∈anchors) :
    2^511≤(partners 15 p).card ∧ 1≤(partners 5 p).card := by
  obtain ⟨_,sl,wide,wr,narrow,nr⟩ := radii pm
  obtain ⟨Q,h,Qeach⟩ := D.wide p pm
  have sub : Q⊆partners 15 p := by
    intro q qm
    obtain ⟨qp,close⟩ := Qeach q qm
    exact mem_partners (close_hit pm qp (close.trans_le wide) (close.trans (wide.trans_lt wr)))
  obtain ⟨q,qp,close⟩ := D.narrow p pm
  have high : (357:ℝ)*2^512≤1067*2^512 := by norm_num
  refine ⟨(show 2^511≤Q.card by exact_mod_cast sl.trans h).trans (card_le_card sub),?_⟩
  exact Finset.card_pos.mpr ⟨q,mem_partners
    (close_hit pm qp (close.trans_le (narrow.trans high)) (close.trans (narrow.trans_lt nr)))⟩

private theorem sum_partners (w k : ℕ) (bound : ∀ p∈anchors,k≤(partners w p).card) :
    anchors.card*k≤(hits w).card := by
  let row := fun p : ℕ => (partners w p).image fun q => (p,q)
  have disj : (↑anchors : Set ℕ).PairwiseDisjoint row := by
    intro p _ q _ ne
    apply Finset.disjoint_left.mpr
    rintro v hv hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    obtain ⟨y,_,eqn⟩ := mem_image.mp hw
    exact ne (congrArg Prod.fst eqn).symm
  calc
    _ = ∑ _p∈anchors, k := by simp
    _ ≤ ∑ p∈anchors, (row p).card := sum_le_sum fun p pm => by
      rw [show (row p).card=(partners w p).card from
        card_image_of_injective _ (fun _ _ eqn => congrArg Prod.snd eqn)]
      exact bound p pm
    _ = (anchors.biUnion row).card := (card_biUnion disj).symm
    _ ≤ _ := card_le_card (by
      intro v hv
      obtain ⟨p,_,vm⟩ := mem_biUnion.mp hv
      obtain ⟨q,qm,rfl⟩ := mem_image.mp vm
      exact (mem_filter.mp qm).2)

theorem population (C : Counts) (D : DGMAtCenters) :
    2^1520<(hits 15).card ∧ 2^1009<(hits 5).card := by
  have a := anchor_count C
  have wide := sum_partners 15 (2^511) (fun p pm => (partners_lower D pm).1)
  have narrow := sum_partners 5 1 (fun p pm => (partners_lower D pm).2)
  constructor
  · calc
      (2:ℕ)^1520 = 2^1009*2^511 := by decide +kernel
      _ < anchors.card*2^511 := Nat.mul_lt_mul_of_pos_right a (by positivity)
      _ ≤ _ := wide
  · exact a.trans_le (by simpa only [Nat.mul_one] using narrow)

/-- All integer labels in the fixed weighted trace enclosure for the public product. -/
noncomputable def labels (N w : ℕ) : Finset ℤ :=
  enclosure (Real.sqrt N) (3/2-radius w) (3/2+radius w) 3 2

/-- The full-width scale is strict. Consequently an integer upper bound on the
unrounded diameter also bounds the number of inward-rounded integer labels. -/
theorem label_bound {N w : ℕ} (np : 0<N) (size : N<2^2048) (wp : 0<w) (cap : w≤15) :
    (labels N w).card≤8192*w^2 := by
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have small : Real.sqrt N<(2:ℝ)^1024 := (Real.sqrt_lt' (by positivity)).2
    (by exact_mod_cast (show N<(2^1024)^2 by simpa only [←pow_mul] using size))
  have wc : (w:ℝ)≤15 := by exact_mod_cast cap
  have wr : 0<radius w := div_pos (by exact_mod_cast wp) (by positivity)
  have half : radius w≤1/2 := by unfold radius; linarith only [wc]
  have arc := QuotientStripRationalTrace.arc_radius (a:=3) (b:=2)
    (lo:=3/2-radius w) (hi:=3/2+radius w) (r:=radius w) kp
    (by linarith only [half]) (by linarith only [wr]) (by decide)
    (by push_cast; linarith only [wr]) (by push_cast; linarith only [wr])
    (by push_cast; ring_nf; norm_num) (by push_cast; ring_nf; norm_num)
  have span := QuotientStripAdaptiveTrace.rounded_of_pairwise (by positivity) arc
  have strict : Real.sqrt N*2*radius w^2/4 < 8192*(w:ℝ)^2 := calc
    _ < (2:ℝ)^1024*2*radius w^2/4 := by gcongr
    _ = _ := by unfold radius; ring
  have bound : (QuotientStripTraceWidth.upperTrace (Real.sqrt N) (3/2-radius w) (3/2+radius w) 3 2 -
      QuotientStripTraceWidth.lowerTrace (Real.sqrt N) (3/2-radius w) (3/2+radius w) 3 2) <
        ((8192*w^2:ℕ):ℤ) := by exact_mod_cast span.trans_lt strict
  rw [labels,enclosure,Int.card_Icc]
  omega

theorem label_limits {N : ℕ} (np : 0<N) (size : N<2^2048) :
    (labels N 15).card≤1843200 ∧ (labels N 5).card≤204800 := by
  exact ⟨label_bound np size (by decide) (le_refl 15), label_bound np size (by decide) (by decide)⟩

/-- The family consists of sorted, distinct prime pairs of full product width. -/
theorem hit_spec {w p q : ℕ} (covered : (p,q)∈hits w) :
    p.Prime ∧ q.Prime ∧ p<q ∧ 2^2047≤p*q ∧ p*q<2^2048 := by
  have he := (mem_hits.mp covered).1
  rw [eligible,MixedPrefixSample.sample,mem_filter] at he
  obtain ⟨pm,qm,_,size,_⟩ := MixedPrefixSample.mem_ordered.mp he.1
  rw [primes,mem_filter] at pm qm
  have ph := (mem_Ico.mp pm.1).2
  have qh := (mem_Ico.mp qm.1).2
  have upper := Nat.mul_lt_mul_of_lt_of_le ph qh.le (by decide +kernel : 0<2*X)
  exact ⟨pm.2,qm.2,he.2,(by decide +kernel : (2:ℕ)^2047≤2*X^2).trans size,
    upper.trans_le (by decide +kernel)⟩

/-- For each covered pair its genuine weighted sum survives the enclosure. -/
theorem true_label {w p q : ℕ} (cap : w≤15) (covered : (p,q)∈hits w) :
    ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w := by
  obtain ⟨_,lo,hi⟩ := mem_hits.mp covered
  obtain ⟨prime,other,_⟩ := hit_spec covered
  have pp := prime.pos
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp
  have wc : (w:ℝ)≤15 := by exact_mod_cast cap
  apply QuotientStripAdaptiveTrace.factor_mem 3 2
    (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp other.pos))
    (by unfold radius; linarith only [wc]) (by unfold radius; positivity) pp
    (by rw [Real.sq_sqrt (by positivity),Nat.cast_mul]) ((le_div_iff₀ pp').1 lo) ((div_le_iff₀ pp').1 hi)

end PrimeFactors.QuotientStripFixedRationalPrimeBand
