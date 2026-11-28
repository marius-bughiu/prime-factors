import PrimeFactors.QuotientStripEarlyPrimePopulation
import PrimeFactors.QuotientStripFixedRationalMirror

/-!
# Extra prime pairs from the second root of a weighted trace

The early ratio family uses a common radius around reduced rational centers.
A genuine weighted sum can also occur when its second quadratic root lies
in a bin. For a center `c` and radius `r`, that extends coverage at most `r²`
past the upper endpoint. We sum those extra lengths and count integer prime
partners for each smaller prime. All counts use the fixed oriented sum of
that row evaluated at the actual ordered primes.
-/

namespace PrimeFactors.QuotientStripReflectionHalo
open MeasureTheory Finset QuotientStripEarlyCoverage QuotientStripTraceWitnesses QuotientStripTraceWidth
open QuotientStripEarlyPrimePopulation (order radius hits mem_hits)
open MixedPrefixSample (eligible primes X sample)
open private PrimeFactors.QuotientStripFixedRationalMirror.normalize from PrimeFactors.QuotientStripFixedRationalMirror
open scoped Classical
attribute [local irreducible] rows eligible primes hits
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- If the genuine oriented trace has a live label, its ratio is direct or in
its reflected enlargement. This implication applies to the actual oriented
sum. A different weight allocation producing a square is a separate event. -/
theorem live_true {K x₀ c r : ℝ} {a b : ℕ} {z : ℤ} (kp : 0<K) (xp : 0<x₀) (bp : 0<b)
    (cn : 1≤c-r) (rn : 0≤r) (centered : (a:ℝ)=b*c) (trace₀ : trace K a b x₀=z)
    (mem : z∈liveLabels K (c-r) (c+r) a b) : K^2/x₀^2∈Set.Icc (c-r) (c+r+r^2) := by
  obtain ⟨x,_,pos,ts,inside⟩ := realizes_live kp cn (by linarith) mem
  have data : K^2/x₀^2∈Set.Icc (c-r) (c+r) ∨ c^2/(K^2/x₀^2)∈Set.Icc (c-r) (c+r) := by
    rcases two_values kp (by omega : 0<a+b) xp pos (trace₀.trans ts.symm) with same|mirror
    · exact Or.inl (same ▸ inside)
    · have cb : 0<c := by linarith only [cn,rn]
      have breal : 0<(b:ℝ) := by exact_mod_cast bp
      have relation : c^2/(K^2/x₀^2)=K^2/x^2 := by
        rw [mirror,centered]; field_simp; ring
      exact Or.inr (relation.symm ▸ inside)
  have bound := QuotientStripFixedRationalMirror.envelope rn cn (by positivity) data
  exact ⟨bound.1,bound.2.trans (QuotientStripFixedRationalMirror.overshoot cn)⟩

def upperHalo (z : ℕ×ℕ) := Set.Ioc (right radius z) (right radius z+radius^2)

theorem extra_length : volume.real (⋃ z∈rows order,upperHalo z)≤9/(2:ℝ)^834 := by
  have hi : ((rows order).card:ℝ)≤(2:ℝ)^128 := by exact_mod_cast (full_width.1 : (rows order).card≤2^128)
  calc _ ≤ ∑ z∈rows order,volume.real (upperHalo z) := measureReal_biUnion_finset_le ..
       _ = ∑ _z∈rows order,radius^2 := sum_congr rfl fun z _ => by
         rw [upperHalo,Real.volume_real_Ioc_of_le (by nlinarith only [sq_nonneg radius])]; ring
       _ = ((rows order).card:ℝ)*radius^2 := by simp
       _ ≤ (2:ℝ)^128*radius^2 := mul_le_mul_of_nonneg_right hi (sq_nonneg radius)
       _ = _ := by norm_num [radius]

/-- Every additional orientation hit lies in a halo. Counting pairs in all
halos gives an upper bound even if some also lie in ordinary bins. -/
noncomputable def haloPairs := eligible.filter fun t => ∃ z∈rows order,(t.2:ℝ)/t.1∈upperHalo z

attribute [local irreducible] haloPairs

private theorem single {p : ℕ} (pm : p∈primes) (z : ℕ×ℕ) (S : Finset ℕ)
    (all : ∀ q∈S,(q:ℝ)/p∈upperHalo z) : S.card≤9*2^62+1 := by
  rw [primes,mem_filter,mem_Ico] at pm
  have high : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pm.1.2.le.trans (by decide +kernel : 2*X≤2^1024)
  refine QuotientStripFixedRationalLimit.partner_bound (c:=right radius z+radius^2/2) (r:=radius^2/2) pm.2.pos ?_ S ?_
  · push_cast; dsimp only [radius]; linarith only [high]
  · intro q qm
    obtain ⟨lo,hi⟩ := all q qm
    change right radius z < (q:ℝ)/p at lo
    change (q:ℝ)/p ≤ right radius z+radius^2 at hi
    exact ⟨by linarith only [lo],by linarith only [hi]⟩

theorem extra_fraction : 2^814*haloPairs.card<eligible.card := by
  let Q (p : ℕ) (z : ℕ×ℕ) := primes.filter fun q : ℕ => (q:ℝ)/p∈upperHalo z
  let all (p : ℕ) := (rows order).biUnion (Q p)
  have each (p : ℕ) (pm : p∈primes) : (all p).card≤2^128*(9*2^62+1) := by
    apply (card_biUnion_le_card_mul _ _ _ (fun z _ => single pm z _ (fun q qm => (mem_filter.mp qm).2))).trans
    exact Nat.mul_le_mul_right _ (full_width.1 : (rows order).card≤2^128)
  have sub : haloPairs⊆primes.biUnion (fun p => (all p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ hm
    rw [haloPairs,mem_filter] at hm
    obtain ⟨e,z,zm,h⟩ := hm
    rw [eligible,sample,mem_filter] at e
    obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp e.1
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_biUnion.mpr ⟨z,zm,mem_filter.mpr ⟨qm,h⟩⟩)⟩
  have cap := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun p pm => card_image_le.trans (each p pm)))
  exact PrimeFactors.QuotientStripFixedRationalMirror.normalize cap (by decide +kernel)


noncomputable def genuine := eligible.filter fun t => ∃ z∈rows order,
  (((z.2+z.1)*t.1+z.2*t.2:ℕ):ℤ)∈liveLabels (Real.sqrt ((t.1*t.2:ℕ):ℝ))
    (left radius z) (right radius z) (z.2+z.1) z.2

attribute [local irreducible] genuine

theorem extra_subset : genuine \ hits ⊆ haloPairs := by
  rintro ⟨p,q⟩ inc
  obtain ⟨genuinePair,off⟩ := mem_sdiff.mp inc
  rw [genuine,mem_filter] at genuinePair
  obtain ⟨e,z,zm,mem⟩ := genuinePair
  have elig := e
  rw [eligible,sample,mem_filter] at elig
  obtain ⟨pr,qr,_⟩ := MixedPrefixSample.mem_ordered.mp elig.1
  rw [primes,mem_filter] at pr qr
  have pp : (0:ℝ)<p := by exact_mod_cast pr.2.pos
  let K := Real.sqrt ((p*q:ℕ):ℝ)
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pr.2.pos qr.2.pos)
  have prod : K^2=(p:ℝ)*q := (Real.sq_sqrt (by positivity : 0≤((p*q:ℕ):ℝ))).trans (Nat.cast_mul ..)
  have coord : K^2/(p:ℝ)^2=(q:ℝ)/p := by rw [prod]; field_simp; ring
  have rt : trace K (z.2+z.1) z.2 (p:ℝ)=(((z.2+z.1)*p+z.2*q:ℕ):ℤ) := by unfold trace; rw [prod]; push_cast; field_simp; ring
  have info := row_spec zm
  have bp : 0<z.2 := info.1.trans info.2.1
  have bpos : (0:ℝ)<z.2 := by exact_mod_cast bp
  have numer : ((z.2+z.1:ℕ):ℝ)=(z.2:ℝ)*center z := by unfold center; push_cast; field_simp
  have one := (valid (B:=order) (z:=z) (r:=radius) (by positivity) (by norm_num [radius,order]) zm).1
  have bound := live_true kp pp bp one (by positivity) numer rt mem
  rw [coord] at bound
  rw [haloPairs,mem_filter]
  refine ⟨e,z,zm,?_,bound.2⟩
  apply lt_of_not_ge
  intro outside
  exact off (mem_hits.mpr ⟨e,z,zm,bound.1,outside⟩)

theorem genuine_excess : 2^814*(genuine \ hits).card<eligible.card :=
  (Nat.mul_le_mul_left _ (card_le_card extra_subset)).trans_lt extra_fraction

end PrimeFactors.QuotientStripReflectionHalo
