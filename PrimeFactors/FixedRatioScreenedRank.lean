import PrimeFactors.FixedRatioRankAverage
import PrimeFactors.QuotientStripWeightPrimes

/-!
# Exact work after powers of 2 and 3 screen the 3:2 sum

The image of the local factor-pair test at every modulus supported on 2 and 3
consists of the labels coprime to 6. Count them in the integer interval from
its first endpoint through the genuine label, including the successful check.
-/
namespace PrimeFactors.FixedRatioScreenedRank
open Finset
/-- All natural labels below the upper endpoint that are coprime to six. -/
noncomputable def unitPrefix (n : ℕ) := (range n).filter fun z => z.Coprime 6

def before (n : ℕ) := 2*(n/6) + if 1<n%6 then 1 else 0

theorem unit_iff (n : ℕ) : n.Coprime 6 ↔ n%6=1 ∨ n%6=5 := by
  change n.gcd 6=1 ↔ _
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have h := Nat.mod_lt n (by decide : 0<6)
  interval_cases t : n%6 <;> decide

theorem exact_before (n : ℕ) : (unitPrefix n).card=before n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [unitPrefix,range_succ,filter_insert]
    have fresh : n∉unitPrefix n := fun m => (Nat.lt_irrefl n) (mem_range.mp (mem_filter.mp m).1)
    change (if n.Coprime 6 then insert n (unitPrefix n) else unitPrefix n).card=_
    by_cases c : n.Coprime 6
    · rw [if_pos c,card_insert_of_not_mem fresh,ih]
      obtain s|s := (unit_iff n).mp c <;> simp only [before] <;> split_ifs <;> omega
    · rw [if_neg c,ih]
      have s := mt (unit_iff n).mpr c
      simp only [before]
      split_ifs <;> omega

/-- Screen every 2- and 3-power jointly, at any precision. -/
def passes (N z : ℕ) : Prop :=
  ∀ m : ℕ, 0<m → (∀ t : ℕ, t.Prime → t∣m → t∣6) →
    ∃ x y : ZMod m, x*y=N ∧ 3*x+2*y=z

theorem passes_iff {N z : ℕ} (hn : N.Coprime 6) : passes N z ↔ z.Coprime 6 := by
  simpa [passes] using (QuotientStripWeightPrimes.all_weight_moduli (u:=3) (v:=2) (n:=N) (z:=z)
    (by decide) (by decide) hn).symm

/-- Count every admissible label between the first one tested and the true sum, inclusive. -/
noncomputable def retained (N lo z : ℕ) : Finset ℕ := by
  classical
  exact (Ico lo (z+1)).filter (passes N)

theorem retained_exact {N lo z : ℕ} (hn : N.Coprime 6) (range : lo≤z+1) :
    (retained N lo z).card=before (z+1)-before lo := by
  classical
  have sub : unitPrefix lo⊆unitPrefix (z+1) := filter_subset_filter _ (range_mono range)
  have eq : retained N lo z=unitPrefix (z+1) \ unitPrefix lo := by
    ext x
    simp only [retained,unitPrefix,mem_filter,mem_Ico,mem_sdiff,mem_range,passes_iff hn]
    omega
  rw [eq,card_sdiff sub,exact_before,exact_before]

theorem rank_error {N lo z : ℕ} (hn : N.Coprime 6) (hz : z.Coprime 6) (h : lo≤z) :
    let r := z+1-lo
    let tests := (retained N lo z).card
    r≤3*tests+1 ∧ 3*tests≤r+3 := by
  dsimp only
  rw [retained_exact hn (by omega)]
  obtain z1|z5 := (unit_iff z).mp hz <;> simp only [before] <;> split_ifs <;> omega

/-- Count from the true label backwards. Two offsets out of each six pass,
including offset zero. The other is 2 or 4 according to the endpoint. -/
theorem exact_rank {N z r : ℕ} (hn : N.Coprime 6) (hz : z.Coprime 6) (fit : r≤z+1) :
    (retained N (z+1-r) z).card = 2*(r/6) + (if 0<r%6 then 1 else 0) +
      (if (if z%6=1 then 2 else 4)<r%6 then 1 else 0) := by
  rw [retained_exact hn (by omega)]
  rcases (unit_iff z).mp hz with h|h <;> simp [h,before] <;> split_ifs <;> omega

theorem full_blocks {N z r k : ℕ} (hn : N.Coprime 6) (hz : z.Coprime 6)
    (fit : r≤z+1) (room : r≤6*k) : (retained N (z+1-r) z).card≤2*k := by
  rw [exact_rank hn hz fit]
  split_ifs <;> omega

noncomputable def work (p q w : ℕ) :=
  let z := 3*p+2*q
  (retained (p*q) (z+1-(FixedRatioBandRanks.position p q w).toNat) z).card

open QuotientStripFixedRationalPrimeBand FixedRatioRankPopulation
set_option exponentiation.threshold 4096
attribute [local irreducible] hits MixedPrefixSample.eligible MixedPrefixSample.primes

theorem data {p q w : ℕ} (hm : (p,q)∈hits w) : 10^6≤p ∧ (p*q).Coprime 6 ∧ (3*p+2*q).Coprime 6 := by
  obtain ⟨pm,qm,_,_,_⟩ := MixedPrefixSample.mem_ordered.mp
    (mem_filter.mp (by simpa only [MixedPrefixSample.eligible,MixedPrefixSample.sample] using (mem_hits.mp hm).1)).1
  rw [MixedPrefixSample.primes,mem_filter,mem_Ico] at pm qm
  have big := (by decide +kernel : 10^6≤MixedPrefixSample.X).trans pm.1.1
  have bigq := (by decide +kernel : 10^6≤MixedPrefixSample.X).trans qm.1.1
  have pc : p.Coprime 6 := pm.2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<6) h; omega)
  have qc : q.Coprime 6 := qm.2.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<6) h; omega)
  refine ⟨big,Nat.coprime_mul_iff_left.mpr ⟨pc,qc⟩,(unit_iff _).mpr ?_⟩
  rcases (unit_iff _).mp pc with pp|pp <;> rcases (unit_iff _).mp qc with qq|qq <;> omega

noncomputable def screenedSlice (w a b : ℕ) :=
  (hits w).filter fun t => a≤work t.1 t.2 w ∧ work t.1 t.2 w≤b

theorem transfer {w L H a b : ℕ} (cap : H≤10^6) (alo : 3*a≤L+2) (bhi : H≤3*b-1 ∨ ∃ k, H≤6*k ∧ 2*k≤b)
    (bp : 0<b) : slice w L H⊆screenedSlice w a b := by
  rintro ⟨p,q⟩ h
  obtain ⟨hm,low,hi⟩ := mem_slice.mp h
  obtain ⟨big,hn,hz⟩ := data hm
  let r := (FixedRatioBandRanks.position p q w).toNat
  let z := 3*p+2*q
  have lo : z+1-r≤z := by dsimp [r]; omega
  have ru : r≤z := by dsimp [r,z]; omega
  have cost := rank_error hn hz lo
  change z+1-(z+1-r) ≤ 3*work p q w+1 ∧ 3*work p q w ≤ z+1-(z+1-r)+3 at cost
  apply mem_filter.mpr
  refine ⟨hm,by dsimp [r] at *; omega,?_⟩
  rcases bhi with old|⟨k,capK,paid⟩
  · dsimp [r] at *; omega
  · exact (full_blocks hn hz (show r≤z+1 by omega) (by dsimp [r]; omega)).trans paid

/-- Costs after exact pair consistency at all powers of 2 and 3 simultaneously. -/
theorem counts (E : MeanSquarePrimePartners.SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable)
    {w : ℕ} (width : w=5 ∨ w=15) :
    2^1516<(screenedSlice w 0 196).card ∧ 2^1517<(screenedSlice w 17067 28088).card ∧
    2^1518<(screenedSlice 15 174763 252782).card := by
  obtain ⟨_,early,middle,late⟩ := rank_counts_strong E A width
  exact ⟨early.trans_le (card_le_card (transfer (by decide) (by decide) (Or.inl (by decide)) (by decide))),
    middle.trans_le (card_le_card (transfer (by decide) (by decide) (Or.inl (by decide)) (by decide))),
    late.trans_le (card_le_card (transfer (by decide) (by decide) (Or.inr ⟨126391,by decide,by decide⟩) (by decide)))⟩

theorem raw_bounds {p q w : ℕ} (wp : 0<w) (wc : w≤15) (hm : (p,q)∈hits w) :
    1≤(FixedRatioBandRanks.position p q w).toNat ∧ (FixedRatioBandRanks.position p q w).toNat≤1843200 := by
  obtain ⟨pp,qp,_,_,upper⟩ := hit_spec hm
  have cap := label_bound (Nat.mul_pos pp.pos qp.pos) upper wp wc
  have bound : 8192*w^2≤1843200 := (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wc 2)).trans (by decide)
  have count := cap.trans bound
  have label := mem_Icc.mp (true_label wc hm)
  rw [labels,QuotientStripAdaptiveTrace.enclosure,Int.card_Icc] at count
  dsimp only [FixedRatioBandRanks.position]
  omega

/-- Across the entire directly covered population, raw and screened work
differ by at most one raw label below three times the screened count. -/
theorem work_bounds {p q w : ℕ} (wp : 0<w) (wc : w≤15) (hm : (p,q)∈hits w) :
    let r := (FixedRatioBandRanks.position p q w).toNat
    r≤3*work p q w+1 ∧ 3*work p q w≤r+3 := by
  obtain ⟨big,hn,hz⟩ := data hm
  let z := 3*p+2*q
  let r := (FixedRatioBandRanks.position p q w).toNat
  have rk : 1≤r ∧ r≤1843200 := raw_bounds wp wc hm
  have fit : r≤z := by dsimp [z]; omega
  have out := rank_error hn hz (show z+1-r≤z by omega)
  change z+1-(z+1-r)≤3*work p q w+1 ∧ 3*work p q w≤z+1-(z+1-r)+3 at out
  dsimp only
  change r≤_ ∧ _≤r+3
  omega

noncomputable def totalWork (w : ℕ) := ∑ z∈hits w,work z.1 z.2 w

theorem total_bound {w : ℕ} (wp : 0<w) (wc : w≤15) :
    FixedRatioRankAverage.totalChecks w≤3*totalWork w+(hits w).card := by
  have row (z : ℕ×ℕ) (m : z∈hits w) : FixedRatioRankAverage.checks w z≤3*work z.1 z.2 w+1 :=
    (work_bounds wp wc m).1
  have agg := sum_le_sum row
  simpa only [FixedRatioRankAverage.totalChecks,totalWork,sum_add_distrib,←mul_sum,
    sum_const,smul_eq_mul,mul_one] using agg

theorem mean (E : MeanSquarePrimePartners.SelbergEstimate) (A : FixedRatioBandPopulationShare.RangeTable)
    (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    150*(hits 5).card<totalWork 5 ∧ 1263*(hits 15).card<totalWork 15 := by
  obtain ⟨n,w⟩ := FixedRatioRankAverage.mean E A bt
  have nl := total_bound (w:=5) (by decide) (by decide)
  have wl := total_bound (w:=15) (by decide) (by decide)
  omega

end PrimeFactors.FixedRatioScreenedRank
