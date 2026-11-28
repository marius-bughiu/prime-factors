import PrimeFactors.FixedRatioProductPrefix
import PrimeFactors.FixedRatioRankPopulation
import PrimeFactors.FixedRatioCoveredDenominator

/-!
# Leading product bits cannot separate early and late 3:2 sums

For each of many smaller primes, one side of the ratio center contains
both early and late partners with exactly the same leading product bits.
Any binary decision based on those bits is wrong on a counted subset of
one of the two rank ranges. It may also depend on the smaller prime.
-/
namespace PrimeFactors.FixedRatioPrefixPrediction
open Finset FixedRatioBandRanks FixedRatioRankPopulation
open QuotientStripFixedRationalPrimeBand (hits hit_spec)
open FixedRatioBandPopulationShare (RangeTable)
open MeanSquarePrimePartners (SelbergEstimate)
open FixedRatioShiftedPrimeSlabs (good partners selectedPartners)
open FixedRatioShiftedMembership (side)
open FixedRatioProductPrefix (onSide)
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] hits good partners selectedPartners InteriorBatchPopulation.interior

/-- A true decision predicts early. Only mistakes on either extreme are
counted. The decision may use the same smaller prime as an extra argument. -/
noncomputable def errors (w low high divisor : ℕ) (f : ℕ→ℕ→Bool) :=
  (hits w).filter fun t => if f t.1 (t.1*t.2/divisor) then (high:ℤ)<position t.1 t.2 w
    else position t.1 t.2 w≤(low:ℤ)

private noncomputable def oneSide (b : Bool) (m n : ℕ) : Finset ℤ :=
  if b then Ico (m:ℤ) n else Ico (-(n:ℤ)) (-(m:ℤ))

private theorem side_count (b : Bool) {m n : ℕ} (order : m≤n) :
    (oneSide b m n).card=n-m := by
  cases b <;> simp [oneSide,Int.card_Ico]
  omega

private theorem bounds {b : Bool} {m n cap : ℕ} {j : ℤ} (nc : n≤cap)
    (member : j∈oneSide b m n) : side m n j ∧ onSide b cap j := by
  cases b <;> simp only [oneSide,if_true,if_false,Bool.false_eq_true,mem_Ico] at member <;>
    simp only [side,onSide,if_true,if_false,Bool.false_eq_true] <;> omega

private theorem enough {p k m n cap : ℕ} {b : Bool} (est : SelbergEstimate) (A : RangeTable)
    (pm : p∈good) (nc : n≤cap) (cap' : cap≤1152) (kp : 0<k) (size : k≤n-m) :
    k*2^501≤(selectedPartners (oneSide b m n) p).card := by
  let J := oneSide b m n
  have inc : J⊆FixedRatioShiftedPrimeSlabs.offsets := by
    intro j jm
    apply FixedRatioShiftedPrimeSlabs.shell_subset (m:=m) (nc.trans cap')
    exact FixedRatioShiftedPrimeSlabs.mem_shellOffsets.mpr (bounds nc jm).1
  have e := (FixedRatioShiftedPrimeSlabs.per_anchor est (anchor_count A) J inc).2 p pm
  dsimp only [J] at e
  rw [side_count b (by omega : m≤n)] at e
  exact (Nat.mul_le_mul_right _ size).trans e

private theorem error_row {w T H d k m n cap p : ℕ} {f : ℕ→ℕ→Bool}
    (E : SelbergEstimate) (A : RangeTable) (pm : p∈good)
    (cn : n≤cap) (cap' : cap≤1152) (kp : 0<k) (eFit : k≤cap) (lFit : k≤n-m)
    (same : ∃ b : Bool, ∀ {j : ℤ} {q : ℕ}, onSide b cap j → q∈partners j p →
      p*q/d=(3*p*p/2)/d)
    (early : ∀ {j : ℤ} {q : ℕ}, side 0 k j → q∈partners j p →
      (p,q)∈hits w ∧ position p q w≤(T:ℤ))
    (late : ∀ {j : ℤ} {q : ℕ}, side m n j → q∈partners j p →
      (p,q)∈hits w ∧ (H:ℤ)<position p q w) :
    ∃ S : Finset ℕ, k*2^501≤S.card ∧ ∀ q∈S, (p,q)∈errors w T H d f := by
  obtain ⟨b,word⟩ := same
  cases verdict : f p ((3*p*p/2)/d) with
  | false =>
    refine ⟨selectedPartners (oneSide b 0 k) p,enough E A pm eFit cap' kp (by omega),?_⟩
    intro q qm
    rw [selectedPartners] at qm
    obtain ⟨j,jm,pr⟩ := mem_biUnion.mp qm
    obtain ⟨range,dir⟩ := bounds eFit jm
    obtain ⟨incl,cost⟩ := early range pr
    exact mem_filter.mpr ⟨incl,by simpa only [word dir pr,verdict,Bool.false_eq_true,if_false] using cost⟩
  | true =>
    refine ⟨selectedPartners (oneSide b m n) p,enough E A pm cn cap' kp lFit,?_⟩
    intro q qm
    rw [selectedPartners] at qm
    obtain ⟨j,jm,pr⟩ := mem_biUnion.mp qm
    obtain ⟨range,dir⟩ := bounds cn jm
    obtain ⟨incl,cost⟩ := late range pr
    exact mem_filter.mpr ⟨incl,by simpa only [word dir pr,verdict,if_true] using cost⟩

private theorem combine {S : Finset (ℕ×ℕ)} {k : ℕ}
    (each : ∀ p∈good, ∃ V : Finset ℕ, k≤V.card ∧ ∀ q∈V,(p,q)∈S) :
    good.card*k≤S.card := by
  classical
  let row (p : ℕ) := S.filter fun z => z.1=p
  have size (p : ℕ) (pm : p∈good) : k≤(row p).card := by
    obtain ⟨V,large,h⟩ := each p pm
    apply large.trans
    exact card_le_card_of_injOn (fun q => (p,q)) (fun q qm => mem_filter.mpr ⟨h q qm,rfl⟩)
      (fun _ _ _ _ e => (Prod.mk.inj e).2)
  have dis : ∀ p∈good, ∀ r∈good, p≠r → Disjoint (row p) (row r) := by
    intro p _ r _ ne
    exact disjoint_left.mpr fun _ l h => ne ((mem_filter.mp l).2.symm.trans (mem_filter.mp h).2)
  calc
    good.card*k = ∑ _p∈good,k := by simp
    _ ≤ ∑ p∈good,(row p).card := sum_le_sum size
    _ = (good.biUnion row).card := (card_biUnion dis).symm
    _ ≤ S.card := card_le_card (biUnion_subset.mpr fun _ _ => filter_subset ..)

private theorem total {S : Finset (ℕ×ℕ)} {k : ℕ} (E : SelbergEstimate) (A : RangeTable) (kp : 0<k)
    (each : ∀ p∈good, ∃ V : Finset ℕ, k*2^501≤V.card ∧ ∀ q∈V,(p,q)∈S) :
    2^1009*(k*2^501)<S.card :=
  (Nat.mul_lt_mul_of_pos_right (good_supply E A) (by positivity)).trans_le (combine each)

/-- On covered products, the top 503 bits cannot distinguish all ranks at
most 2,341 from those above 51,200. -/
theorem narrow (E : SelbergEstimate) (A : RangeTable) (f : ℕ→ℕ→Bool) :
    2^1516<(errors 5 2341 51200 (2^1545) f).card := by
  rw [show (2:ℕ)^1516=2^1009*(64*2^501) by decide +kernel]
  apply total E A (by decide)
  intro p pm
  have anchor := (mem_sdiff.mp (by simpa only [good] using pm)).1
  apply error_row (k:=64) (m:=320) (n:=384) E A pm (le_refl 384)
    (by decide) (by decide) (by decide) (by decide) (FixedRatioProductPrefix.same_503 anchor)
  · intro j q idx qm
    obtain ⟨hit,_,cost⟩ := FixedRatioShiftedMembership.row (L:=0) (T:=2341) anchor qm idx (Or.inl rfl)
      (by decide) (by norm_num [QuotientStripFixedRationalPrimeBand.radius]) (by decide +kernel) (by decide +kernel)
    exact ⟨hit,cost⟩
  · intro j q idx qm
    obtain ⟨hit,cost,_⟩ := FixedRatioShiftedMembership.middle anchor qm idx (Or.inl rfl)
    exact ⟨hit,cost⟩

/-- For the top 501 bits and the wider band, the two rank classes separate
by more than half a million unscreened labels. -/
theorem wide (E : SelbergEstimate) (A : RangeTable) (f : ℕ→ℕ→Bool) :
    2^1517<(errors 15 9363 524288 (2^1547) f).card := by
  rw [show (2:ℕ)^1517=2^1009*(128*2^501) by decide +kernel]
  apply total E A (by decide)
  intro p pm
  have anchor := (mem_sdiff.mp (by simpa only [good] using pm)).1
  apply error_row (k:=128) (m:=1024) (n:=1152) E A pm (le_refl 1152)
    (by decide) (by decide) (by decide) (by decide) (FixedRatioProductPrefix.same_501 anchor)
  · intro j q idx qm
    obtain ⟨hit,_,cost⟩ := FixedRatioShiftedMembership.row (L:=0) (T:=9363) anchor qm idx (Or.inr rfl)
      (by decide) (by norm_num [QuotientStripFixedRationalPrimeBand.radius]) (by decide +kernel) (by decide +kernel)
    exact ⟨hit,cost⟩
  · intro j q idx qm
    obtain ⟨hit,cost,_⟩ := FixedRatioShiftedMembership.late anchor qm idx
    exact ⟨hit,cost⟩

/-- With direct band coverage as the denominator, the extremal
classification mistakes occupy a positive share of the covered inputs. -/
theorem fractions (E : SelbergEstimate) (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    (f : ℕ→ℕ→Bool) :
    (hits 5).card < 700*(errors 5 2341 51200 (2^1545) f).card ∧
    (hits 15).card < 1050*(errors 15 9363 524288 (2^1547) f).card := by
  obtain ⟨d5,d15⟩ := FixedRatioCoveredDenominator.covered A bt
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=1500)
    calc 1500*(hits 5).card < _ := d5
         _ ≤ 1500*(700*2^1516) := by decide +kernel
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (narrow E A f).le)
  · apply Nat.lt_of_mul_lt_mul_left (a:=500)
    calc 500*(hits 15).card < _ := d15
         _ ≤ 500*(1050*2^1517) := by decide +kernel
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (wide E A f).le)

/-- Pairs for which a numerical estimate misses the actual position by
more than the specified additive error. -/
noncomputable def misses (w divisor : ℕ) (e : ℤ) (g : ℕ→ℕ→ℤ) :=
  (hits w).filter fun t => e < |position t.1 t.2 w-g t.1 (t.1*t.2/divisor)|

private theorem mistakes_subset {w l h d : ℕ} {e : ℤ}
    (gap : (l:ℤ)+2*e≤h) (g : ℕ→ℕ→ℤ) :
    errors w l h d (fun p k => decide (g p k≤(l:ℤ)+e)) ⊆ misses w d e g := by
  rintro ⟨p,q⟩ hm
  obtain ⟨inc,wrong⟩ := mem_filter.mp hm
  apply mem_filter.mpr ⟨inc,?_⟩
  change (if decide (g p (p*q/d)≤(l:ℤ)+e) then (h:ℤ)<position p q w
    else position p q w≤(l:ℤ)) at wrong
  change e < |position p q w-g p (p*q/d)|
  by_cases early : g p (p*q/d)≤(l:ℤ)+e
  · simp only [early,decide_true,if_true] at wrong
    exact (show e<position p q w-g p (p*q/d) by omega).trans_le (le_abs_self _)
  · simp only [early,decide_false,Bool.false_eq_true,if_false] at wrong
    exact (show e< -(position p q w-g p (p*q/d)) by omega).trans_le (neg_le_abs _)

/-- Every leading-bit estimate, even with the smaller prime supplied,
misses the true rank by at least 24,430 or 257,463 on the indicated
fractions of directly covered pairs. -/
theorem estimates (E : SelbergEstimate) (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    (g : ℕ→ℕ→ℤ) :
    (hits 5).card<700*(misses 5 (2^1545) 24429 g).card ∧
    (hits 15).card<1050*(misses 15 (2^1547) 257462 g).card := by
  have n := (fractions E A bt (fun p k => decide (g p k≤(2341:ℤ)+24429))).1
  have w := (fractions E A bt (fun p k => decide (g p k≤(9363:ℤ)+257462))).2
  exact ⟨n.trans_le (Nat.mul_le_mul_left _ (card_le_card (mistakes_subset (by decide) g))),
    w.trans_le (Nat.mul_le_mul_left _ (card_le_card (mistakes_subset (by decide) g)))⟩

end PrimeFactors.FixedRatioPrefixPrediction
