import PrimeFactors.SignedCrossedGroupPopulation
import PrimeFactors.SignedMaskRunCount

/-! # Frequency of factors supported on two residue classes

Both the residue class and the stride may be different for each prime.
The promise concerns the canonical word of the hidden prime, independently
of what a quadratic readout happens to return on the public product. -/
namespace PrimeFactors.SignedTwoClassPopulation
open Finset SignedBinaryWeight MixedPrefixSample SignedMaskEncoding
open private PrimeFactors.SignedMaskEncoding.split_value PrimeFactors.SignedMaskEncoding.lower_sum
  PrimeFactors.SignedMaskEncoding.signedTrit PrimeFactors.SignedMaskEncoding.trit from PrimeFactors.SignedMaskEncoding
open private PrimeFactors.SignedCrossedGroupPopulation.pairs_size from PrimeFactors.SignedCrossedGroupPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def accepts (d r i : ℕ) : Bool := decide (i%d=0 ∨ i%d=r)
def Source (d p : ℕ) : Prop := ∃ r : ℕ, 0<r ∧ r<d ∧ ∀ x∈target p, accepts d r x.1=true

private noncomputable def localPrimes (d r : ℕ) :=
  primes.filter fun p => ∀ x∈target p, x.1<1024 → accepts d r x.1=true

private noncomputable def L (f : ℕ→Bool) (z : ↥(lowPositions f)→Fin 3) : ℤ :=
  ∑ i : ↥(lowPositions f), PrimeFactors.SignedMaskEncoding.signedTrit (z i)*2^i.val

private theorem residue (f : ℕ→Bool) (p : ℕ) (inside : ∀ x∈target p, x.1<1024 → f x.1=true) :
    (p:ℤ) ≡ L f (code f p).2 [ZMOD 2^1024] := by
  have split := PrimeFactors.SignedMaskEncoding.split_value (fun _=>true) (target p)
  simp only [List.filter_true,(target_spec p).1] at split
  have keep : ((target p).filter fun x => decide (x.1∈lowPositions (fun _=>true))) =
      ((target p).filter fun x => decide (x.1∈lowPositions f)) := by
    apply List.filter_congr
    intro x hx
    by_cases small : x.1<1024
    · simp [lowPositions,small,inside x hx small]
    · simp [lowPositions,small]
  rw [keep] at split
  have exactLow : L f (code f p).2 = value ((target p).filter fun x => decide (x.1∈lowPositions f)) := by
    change (∑ i : ↥(lowPositions f), PrimeFactors.SignedMaskEncoding.signedTrit
      (PrimeFactors.SignedMaskEncoding.trit (target p) i.val)*(2:ℤ)^i.val)=_
    rw [Finset.sum_coe_sort (lowPositions f) (fun i => PrimeFactors.SignedMaskEncoding.signedTrit
      (PrimeFactors.SignedMaskEncoding.trit (target p) i)*(2:ℤ)^i)]
    exact PrimeFactors.SignedMaskEncoding.lower_sum _ _ (target_distinct p)
  rw [exactLow]
  apply Int.modEq_iff_dvd.mpr
  rw [split]; simp

private theorem inject {d r : ℕ} : Set.InjOn (fun p => (code (accepts d r) p).2) (localPrimes d r) := by
  intro p hp q hq eq
  obtain ⟨pm,pi⟩ := mem_filter.mp hp
  obtain ⟨qm,qi⟩ := mem_filter.mp hq
  have ep := residue _ p pi
  have eq' := residue _ q qi
  change (code (accepts d r) p).2=(code (accepts d r) q).2 at eq
  rw [eq] at ep
  have modEq := ep.trans eq'.symm
  have bounds {n : ℕ} (mem : n∈primes) : (n:ℤ)<2^1024 := by
    rw [primes,mem_filter,mem_Ico] at mem
    exact_mod_cast (mem.1.2.trans_eq (by decide +kernel) : n<2^1024)
  change (p:ℤ)%(2^1024)=(q:ℤ)%(2^1024) at modEq
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (bounds pm),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (bounds qm)] at modEq
  exact_mod_cast modEq

private theorem raw_count (d r : ℕ) : (localPrimes d r).card≤3^(lowPositions (accepts d r)).card := by
  simpa only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    (card_le_card_of_injOn (t:=univ) _ (fun _ _=>mem_univ _) (inject (d:=d) (r:=r)))

/-- Two-state recurrence for the specific residue predicate. Its membership
tests use modular arithmetic directly instead of constructing a large finset. -/
private def steps (d r : ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | j+1 => let z := steps d r j
           if accepts d r j then (z.1+2*z.2,z.1) else (z.1,z.1)

private theorem steps_spec (d r j : ℕ) (limit : j≤1024) :
    SignedMaskRunCount.counts (lowPositions (accepts d r)) j=steps d r j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have below : j<1024 := by omega
    rw [SignedMaskRunCount.counts,ih (by omega),steps]
    cases h : accepts d r j <;> simp [lowPositions,h,below]; rfl

private theorem run_count (d r : ℕ) : (localPrimes d r).card≤(steps d r 1024).1 := by
  let f := accepts d r
  let image := (localPrimes d r).image (fun n => (code f n).2)
  have size : image.card=(localPrimes d r).card := card_image_of_injOn inject
  rw [←size,←steps_spec d r 1024 le_rfl]
  apply SignedMaskRunCount.count_le (filter_subset ..) image
  intro z hz
  obtain ⟨n,_,rfl⟩ := mem_image.mp hz
  exact SignedMaskRunCount.code_separated _ _

private theorem positions (d r : ℕ) :
    (lowPositions (accepts d r)).card≤2*(1023/d+1) := by
  let R := range (1023/d+1)
  have sub : lowPositions (accepts d r)⊆R.image (fun i=>d*i) ∪ R.image (fun i=>r+d*i) := by
    intro i hi
    obtain ⟨small,kept⟩ := mem_filter.mp hi
    have low := mem_range.mp small
    have j : i/d∈R := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show i≤1023 by omega)))
    have eq := Nat.mod_add_div i d
    rcases (of_decide_eq_true kept : i%d=0 ∨ i%d=r) with h|h
    · exact mem_union_left _ (mem_image.mpr ⟨_,j,by omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,j,by omega⟩)
  have cap := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  simpa only [R,card_range,two_mul] using cap

private theorem concrete :
    (steps 3 1 1024).1=3*5^341 ∧ (steps 3 2 1024).1=3*5^341 ∧
    (steps 4 1 1024).1=5^256 ∧ (steps 4 3 1024).1=9*5^255 := by decide +kernel

open private PrimeFactors.SingleBasePopulation.eligible_props from PrimeFactors.SingleBasePopulation

private noncomputable def fixed (d : ℕ) := (Ico 1 d).biUnion (localPrimes d)
private noncomputable def third := localPrimes 3 1 ∪ localPrimes 3 2
private noncomputable def fourth := localPrimes 4 1 ∪ localPrimes 4 3
private noncomputable def tail := (Icc 5 1024).biUnion
  (fun d : ℕ => (range 1025).biUnion (localPrimes d))
private noncomputable def allPool := SignedGridPrimePopulation.gridPrimes ∪ (third ∪ (fourth ∪ tail))

private theorem fixed32 : (fixed 32).card ≤ 31*3^64 := by
  apply (card_biUnion_le_card_mul _ _ (n:=3^64) ?_).trans (by decide)
  intro r _
  exact (raw_count 32 r).trans (Nat.pow_le_pow_right (by decide) (positions 32 r))

private theorem smallPools : third.card≤6*5^341 ∧ fourth.card≤5^256+9*5^255 := by
  obtain ⟨a,b,c,e⟩ := concrete
  exact ⟨(card_union_le ..).trans ((Nat.add_le_add ((run_count 3 1).trans_eq a)
    ((run_count 3 2).trans_eq b)).trans_eq (by ring)),
    (card_union_le ..).trans (Nat.add_le_add ((run_count 4 1).trans_eq c) ((run_count 4 3).trans_eq e))⟩

private theorem tailSize : tail.card≤1020*1025*3^410 := by
  unfold tail
  have bound := card_biUnion_le_card_mul (Icc 5 1024)
    (fun d : ℕ => (range 1025).biUnion (localPrimes d)) (n:=1025*3^410) (by
      intro d hd
      have low := (mem_Icc.mp hd).1
      have quot : 1023/d≤1023/5 := Nat.div_le_div_left low (by decide)
      apply (card_biUnion_le_card_mul (range 1025) (localPrimes d) (n:=3^410) ?_).trans (by rw [card_range])
      intro r _
      exact (raw_count d r).trans (Nat.pow_le_pow_right (by decide)
        ((positions d r).trans (by omega))))
  rw [Nat.card_Icc] at bound
  exact bound.trans_eq (by ring)

private theorem clamp {d r i : ℕ} (low : i<1024) (lt : r<d) :
    accepts (min d 1024) (min r 1024) i=accepts d r i := by
  by_cases le : d≤1024
  · rw [min_eq_left le,min_eq_left (by omega : r≤1024)]
  · rw [min_eq_right (by omega : 1024≤d)]
    simp only [accepts,Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt (by omega : i<d)]
    by_cases small : r≤1024
    · rw [min_eq_left small]
    · rw [min_eq_right (by omega : 1024≤r)]
      simp [show i≠1024 by omega,show i≠r by omega]

attribute [local irreducible] primes MixedPrefixSample.ordered MixedPrefixSample.eligible

private theorem atThree {p : ℕ} (hp : p∈primes) (hit : Source 3 p) : p∈third := by
  obtain ⟨r,lo,hi,legal⟩ := hit
  have here : p∈localPrimes 3 r := mem_filter.mpr ⟨hp,fun x hx _=>legal x hx⟩
  rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
  · exact mem_union_left _ here
  · exact mem_union_right _ here

private theorem inside {d p : ℕ} (low : 3≤d) (hp : p∈primes) (hit : Source d p) : p∈allPool := by
  by_cases d3 : d=3
  · subst d
    exact mem_union_right _ (mem_union_left _ (atThree hp hit))
  obtain ⟨r,lo,hi,legal⟩ := hit
  by_cases d4 : d=4
  · subst d
    have here : p∈localPrimes 4 r := mem_filter.mpr ⟨hp,fun x hx _=>legal x hx⟩
    rcases (show r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_union_left _ here)))
    · apply mem_union_left
      rw [SignedGridPrimePopulation.gridPrimes,mem_filter]
      refine ⟨hp,2,le_rfl,?_⟩
      intro x hx
      have := (of_decide_eq_true (legal x hx) : x.1%4=0 ∨ x.1%4=2)
      omega
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ (mem_union_right _ here)))
  · apply mem_union_right
    apply mem_union_right
    apply mem_union_right
    rw [tail,mem_biUnion]
    refine ⟨min d 1024,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    rw [mem_biUnion]
    refine ⟨min r 1024,mem_range.mpr (by omega),mem_filter.mpr ⟨hp,?_⟩⟩
    intro x hx width
    rw [clamp width hi]
    exact legal x hx

/-- Uniformly sampled distinct same-width primes in increasing order, conditioned on a
full 2048-bit product. Each prime may use its own second residue. -/
noncomputable def fixedHits (d : ℕ) := eligible.filter fun z => Source d z.1 ∧ Source d z.2
/-- Each prime can additionally choose its own stride. -/
noncomputable def anyHits := eligible.filter fun z =>
  (∃ d, 3≤d ∧ Source d z.1) ∧ (∃ d, 3≤d ∧ Source d z.2)

private def total := SignedGridPrimePopulation.capacity+6*5^341+
  (5^256+9*5^255)+1020*1025*3^410

attribute [local irreducible] fixedHits anyHits localPrimes

private theorem population (P : Finset ℕ) (n d : ℕ) (cap : P.card≤n)
    (here : ∀ p∈primes, Source d p → p∈P) : (fixedHits d).card≤n.choose 2 := by
  apply PrimeFactors.SignedCrossedGroupPopulation.pairs_size _ _ _ cap
  intro z hz
  rw [fixedHits,mem_filter] at hz
  obtain ⟨pair,p,q⟩ := hz
  obtain ⟨first,last,lt⟩ := PrimeFactors.SingleBasePopulation.eligible_props pair
  exact ⟨here _ first p,here _ last q,lt⟩

private theorem allSize : anyHits.card≤total.choose 2 := by
  have cap : allPool.card≤total := by
    have tail' := (card_union_le fourth tail).trans (Nat.add_le_add smallPools.2 tailSize)
    have rest := (card_union_le third _).trans (Nat.add_le_add smallPools.1 tail')
    exact ((card_union_le ..).trans (Nat.add_le_add SignedGridPrimePopulation.single rest)).trans_eq
      (by simp only [total,Nat.add_assoc])
  apply PrimeFactors.SignedCrossedGroupPopulation.pairs_size _ _ _ cap
  intro z hz
  rw [anyHits,mem_filter] at hz
  obtain ⟨pair,⟨d,hd,p⟩,⟨e,he,q⟩⟩ := hz
  obtain ⟨first,last,lt⟩ := PrimeFactors.SingleBasePopulation.eligible_props pair
  exact ⟨inside hd first p,inside he last q,lt⟩

private theorem normalize {n k t : ℕ} (size : t≤n.choose 2)
    (price : 21000000*(2^k*n.choose 2)≤2^2046) : 2^k*t<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt
    (price.trans_lt ChebyshevPrimeSample.eligible_count)

/-- Two arbitrary signed classes per factor at stride 32, including the units class. -/
theorem stride32 : 2^1809*(fixedHits 32).card<eligible.card := by
  apply normalize (n:=31*3^64)
  · apply population _ _ _ fixed32
    intro p hp h
    obtain ⟨r,lo,hi,legal⟩ := h
    exact mem_biUnion.mpr ⟨r,mem_Ico.mpr ⟨lo,hi⟩,(by rw [localPrimes,mem_filter]; exact ⟨hp,fun x hx _=>legal x hx⟩)⟩
  · rw [Nat.choose_two_right]; decide +kernel

/-- At stride three both possible nonadjacent-word counts are 3·5^341. -/
theorem stride3 : 2^433*(fixedHits 3).card<eligible.card := by
  apply normalize (population _ _ _ smallPools.1 fun _ hp hit=>atThree hp hit)
  rw [Nat.choose_two_right]; decide +kernel

/-- A union over all strides, without requiring the same stride for the two primes. -/
theorem all_strides : 2^402*anyHits.card<eligible.card := by
  apply normalize allSize
  rw [Nat.choose_two_right]; decide +kernel

end PrimeFactors.SignedTwoClassPopulation
