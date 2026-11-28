import PrimeFactors.PlantedHeightExample
import PrimeFactors.QuotientStripFixedRationalPrimeBand
import PrimeFactors.PartialOrder
import Mathlib.Tactic.ReduceModChar

/-!
# Two certified products in the fixed 3:2 band

The public benchmark fixtures `guided-pair-planted-2048` and
`interior-prime-family-2048` each supply one distinct pair. Their four
primality checks use a power-of-two order certificate and kernel-checked
modular exponentiation. The population result has no analytic premise.
-/
namespace PrimeFactors.FixedRatioBandExamples

open Finset MixedPrefixSample QuotientStripFixedRationalPrimeBand
open PlantedHeightExample (smallerFactor largerFactor)

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- The two primes recorded in `benchmarks/interior-prime-family.json`,
written in terms of the fixture's public construction grid. -/
def interiorSmaller : ℕ := 159*2^1016 + 219*2^512 + 1
def interiorLarger : ℕ := 477*2^1015 + 567*2^512 + 1

private theorem certify (n g : ℕ) (size : 1<n ∧ n≤(2^512)^2)
    (unit : Nat.Coprime ((-1-1 : ZMod n).val) n)
    (power : (g : ZMod n)^(((n-1)/2^512)*2^511) = -1) : n.Prime := by
  let z : ZMod n := (g : ZMod n)^((n-1)/2^512)
  have half : z^(2^511) = -1 := by simpa only [z,←pow_mul] using power
  apply prime_of_partial_order_cover z size.1 (by positivity : 0<(2:ℕ)^512) size.2 (ps:=[2])
  · simpa only [mul_one] using Covers.cons (n:=1) 512 Nat.prime_two covers_one
  · rw [show (2:ℕ)^512=2^511*2 by decide +kernel,pow_mul,half]
    norm_num
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rwa [show (2:ℕ)^512/2=2^511 by decide +kernel,half]

private theorem fixture_primes :
    smallerFactor.Prime ∧ largerFactor.Prime ∧ interiorSmaller.Prime ∧ interiorLarger.Prime := by
  refine ⟨certify _ 7 (by decide +kernel) (by decide +kernel) ?_,
    certify _ 7 (by decide +kernel) (by decide +kernel) ?_,
    certify _ 17 (by decide +kernel) (by decide +kernel) ?_,
    certify _ 7 (by decide +kernel) (by decide +kernel) ?_⟩ <;>
    simp only [smallerFactor,largerFactor,interiorSmaller,interiorLarger] <;> reduce_mod_char

attribute [local irreducible] hits eligible primes sample ordered

private theorem eligible_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (size : X≤p ∧ p<q ∧ q<2*X ∧ 2*X^2≤p*q) : (p,q)∈eligible := by
  obtain ⟨pl,pq,qh,prod⟩ := size
  have member {n : ℕ} (bounds : X≤n ∧ n<2*X) (prime : n.Prime) : n∈primes := by
    rw [primes]
    exact mem_filter.mpr ⟨mem_Ico.mpr bounds,prime⟩
  rw [eligible,sample]
  exact mem_filter.mpr ⟨mem_ordered.mpr
    ⟨member ⟨pl,pq.trans qh⟩ hp,member ⟨pl.trans pq.le,qh⟩ hq,pq.ne,prod,trivial⟩,pq⟩

/-- Both previously constructed pairs lie in the narrower band. -/
theorem narrow_examples :
    (smallerFactor,largerFactor)∈hits 5 ∧ (interiorSmaller,interiorLarger)∈hits 5 := by
  obtain ⟨hp,hq,hr,hs⟩ := fixture_primes
  constructor
  · refine mem_hits.mpr ⟨eligible_pair hp hq (by decide +kernel),?_⟩
    norm_num [Set.mem_Icc,radius,smallerFactor,largerFactor]
  · refine mem_hits.mpr ⟨eligible_pair hr hs (by decide +kernel),?_⟩
    norm_num [Set.mem_Icc,radius,interiorSmaller,interiorLarger]

/-- Counting the same two distinct witnesses in each band gives a finite,
unconditional lower bound for each hit population. -/
theorem two_in_each : 2≤(hits 5).card ∧ 2≤(hits 15).card := by
  classical
  obtain ⟨hm,hn⟩ := narrow_examples
  have ne : (smallerFactor,largerFactor)≠(interiorSmaller,interiorLarger) := by decide +kernel
  have narrow := Finset.one_lt_card.mpr ⟨_,hm,_,hn,ne⟩
  have inc : hits 5 ⊆ hits 15 := by
    intro ⟨p,q⟩ member
    obtain ⟨el,lo,hi⟩ := mem_hits.mp member
    exact mem_hits.mpr ⟨el,(by norm_num [radius] : (3:ℝ)/2-radius 15≤3/2-radius 5).trans lo,
      hi.trans (by norm_num [radius])⟩
  exact ⟨narrow,narrow.trans_le (card_le_card inc)⟩

end PrimeFactors.FixedRatioBandExamples
