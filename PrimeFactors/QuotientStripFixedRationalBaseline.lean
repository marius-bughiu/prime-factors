import PrimeFactors.QuotientStripFixedRationalPrimeBand
import PrimeFactors.CrowdingOrdinarySeparation

/-!
# Ordinary Fermat midpoint cost on the fixed 3:2 band

The ordinary search visits consecutive integer midpoints from the ceiling
square root. The comparisons below count increments before its first square
on the same prime pairs as the fixed `(3,2)` trace bound. Population estimates
are unnecessary for this per-input comparison.
-/

namespace PrimeFactors.QuotientStripFixedRationalBaseline
open Finset QuotientStripFixedRationalPrimeBand
set_option exponentiation.threshold 4096
attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes hits

/-- A coarser ratio window suffices for the distance estimate. The integer
above `123p/100` bounds the ceiling square root because `1.23² > 1.501`. -/
theorem coarse_distance {p q : ℕ} (size : 2^1023≤p)
    (low : 1499*p≤1000*q) (high : 1000*q≤1501*p) :
    2^1017<(p+q)/2-ceilSqrt (p*q) := by
  let u := (123*p)/100+1
  have round : 123*p≤100*u ∧ 100*u≤123*p+100 := by dsimp [u]; omega
  have n : p*q≤u^2 := by
    have sq := Nat.pow_le_pow_left round.1 2
    nlinarith only [sq,Nat.mul_le_mul_left p high,Nat.zero_le (p^2)]
  have root := ceilSqrt_le_iff.mpr n
  omega

/-- For two ordered odd primes the midpoint of their sum is the first
ordinary difference of squares. -/
theorem first_square {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p<q)
    (op : Odd p) (oq : Odd q) :
    IsSquare (((p+q)/2)^2-p*q) ∧
    ∀ m : ℕ, ceilSqrt (p*q)≤m → m<(p+q)/2 → ¬IsSquare (m^2-p*q) := by
  obtain ⟨s,ps⟩ := op
  obtain ⟨t,qt⟩ := oq
  let M := (p+q)/2
  let d := (q-p)/2
  have sum : 2*M=p+q := by dsimp [M]; omega
  have gap : d+p=M ∧ M+d=q := by dsimp [d,M]; omega
  have mid : M^2=p*q+d^2 := by rw [←gap.2,←gap.1]; ring
  refine ⟨⟨d,?_⟩,?_⟩
  · change M^2-p*q=d*d
    rw [mid,Nat.add_sub_cancel_left,pow_two]
  · intro m start early square
    obtain ⟨v,part⟩ := square
    have lower := ceilSqrt_le_iff.mp start
    have whole := Nat.sub_add_cancel lower
    rw [part] at whole
    have scaled : (2*m)^2=4*(p*q)+(2*v)^2 := by nlinarith only [whole]
    rcases CrowdingOrdinarySeparation.ordinary_square hp hq scaled with same|trivial
    · change m<M at early
      omega
    · have bound : p+q≤p*q := by
        have x := Nat.mul_le_mul_right q hp.two_le
        have y := Nat.mul_le_mul_left p hq.two_le
        omega
      change m<M at early
      omega

/-- Every pair in the wider fixed band needs more than `2^1017` ordinary
midpoint increments before the first successful square test. -/
theorem ordinary_first {p q : ℕ} (mem : (p,q)∈hits 15) :
    2^1017<(p+q)/2-ceilSqrt (p*q) ∧ IsSquare (((p+q)/2)^2-p*q) ∧
    ∀ m : ℕ, ceilSqrt (p*q)≤m → m<(p+q)/2 → ¬IsSquare (m^2-p*q) := by
  obtain ⟨eligible,hlo,hhi⟩ := mem_hits.mp mem
  obtain ⟨hp,hq,pq,_,_⟩ := hit_spec mem
  rw [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter] at eligible
  have pm := (MixedPrefixSample.mem_ordered.mp eligible.1).1
  rw [MixedPrefixSample.primes,mem_filter,mem_Ico] at pm
  have size : 2^1023≤p := pm.1.1
  have pos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have small : radius 15≤1/1000 := by norm_num [radius]
  have lowR : 1499*(p:ℝ)≤1000*q := by
    have l := (le_div_iff₀ pos).mp hlo
    nlinarith only [l,mul_le_mul_of_nonneg_right small pos.le]
  have highR : 1000*(q:ℝ)≤1501*p := by
    have h := (div_le_iff₀ pos).mp hhi
    nlinarith only [h,mul_le_mul_of_nonneg_right small pos.le]
  exact ⟨coarse_distance size (by exact_mod_cast lowR) (by exact_mod_cast highR),
    first_square hp hq pq (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega))⟩

/-- On exactly the same inputs, the true weighted sum belongs to a fixed
public enclosure of at most 1,843,200 integer labels. -/
theorem comparison {p q : ℕ} (mem : (p,q)∈hits 15) :
    ((3*p+2*q:ℕ):ℤ)∈labels (p*q) 15 ∧ (labels (p*q) 15).card≤1843200 ∧
    2^1017<(p+q)/2-ceilSqrt (p*q) := by
  obtain ⟨hp,hq,_,_,upper⟩ := hit_spec mem
  exact ⟨true_label (le_refl 15) mem,(label_limits (Nat.mul_pos hp.pos hq.pos) upper).1,
    (ordinary_first mem).1⟩

end PrimeFactors.QuotientStripFixedRationalBaseline
