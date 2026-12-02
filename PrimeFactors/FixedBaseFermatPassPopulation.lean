import PrimeFactors.RationalFermatPassPopulation

/-! An upper bound for balanced products passing Fermat's congruence in one
fixed base. Small common predecessor gcds restrict both primes to divisors of
a single exponential integer, while large gcds have a separate finite tail. -/
namespace PrimeFactors.FixedBaseFermatPassPopulation

open Finset MixedPrefixSample

set_option exponentiation.threshold 8192

/-- All eligible prime pairs passing the ordinary Fermat test at this fixed base. -/
noncomputable def passes (a : ℕ) := eligible.filter fun z =>
  a^(z.1*z.2-1) ≡ 1 [MOD z.1*z.2]

private theorem denominator_one (a : ℕ) : RationalFermatPassPopulation.passes a 1 = passes a := by
  simp only [RationalFermatPassPopulation.passes,passes,one_pow]

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes

/-- All the specified bases share the same large-gcd tail. The small-gcd
part contributes at most one copy of the Mersenne-type bound per base. -/
theorem menu_count (A : Finset ℕ) {B T : ℕ}
    (bounds : ∀ a∈A, 1<a ∧ a≤2^B ∧ a≤X) :
    (A.biUnion passes).card ≤ A.card*(T*(B*T/1023)^2) + (CommonPredecessorTail.exceptional T).card := by
  have h := RationalFermatPassPopulation.menu_count A id (fun _ => 1) (B:=B) (T:=T) (by
    intro a ha
    exact ⟨Nat.zero_lt_one,bounds a ha⟩)
  simpa only [id_eq,denominator_one] using h

/-- The specialization to one supplied base. -/
theorem count {a B T : ℕ} (lo : 1<a) (bits : a≤2^B) (small : a≤X) :
    (passes a).card ≤ T*(B*T/1023)^2 + (CommonPredecessorTail.exceptional T).card := by
  have h := menu_count ({a}:Finset ℕ) (T:=T) (B:=B) (by simpa using And.intro lo (And.intro bits small))
  simpa only [singleton_biUnion,card_singleton,one_mul] using h

private theorem normalize {s t n : ℕ} (bound : s ≤ 2^516*(1*(2^516)/1023)^2+t)
    (tail : 2^516*t ≤ (2^1023)^2) (den : 2^2046<21000000*n) : 2^491*s < n := by
  have tailCap : t ≤ 2^1530 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^516) _ (by positivity)
    exact tail.trans_eq (by decide +kernel)
  have scaled := Nat.mul_le_mul_left (21000000*2^491) (bound.trans (Nat.add_le_add_left tailCap _))
  have budget : (21000000*2^491) * (2^516*(1*(2^516)/1023)^2 + 2^1530) ≤ 2^2046 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (scaled.trans budget).trans_lt den

private theorem tail_pow (k : ℕ) :
    2^(k+1)*(CommonPredecessorTail.exceptional (2^(k+1))).card ≤ (2^1023)^2 := by
  rw [pow_succ,Nat.mul_comm (2^k)]
  exact CommonPredecessorTail.tail _ (pow_pos (by decide) _)

private theorem two_le_X : 2≤X := by decide +kernel

private theorem tail_eq {k m : ℕ} (hm : k+1=m) :
    2^m*(CommonPredecessorTail.exceptional (2^m)).card ≤ (2^1023)^2 :=
  hm ▸ tail_pow k

private theorem fixed_two_count : (passes 2).card ≤
    2^516*(1*(2^516)/1023)^2 + (CommonPredecessorTail.exceptional (2^516)).card :=
  count (a:=2) (B:=1) (T:=2^516) (by decide) (by decide) two_le_X

private theorem fixed_two_tail :
    2^516*(CommonPredecessorTail.exceptional (2^516)).card ≤ (2^1023)^2 :=
  tail_eq (k:=515) (by decide)

/-- Fewer than one in 2^491 eligible products passes Fermat in the fixed base
two. There is no random-base assumption or distributional hypothesis. -/
theorem base_two : 2^491*(passes 2).card < eligible.card :=
  normalize (s:=(passes 2).card) (t:=(CommonPredecessorTail.exceptional (2^516)).card)
    (n:=eligible.card) fixed_two_count fixed_two_tail ChebyshevPrimeSample.eligible_count

private theorem normalize_menu {s t n : ℕ} (bound : s ≤ 65535*(2^510*(16*(2^510)/1023)^2)+t)
    (tail : 2^510*t ≤ (2^1023)^2) (den : 2^2046<21000000*n) : 2^485*s < n := by
  have tailCap : t ≤ 2^1536 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^510) _ (by positivity)
    exact tail.trans_eq (by decide +kernel)
  have scaled := Nat.mul_le_mul_left (21000000*2^485) (bound.trans (Nat.add_le_add_left tailCap _))
  have budget : (21000000*2^485) * (65535*(2^510*(16*(2^510)/1023)^2) + 2^1536) ≤ 2^2046 :=
    by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (scaled.trans budget).trans_lt den

private theorem fixed_menu_count : ((Icc 2 65536).biUnion passes).card ≤
    65535*(2^510*(16*(2^510)/1023)^2)+(CommonPredecessorTail.exceptional (2^510)).card := by
  have bound : 65536≤X := by decide +kernel
  have h := menu_count (Icc 2 65536) (B:=16) (T:=2^510) (by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    exact ⟨lo,hi.trans (by decide),hi.trans bound⟩)
  rwa [Nat.card_Icc,show 65536+1-2=65535 by decide] at h

/-- Even allowing all bases from two through 65,536 on each input, fewer
than one in 2^485 eligible products has a passing base in the menu. -/
theorem all_small_bases :
    2^485*((Icc 2 65536).biUnion passes).card < eligible.card :=
  normalize_menu (s:=((Icc 2 65536).biUnion passes).card)
    (t:=(CommonPredecessorTail.exceptional (2^510)).card) (n:=eligible.card) fixed_menu_count
    (tail_eq (k:=509) (m:=510) (by decide)) ChebyshevPrimeSample.eligible_count

end PrimeFactors.FixedBaseFermatPassPopulation
