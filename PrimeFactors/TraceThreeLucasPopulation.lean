import PrimeFactors.TraceThreeLucasRank
import PrimeFactors.RationalFermatPassPopulation

/-! Rarity of the ordinary fixed-parameter Lucas congruence with (P,Q)=(3,1)
among the repository's full-width semiprimes. -/
namespace PrimeFactors.TraceThreeLucasPopulation

open Finset MixedPrefixSample TraceThreeLucasRank
open private mem_primes from PrimeFactors.MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private largeDivisors divisor_budget from PrimeFactors.RationalFermatPassPopulation

set_option exponentiation.threshold 8192

/-- All eligible prime pairs whose public product passes the scalar Lucas test. -/
noncomputable def passes := eligible.filter fun z =>
  z.1*z.2 ∣ term (TraceThreeLucasRank.index (z.1*z.2))

private def g (z : ℕ×ℕ) := (TraceThreeLucasRank.index z.1).gcd (TraceThreeLucasRank.index z.2)
private noncomputable def large (T : ℕ) := eligible.filter fun z => T<g z

private theorem mem_large {T : ℕ} {z : ℕ×ℕ} : z∈large T ↔ z∈eligible ∧ T<g z := mem_filter
private theorem mem_passes {z : ℕ×ℕ} : z∈passes ↔ z∈eligible ∧ z.1*z.2 ∣ term (TraceThreeLucasRank.index (z.1*z.2)) := mem_filter

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes large passes

private theorem x_big : 5<X := by decide +kernel

private theorem index_bounds {n : ℕ} (p : n∈primes) : 0<TraceThreeLucasRank.index n ∧ TraceThreeLucasRank.index n≤2*X := by
  obtain ⟨⟨lo,hi⟩,_⟩ := mem_primes.mp p
  have h := x_big
  unfold TraceThreeLucasRank.index
  split <;> omega

private theorem raw_tail (T U : ℕ) (tp : 0<T) :
    let box := ((Icc 1 U) ×ˢ (Icc 1 U)).filter fun z : ℕ×ℕ => T<z.1.gcd z.2
    T*box.card ≤ U^2 := by
  dsimp only
  apply CommonPredecessorTail.image_tail id tp
  intro z hz
  obtain ⟨pair,large⟩ := mem_filter.mp hz
  obtain ⟨x,y⟩ := mem_product.mp pair
  exact ⟨z.1,z.2,rfl,(mem_Icc.mp x).1,(mem_Icc.mp x).2,(mem_Icc.mp y).1,(mem_Icc.mp y).2,large⟩

private noncomputable def rawBox (U T : ℕ) := ((Icc 1 U) ×ˢ (Icc 1 U)).filter fun z : ℕ×ℕ => T<z.1.gcd z.2
private noncomputable def restorePair (z : ℕ×ℕ) := ({z.1+1,z.1-1}:Finset ℕ) ×ˢ ({z.2+1,z.2-1}:Finset ℕ)

private theorem mem_rawBox {U T x y : ℕ} (a : 0<x ∧ x≤U) (b : 0<y ∧ y≤U) (h : T<x.gcd y) : (x,y)∈rawBox U T :=
  mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr a,mem_Icc.mpr b⟩,h⟩

attribute [local irreducible] rawBox restorePair

private theorem neighbors {n : ℕ} (np : 0<n) : n∈({TraceThreeLucasRank.index n+1,TraceThreeLucasRank.index n-1}:Finset ℕ) := by
  rw [mem_insert,mem_singleton,TraceThreeLucasRank.index]
  split <;> omega

/-- Each pair of shifted predecessors/successors has at most four preimages,
covering both local Jacobi signs independently. -/
theorem signed_tail (T : ℕ) (tp : 0<T) : T*(large T).card ≤ 4*(2*X)^2 := by
  let U := 2*X
  let box := rawBox U T
  let restore := restorePair
  have size (z : ℕ×ℕ) : (restore z).card≤4 := by
    simp only [restore,restorePair,card_product]
    exact Nat.mul_le_mul (card_le_two) (card_le_two)
  have sub : large T ⊆ box.biUnion restore := by
    intro z hz
    obtain ⟨elig,over⟩ := (mem_large (T:=T) (z:=z)).mp hz
    obtain ⟨pm,qm,_⟩ := eligible_props elig
    have pb := index_bounds pm; have qb := index_bounds qm
    have good : (TraceThreeLucasRank.index z.1,TraceThreeLucasRank.index z.2)∈box :=
      mem_rawBox pb qb over
    apply mem_biUnion.mpr
    refine ⟨_,good,?_⟩
    simp only [restore,restorePair]
    exact mem_product.mpr ⟨neighbors (prime_props pm).2.2.pos,neighbors (prime_props qm).2.2.pos⟩
  have reach : (large T).card≤4*box.card := by
    calc
      _ ≤ _ := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _z∈box,4 := sum_le_sum fun z _=>size z
      _ = _ := by simp [Nat.mul_comm]
  calc
    _ ≤ T*(4*box.card) := Nat.mul_le_mul_left _ reach
    _ = 4*(T*box.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 4 (by simpa only [box,rawBox] using raw_tail T U tp)

private theorem lucas_divisor_count {j : ℕ} (jp : 0<j) :
    (largeDivisors (term j)).card ≤ 2*j/1023 := by
  obtain ⟨pos,size⟩ := term_size jp
  -- Apply the existing general prime-factor packing bound at exponent one
  -- to (term j + 1) − 1. Its growth comes from the Lucas recurrence.
  simpa only [pow_one, one_pow, Nat.add_sub_cancel, mul_one] using
    (divisor_budget (a:=term j+1) (b:=1) (B:=2*j) (e:=1) (by decide) (by omega) size (by decide))

private theorem small_count (T : ℕ) : (passes \ large T).card≤T*(2*T/1023)^2 := by
  let box (d : ℕ) := (largeDivisors (term d)) ×ˢ (largeDivisors (term d))
  have sub : passes \ large T ⊆ (Icc 1 T).biUnion box := by
    intro z hz
    obtain ⟨hit,notLarge⟩ := mem_sdiff.mp hz
    obtain ⟨elig,test⟩ := mem_passes.mp hit
    obtain ⟨pm,qm,lt⟩ := eligible_props elig
    obtain ⟨pl,_,pp⟩ := prime_props pm
    obtain ⟨ql,_,qp⟩ := prime_props qm
    have minp := x_big
    have cap : g z≤T := not_lt.mp fun high => notLarge (mem_large.mpr ⟨elig,high⟩)
    have gp : 0<g z := Nat.gcd_pos_of_pos_left _ (index_bounds pm).1
    have div := common_term pp qp lt.ne (by omega) (by omega) test
    have nz := (term_size gp).1.ne'
    refine mem_biUnion.mpr ⟨g z,mem_Icc.mpr ⟨gp,cap⟩,mem_product.mpr ⟨?_,?_⟩⟩
    · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_mul_right ..).trans div,nz⟩,by omega⟩
    · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_mul_left ..).trans div,nz⟩,by omega⟩
  apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _d∈Icc 1 T,(2*T/1023)^2 := by
      apply sum_le_sum
      intro d hd
      rw [show (box d).card=(largeDivisors (term d)).card^2 by simp [box,sq]]
      exact Nat.pow_le_pow_left ((lucas_divisor_count (mem_Icc.mp hd).1).trans
        (Nat.div_le_div_right (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2))) 2
    _ = _ := by simp [Nat.card_Icc]

private theorem split_count (T : ℕ) :
    passes.card≤T*(2*T/1023)^2+(large T).card := by
  have sub : passes ⊆ (passes \ large T) ∪ large T := by
    intro z hz
    by_cases h : z∈large T
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (small_count T) _))

private theorem normalize {s t n : ℕ} (bound : s≤2^517*((2*(2^517))/1023)^2+t)
    (tail : 2^517*t ≤ 4*(2*X)^2) (den : 2^2046<21000000*n) : 2^487*s<n := by
  have h : t ≤ 2^1533 := Nat.le_of_mul_le_mul_left
    (tail.trans (by decide +kernel : 4*(2*X)^2≤2^517*2^1533)) (by positivity)
  have b := Nat.mul_le_mul_left (21000000*2^487) (bound.trans (Nat.add_le_add_left h _))
  have budget : (21000000*2^487)*(2^517*(2*(2^517)/1023)^2+2^1533)≤2^2046 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (b.trans budget).trans_lt den

/-- Fewer than one in 2^487 eligible products satisfies the ordinary scalar
Lucas congruence with parameters (3,1). -/
theorem rare : 2^487*passes.card < eligible.card :=
  normalize (s:=passes.card) (t:=(large (2^517)).card) (n:=eligible.card)
    (split_count _) (signed_tail _ (by positivity)) ChebyshevPrimeSample.eligible_count

end PrimeFactors.TraceThreeLucasPopulation
