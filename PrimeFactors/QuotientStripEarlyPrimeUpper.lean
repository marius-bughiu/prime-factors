import PrimeFactors.QuotientStripEarlyPrimePopulation

/-!
# Frequency upper bound for the fixed list of early ratio intervals

Fixing the smaller prime makes one ratio interval into an interval for the
larger prime. Its diameter is at most the smaller prime times the ratio
width. The conditional prime-count bound applies between the smallest and
largest surviving partners, even when the original interval extends beyond
the 1,024-bit range. Summing over all fixed centers and smaller primes
bounds the fraction of eligible products reached by the list.
-/

namespace PrimeFactors.QuotientStripEarlyPrimeUpper
open Finset MixedPrefixSample QuotientStripEarlyCoverage
open QuotientStripEarlyPrimePopulation (hits mem_hits order radius)
open InteriorBatchPopulation (Counts firstPrimes U)
open scoped Classical
attribute [local irreducible] primes eligible rows firstPrimes
set_option exponentiation.threshold 4096

private theorem prime_bounds {p : ℕ} (mem : p∈primes) : U/2≤p ∧ p≤U ∧ p.Prime := by
  rw [primes] at mem
  obtain ⟨bounds,prime⟩ := mem_filter.mp mem
  obtain ⟨low,high⟩ := mem_Ico.mp bounds
  exact ⟨(by decide +kernel : U/2=X) ▸ low,
    high.le.trans (by decide +kernel : 2*X≤U),prime⟩

/-- At a fixed smaller prime, any ratio interval of radius 3/2^481 contains
at most this many 1,024-bit prime partners. The center is arbitrary. -/
theorem row_upper (C : Counts) {p : ℕ} (pm : p∈primes) (c : ℝ) (S : Finset ℕ)
    (members : ∀ q∈S, q∈primes ∧ (q:ℝ)/p∈Set.Icc (c-3/2^481) (c+3/2^481)) :
    S.card≤9*2^533 := by
  classical
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · simp [empty]
  let l := S.min' nonempty
  let h := S.max' nonempty
  have lm : l∈S := min'_mem _ _
  have hm : h∈S := max'_mem _ _
  obtain ⟨lpr,lr,_⟩ := members l lm
  obtain ⟨hpr,_,hr⟩ := members h hm
  obtain ⟨pl,pu,pp⟩ := prime_bounds pm
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have low := (le_div_iff₀ pp').mp lr
  have high := (div_le_iff₀ pp').mp hr
  have cap : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pu
  have width : h-l≤6*2^543 := by
    have w : (h:ℝ)≤l+6*2^543 := by linarith only [low,high,cap]
    have eq : h≤l+6*2^543 := by exact_mod_cast w
    omega
  have ord : l≤h := min'_le _ _ hm
  have count := C.upper l h (prime_bounds lpr).1 ord (prime_bounds hpr).2.1
  have sub : S⊆firstPrimes l h := by
    intro q qm
    rw [firstPrimes]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨min'_le _ _ qm,le_max' _ _ qm⟩,
      (prime_bounds (members q qm).1).2.2⟩
  apply (card_le_card sub).trans
  by_contra! large
  have impossible := (Nat.mul_lt_mul_of_pos_left large (by decide : 0<709)).trans_le
    (count.trans (Nat.add_le_add_right (Nat.add_le_add_right width 1) _))
  exact (by decide +kernel : ¬709*(9*2^533)<6*2^543+1+709*(57*2^512)) impossible

/-- Count all partners for the fixed list, charging each successful pair at most once in the union. -/
theorem total_upper (C : Counts) : hits.card≤primes.card*(2^128*(9*2^533)) := by
  classical
  let partners (p : ℕ) (z : ℕ×ℕ) :=
    primes.filter fun q : ℕ => (q:ℝ)/p∈Set.Icc (left radius z) (right radius z)
  let choices (p : ℕ) := (rows order).biUnion (partners p)
  have each (p : ℕ) (pm : p∈primes) : (choices p).card≤2^128*(9*2^533) := by
    apply (card_biUnion_le_card_mul _ _ _ (fun z _ => row_upper C pm (center z) (partners p z)
      (fun q qm => mem_filter.mp qm))).trans
    exact Nat.mul_le_mul_right _ QuotientStripEarlyCoverage.full_width.1
  have cover : hits⊆primes.biUnion (fun p => (choices p).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨mem,z,zm,inside⟩ := mem_hits.mp hm
    rw [eligible,sample,mem_filter] at mem
    obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp mem.1
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_biUnion.mpr
      ⟨z,zm,mem_filter.mpr ⟨qm,inside⟩⟩)⟩
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _
    (fun p pm => card_image_le.trans (each p pm)))


/-- The same prime-count premise bounds the whole first-factor pool and gives
a supply of primes large enough that any two of them make an eligible pair. -/
theorem prime_counts (C : Counts) :
    primes.card≤3*2^1012 ∧ 3*2^1011≤upperPrimes.card-1 := by
  have cap := C.upper (U/2) U (le_refl _) (by decide +kernel) (le_refl _)
  have all : primes⊆firstPrimes (U/2) U := by
    intro p pm
    obtain ⟨pl,ph,pr⟩ := prime_bounds pm
    rw [firstPrimes]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pl,ph⟩,pr⟩
  constructor
  · by_contra! large
    have too := (Nat.mul_lt_mul_of_pos_left (large.trans_le (card_le_card all)) (by decide : 0<709)).trans_le cap
    exact (by decide +kernel : ¬709*(3*2^1012)<U-U/2+1+709*(57*2^512)) too
  · let l := 23*(U/32)
    have count := C.lower l (U-1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have sub : firstPrimes l (U-1)⊆upperPrimes := by
      intro p pm
      rw [firstPrimes,mem_filter] at pm
      obtain ⟨pl,ph⟩ := mem_Icc.mp pm.1
      have upperP : p<2*X := lt_of_le_of_lt ph (by decide +kernel)
      have lowerP : X≤p := (by decide +kernel : X≤23*(U/32)).trans pl
      rw [upperPrimes,mem_filter,primes,mem_filter]
      refine ⟨⟨mem_Ico.mpr ⟨lowerP,upperP⟩,pm.2⟩,?_⟩
      exact (by decide +kernel : 283*X≤200*(23*(U/32))).trans (Nat.mul_le_mul_left _ pl)
    by_contra! small
    have limit : (firstPrimes l (U-1)).card≤3*2^1011 := by have ctr := card_le_card sub; omega
    exact (by decide +kernel : ¬U-1-23*(U/32)≤710*(3*2^1011+57*2^512))
      (count.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right limit _)))

/-- The fixed early cover contains the true ratio for strictly fewer than
one in 2^346 eligible ordered prime pairs, under the stated interval counts. -/
theorem fraction (C : Counts) : 2^346*hits.card<eligible.card := by
  obtain ⟨first,top⟩ := prime_counts C
  have size := (total_upper C).trans (Nat.mul_le_mul_right _ first)
  have square := (Nat.mul_le_mul (top.trans (Nat.sub_le _ _)) top).trans MixedPrefixSample.upper_pairs
  have numeric : 2*(2^346*(3*2^1012*(2^128*(9*2^533))))<(3*2^1011)*(3*2^1011) := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ size)).trans_lt (numeric.trans_le square)

/-- Both bounds refer to the same uniform population and the same fixed
family of closed ratio intervals. -/
theorem two_sided (C : Counts) :
    2^346*hits.card<eligible.card ∧ eligible.card<2^366*hits.card :=
  ⟨fraction C,(QuotientStripEarlyPrimePopulation.population C).2⟩

end PrimeFactors.QuotientStripEarlyPrimeUpper
