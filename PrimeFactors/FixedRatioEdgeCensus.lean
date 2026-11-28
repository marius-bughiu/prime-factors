import PrimeFactors.FixedRatioPublicEdgeBounds

/-!
# The 27 positive products in the classroom endpoint census

The list records the independently enumerated products and the first successful
offset above the public endpoint guess. For each literal input Lean computes the
label and root, checks exact decoding, multiplies the factors and checks primality.
The completeness count for the entire window is in the separate census.
-/

namespace PrimeFactors.FixedRatioEdgeCensus

/-- Decimal product, offset from the first public guess, smaller prime, larger prime. -/
def examples : List (ℕ × ℕ × ℕ × ℕ) := [
  (11572127519, 0, 88289, 131071),
  (11572640759, 0, 88301, 131059),
  (11572993963, 0, 88301, 131063),
  (11573672161, 0, 88321, 131041),
  (11573700371, 0, 88301, 131071),
  (11572082383, 1, 88321, 131023),
  (11572868521, 1, 88327, 131023),
  (11572942033, 1, 88337, 131009),
  (11573118707, 1, 88337, 131011),
  (11573204051, 1, 88339, 131009),
  (11573380729, 1, 88339, 131011),
  (11573554019, 3, 88397, 130927),
  (11572183279, 4, 88423, 130873),
  (11572706771, 4, 88427, 130873),
  (11571933493, 6, 88463, 130811),
  (11572364483, 6, 88469, 130807),
  (11572464271, 6, 88463, 130817),
  (11572626097, 6, 88471, 130807),
  (11572718359, 6, 88469, 130811),
  (11572979981, 6, 88471, 130811),
  (11573249173, 6, 88469, 130817),
  (11573510807, 6, 88471, 130817),
  (11573525827, 6, 88463, 130829),
  (11572141117, 7, 88493, 130769),
  (11572925731, 7, 88499, 130769),
  (11573380019, 7, 88493, 130783),
  (11573733991, 7, 88493, 130787)]

/-- Test one public label and check the exact arithmetic of its two outputs. -/
def decoded (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  let (n, offset, p, q) := r
  let u := 2^17
  let z := 2*u+3*n/u+1+offset
  let d := (z^2-24*n).sqrt
  6080*n < 4096*u^2 ∧ 4096*u^2 ≤ 6081*n ∧ n = p*q ∧
    u/2 ≤ p ∧ p < q ∧ q < u ∧ 2^33 ≤ n ∧ n < 2^34 ∧
    offset < 8 ∧ z^2 = 24*n+d^2 ∧ z+d = 6*p ∧ z-d = 4*q

/-- Check each literal separately so only its own arithmetic enters the certificate. -/
private theorem rows_checked : ∀ r ∈ examples, decoded r ∧ r.2.2.1.Prime ∧ r.2.2.2.Prime := by
  unfold examples
  repeat' refine List.forall_mem_cons.mpr ⟨⟨by norm_num [decoded], by norm_num, by norm_num⟩, ?_⟩
  simp

theorem all_decoded {r} (h : r ∈ examples) : decoded r :=
  (rows_checked r h).1

theorem all_prime {n i p q : ℕ} (h : (n,i,p,q) ∈ examples) : p.Prime ∧ q.Prime :=
  (rows_checked _ h).2

theorem distinct_products : (examples.map Prod.fst).Nodup := by decide +kernel

theorem counts : examples.length = 27 ∧
    (examples.filter (fun r => r.2.1 = 0)).length = 5 := by decide +kernel

/-- Counts in ascending offset order, covering the entire eight-label menu. -/
theorem by_offset : (List.range 8).map (fun i =>
    (examples.filter (fun r => r.2.1 = i)).length) = [5, 6, 0, 1, 2, 0, 9, 4] := by
  decide +kernel

end PrimeFactors.FixedRatioEdgeCensus
