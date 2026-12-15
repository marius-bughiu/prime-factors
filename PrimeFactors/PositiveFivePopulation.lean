import PrimeFactors.SmallNormSquarePopulation

/-! How often the first upper norm can yield a square root of five.
The wider bound even permits all square multiples and 2^64 positions. -/
namespace PrimeFactors.PositiveFivePopulation
open Finset MixedPrefixSample
open private PrimeFactors.SmallNormSquarePopulation.pair_data from PrimeFactors.SmallNormSquarePopulation
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

attribute [local irreducible] MixedPrefixSample.ordered MixedPrefixSample.primes
  MixedPrefixSample.sample MixedPrefixSample.eligible

private theorem image_bound (S : Finset (ℕ×ℕ)) (codes : Finset (ℕ×ℕ))
    (data : ∀ z ∈ S, z.1.Prime ∧ z.2.Prime ∧ z.1 < z.2 ∧
      ∃ c ∈ codes, c.1^2 = 4*(z.1*z.2) + 5*c.2^2) :
    S.card ≤ codes.card := by
  let value (c : ℕ×ℕ) := (c.1^2-5*c.2^2)/4
  apply le_trans _ (card_image_le (s:=codes) (f:=value))
  apply card_le_card_of_injOn (fun z : ℕ×ℕ => z.1*z.2)
  · intro z hz
    obtain ⟨_,_,_,c,mem,eq⟩ := data z hz
    exact mem_image.mpr ⟨c,mem,by dsimp only [value]; omega⟩
  intro x hx y hy prod
  obtain ⟨xp,_,xo,_⟩ := data x hx
  obtain ⟨yp,yq,yo,_⟩ := data y hy
  obtain ⟨l,r⟩ := ordered_semiprime_pair_unique yp yq yo.le xo.le xp.one_lt prod
  exact Prod.ext l r

/-- Each pair (A,u) names at most one eligible product via A²=4N+5u². -/
theorem capacity {E : ℕ → Prop} (l w b h : ℕ)
    (cover : ∀ n : ℕ, n < 2^2048 → E n →
      ∃ A u : ℕ, l ≤ A ∧ A < l+w ∧ b ≤ u ∧ u < b+h ∧ A^2 = 4*n + 5*u^2) :
    (sample E).card ≤ w*h := by
  let codes := (Ico l (l+w)) ×ˢ (Ico b (b+h))
  have card : codes.card = w*h := by simp [codes,Nat.card_Ico]
  rw [← card]
  apply image_bound
  intro z hz
  obtain ⟨p,q,o,_,_,hi,hit⟩ := PrimeFactors.SmallNormSquarePopulation.pair_data hz
  obtain ⟨A,u,lb,ub,bot,sm,eq⟩ := cover _ hi hit
  exact ⟨p,q,o,(A,u),mem_product.mpr ⟨mem_Ico.mpr ⟨lb,ub⟩,mem_Ico.mpr
    ⟨bot,sm⟩⟩,eq⟩

private theorem floor_limit {n : ℕ} (hi : n < 2^2048) : (4*n).sqrt < 2^1025 :=
  Nat.sqrt_lt'.mpr (by omega)

def first (n : ℕ) := ((4*n).sqrt+1)^2 = 4*n+5

/-- The selected control family, even before requiring coprimality. -/
theorem first_rare : 2^996*(sample first).card < eligible.card := by
  have cnt : (sample first).card ≤ 2^1025 := by
    apply (capacity (E:=first) 1 (2^1025) 1 1 ?_).trans (Nat.mul_one _).le
    intro n hi hit
    have := floor_limit hi
    exact ⟨(4*n).sqrt+1,1,by omega,by omega,le_rfl,by decide,hit⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  have size : 21000000*(2^996*(2:ℕ)^1025) ≤ 2^2046 := by decide +kernel
  exact ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cnt)).trans size).trans_lt
    ChebyshevPrimeSample.eligible_count

def early (n : ℕ) := ∃ A u : ℕ, A ≤ (4*n).sqrt+2^64 ∧ A^2=4*n+5*u^2

/-- Even searching every square multiple in the first 2^64 positions
succeeds on fewer than one in 2^451 eligible pairs. -/
theorem early_rare : 2^451*(sample early).card < eligible.card := by
  have cnt : (sample early).card ≤ 2^1026*2^544 := by
    apply (capacity (E:=early) 0 (2^1026) 0 (2^544) ?_)
    rintro n hi ⟨A,u,near,eq⟩
    have low := Nat.sqrt_le' (4*n)
    have small := floor_limit hi
    have gap : 5*u^2 ≤ 2*2^64*(4*n).sqrt+(2^64)^2 := by
      nlinarith only [eq,low,Nat.pow_le_pow_left near 2]
    have bound : u < 2^544 := by
      by_contra! h
      have sq := Nat.pow_le_pow_left h 2
      omega
    exact ⟨A,u,Nat.zero_le _,by omega,Nat.zero_le _,by omega,eq⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  have size : 21000000*(2^451*((2:ℕ)^1026*2^544)) ≤ 2^2046 := by decide +kernel
  exact ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cnt)).trans size).trans_lt
    ChebyshevPrimeSample.eligible_count

end PrimeFactors.PositiveFivePopulation
