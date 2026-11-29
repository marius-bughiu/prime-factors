import PrimeFactors.PrimePairCollisionSpectrum
import PrimeFactors.PrimePairTwistBound
import PrimeFactors.BalancedPairPopulation

/-! # Sieve bounds for collisions at the fixed 511-bit prime

Montgomery and Vaughan, *The large sieve*, Theorem 2 (1.10), bound the number
of primes in one reduced residue class in an interval. Their unconditional
inequality is an explicit Lean premise. The prime sample, interval transfer,
collision counts, and arithmetic of the constants are checked here.
https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3

The optional sharper denominator uses Dusart's unconditional estimate (6.6)
through the existing finite-endpoint bridge.
https://arxiv.org/pdf/1002.0442#page=9
-/

namespace PrimeFactors.PrimePairSieveFrequency

open Finset Real MixedPrefixSample SumResiduePrimePairs PrimePairCollisionSpectrum
open private PrimeFactors.PrimePairTwistBound.interval_eq from PrimeFactors.PrimePairTwistBound
open private PrimeFactors.BalancedPairPopulation.estimates from PrimeFactors.BalancedPairPopulation
open private PrimeFactors.SumResiduePrimePairs.units from PrimeFactors.SumResiduePrimePairs
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] upperPrimes primes hits pairs Nat.primeCounting Nat.totient Finset.Ico Finset.Ioc

private instance : NeZero modulus := ⟨modulus_prime.ne_zero⟩

/-- Primes congruent to a modulo m in the open-left interval (x,x+y]. -/
noncomputable def progression (x y m a : ℕ) : Finset ℕ :=
  (Ioc x (x+y)).filter fun p => p.Prime ∧ p ≡ a [MOD m]

/-- Theorem 2 (1.10), restricted to positive integer parameters. -/
def BrunTitchmarshAP : Prop := ∀ x y m a : ℕ, 0<x → 0<m → m<y → 0<a → a.Coprime m →
  ((progression x y m a).card:ℝ) < 2*(y:ℝ)/((m.totient:ℝ)*log ((y:ℝ)/m))

private abbrev left := PrimePairTwistBound.first-1
private abbrev right : ℕ := 2^1024-1
private abbrev width := right-left

private theorem sample_interval : upperPrimes=(Ioc left right).filter Nat.Prime := by
  rw [PrimeFactors.PrimePairTwistBound.interval_eq]
  ext p
  have lo : 0<PrimePairTwistBound.first := by decide +kernel
  have hi : 0<(2:ℕ)^1024 := by decide +kernel
  simp only [mem_filter,mem_Ico,mem_Ioc]
  unfold left right
  constructor <;> rintro ⟨⟨pl,ph⟩,pp⟩ <;> exact ⟨⟨by omega,by omega⟩,pp⟩

private theorem transfer (a : (ZMod modulus)ˣ) : classSize upperPrimes a =
    (progression left width modulus (a:ZMod modulus).val).card := by
  have ends : left+width=right := by decide +kernel
  have residue (p : ℕ) : (p:ZMod modulus)=(a:ZMod modulus) ↔ p ≡ (a:ZMod modulus).val [MOD modulus] := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  unfold classSize progression
  rw [sample_interval,ends]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,residue,and_assoc]

/-- The logarithm in the sieve denominator exceeds 354 at these endpoints. -/
private theorem log_ratio : (354:ℝ) < log ((width:ℝ)/modulus) := by
  have room : (2:ℝ)^511≤(width:ℝ)/modulus := by
    apply (le_div_iff₀ (by exact_mod_cast modulus_prime.pos)).mpr
    exact_mod_cast (by decide +kernel : 2^511*modulus≤width)
  have h := log_le_log (by positivity : 0<(2:ℝ)^511) room
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9]

/-- A cap on each individual class, with no averaging over moduli or classes. -/
theorem class_cap (bt : BrunTitchmarshAP) (a : (ZMod modulus)ˣ) :
    354*modulus.totient*classSize upperPrimes a ≤ 2*width := by
  have cop : (a:ZMod modulus).val.Coprime modulus := (ZMod.isUnit_iff_coprime ..).mp
    (by simpa only [ZMod.natCast_zmod_val] using a.isUnit)
  have ap : 0<(a:ZMod modulus).val := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.coprime_zero_left] at cop
    exact modulus_prime.ne_one cop
  have sieve := bt left width modulus _ (by decide +kernel) modulus_prime.pos (by decide +kernel) ap cop
  rw [←transfer] at sieve
  have phi : (0:ℝ)<modulus.totient := by exact_mod_cast Nat.totient_pos.mpr modulus_prime.pos
  have lg := log_ratio
  have paid := (lt_div_iff₀ (mul_pos phi (by linarith only [lg]))).mp sieve
  have cap := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lg.le phi.le)
    (Nat.cast_nonneg (classSize upperPrimes a))).trans paid.le
  rw [show (classSize upperPrimes a:ℝ)*((modulus.totient:ℝ)*354) =
    354*(modulus.totient:ℝ)*classSize upperPrimes a by ring] at cap
  exact_mod_cast cap

private theorem cap_sum {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p)
    {u v : ℕ} (cap : ∀ a : (ZMod m)ˣ, u*classSize P a ≤ v) :
    u * (2*(hits P m).card+P.card) ≤ v * P.card := by
  change u * orderedCount P m ≤ v * P.card
  rw [←class_energy P unit,←class_total P unit,mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  rw [pow_two,←mul_assoc]
  exact Nat.mul_le_mul_right _ (cap a)

private theorem ordered_cap (bt : BrunTitchmarshAP) :
    354*modulus.totient*(2*(hits upperPrimes modulus).card+upperPrimes.card) ≤
      2*width*upperPrimes.card := by
  have small : modulus<X := by decide +kernel
  have h := cap_sum (m:=modulus) upperPrimes (PrimeFactors.SumResiduePrimePairs.units modulus_prime.pos small)
    (u:=354*modulus.totient) (v:=2*width) (class_cap bt)
  exact h

private theorem fraction {H C T k w d e : ℕ} (cap : 354*k*(2*C+H)≤2*w*H)
    (pop : 2*T=H*(H-1)) (hp : 0<H) (room : d*(2*w)<e*354*(H-1)) : d*k*C<e*T := by
  have base := (Nat.mul_le_mul_left (354*k) (Nat.le_add_right (2*C) H)).trans cap
  apply Nat.lt_of_mul_lt_mul_left (a:=708)
  calc
    708*(d*k*C) = d*(354*k*(2*C)) := by ring
    _ ≤ d*(2*w*H) := Nat.mul_le_mul_left _ base
    _ = (d*(2*w))*H := by ring
    _ < (e*354*(H-1))*H := Nat.mul_lt_mul_of_pos_right room hp
    _ = 708*(e*T) := by rw [show (e*354*(H-1))*H=354*e*(H*(H-1)) by ring,←pop]; ring

private theorem fraction_one {H C T k w e : ℕ} (cap : 354*k*(2*C+H)≤2*w*H)
    (pop : 2*T=H*(H-1)) (hp : 0<H) (room : 1*(2*w)<e*354*(H-1)) : k*C<e*T := by
  simpa only [one_mul] using fraction cap pop hp room

/-- Using only the published sieve input, fewer than 11/φ(m) of the actual
unordered distinct pairs have equal residues at the fixed modulus. -/
theorem chebyshev_frequency (bt : BrunTitchmarshAP) :
    modulus.totient*(hits upperPrimes modulus).card < 11*(pairs upperPrimes).card := by
  have h := ChebyshevPrimeSample.prime_count
  change 11*X<35500*(upperPrimes.card-1) at h
  have lo : 11*X/35500≤upperPrimes.card-1 := by omega
  have room := (by decide +kernel : 1*(2*width)<11*354*(11*X/35500)).trans_le (Nat.mul_le_mul_left _ lo)
  exact fraction_one (e:=11) (k:=modulus.totient)
    (H:=upperPrimes.card) (C:=(hits upperPrimes modulus).card) (T:=(pairs upperPrimes).card)
    (w:=width) (ordered_cap bt) (pairs_card upperPrimes) (by have := supply; omega) room

/-- Independent published bounds for π at both endpoints give more than X/1227
sample entries, including the one-unit slack used when discarding the diagonal. -/
theorem dusart_supply (du : WeightedCrowdingEstimates.Dusart) :
    X/1227+2 ≤ upperPrimes.card := by
  have low := (PrimeFactors.BalancedPairPopulation.estimates du (n:=left) (by decide +kernel) (by decide +kernel)).1
  have high := (PrimeFactors.BalancedPairPopulation.estimates du (n:=right) (by decide +kernel) (by decide +kernel)).2
  have diff := WeightedCrowdingEstimates.count_eq left right (by decide +kernel)
  rw [←sample_interval] at diff
  have margin : 710*left+501970*(X/1227+2)≤707*right := by decide +kernel
  omega

/-- With the additional Dusart input, the upper fraction becomes 4.1/φ(m).
The denominator counts every unordered distinct pair from the same sample. -/
theorem dusart_frequency (bt : BrunTitchmarshAP) (du : WeightedCrowdingEstimates.Dusart) :
    10*modulus.totient*(hits upperPrimes modulus).card < 41*(pairs upperPrimes).card := by
  have H := dusart_supply du
  have lo : X/1227≤upperPrimes.card-1 := by omega
  have room := (by decide +kernel : 10*(2*width)<41*354*(X/1227)).trans_le (Nat.mul_le_mul_left _ lo)
  exact fraction (d:=10) (e:=41) (k:=modulus.totient)
    (H:=upperPrimes.card) (C:=(hits upperPrimes modulus).card) (T:=(pairs upperPrimes).card)
    (w:=width) (ordered_cap bt) (pairs_card upperPrimes) (by omega) room

end PrimeFactors.PrimePairSieveFrequency
