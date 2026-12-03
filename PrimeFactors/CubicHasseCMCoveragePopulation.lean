import PrimeFactors.CubicHasseCMCoverageCount
import PrimeFactors.PrimePairSieveFrequency

/-! A finite partner bound for the nine CM characters, from the published
Brun–Titchmarsh interval inequality and Dusart prime-count estimates.
These analytic statements are explicit premises. -/
namespace PrimeFactors.CubicHasseCMCoveragePopulation

open Finset Real MixedPrefixSample PrimePairCollisionSpectrum
open CubicHasseCMCoverage CubicHasseCMCoverageCount
open PrimePairSieveFrequency (BrunTitchmarshAP progression)
open private left right width sample_interval from PrimeFactors.PrimePairSieveFrequency
open private PrimeFactors.SumResiduePrimePairs.units from PrimeFactors.SumResiduePrimePairs
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] upperPrimes primes Nat.primeCounting Nat.totient Finset.Ico Finset.Ioc

private theorem mpos : 0<modulus := by decide +kernel
private theorem mne : modulus≠1 := by decide +kernel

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

/-- The logarithm in the sieve denominator exceeds 680 at these endpoints. -/
private theorem log_ratio : (680:ℝ) < log ((width:ℝ)/modulus) := by
  have room : (2:ℝ)^982≤(width:ℝ)/modulus := by
    apply (le_div_iff₀ (by exact_mod_cast mpos)).mpr
    exact_mod_cast (by decide +kernel : 2^982*modulus≤width)
  have h := log_le_log (by positivity : 0<(2:ℝ)^982) room
  rw [log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_two_gt_d9]

/-- A cap on each individual class, with no averaging over moduli or classes. -/
theorem class_cap (bt : BrunTitchmarshAP) (a : (ZMod modulus)ˣ) :
    680*modulus.totient*classSize upperPrimes a ≤ 2*width := by
  have cop : (a:ZMod modulus).val.Coprime modulus := (ZMod.isUnit_iff_coprime ..).mp
    (by simpa only [ZMod.natCast_zmod_val] using a.isUnit)
  have ap : 0<(a:ZMod modulus).val := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.coprime_zero_left] at cop
    exact mne cop
  have sieve := bt left width modulus _ (by decide +kernel) mpos (by decide +kernel) ap cop
  rw [←transfer] at sieve
  have phi : (0:ℝ)<modulus.totient := by exact_mod_cast Nat.totient_pos.mpr mpos
  have lg := log_ratio
  have paid := (lt_div_iff₀ (mul_pos phi (by linarith only [lg]))).mp sieve
  have cap := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lg.le phi.le)
    (Nat.cast_nonneg (classSize upperPrimes a))).trans paid.le
  rw [show (classSize upperPrimes a:ℝ)*((modulus.totient:ℝ)*680) =
    680*(modulus.totient:ℝ)*classSize upperPrimes a by ring] at cap
  exact_mod_cast cap


private noncomputable def residueUnit (p : ℕ) (hp : p∈upperPrimes) : (ZMod modulus)ˣ :=
  ZMod.unitOfCoprime p (PrimeFactors.SumResiduePrimePairs.units mpos (by decide +kernel) p hp).symm

/-- Distinct partners in the specified prime interval for which every CM sign agrees. -/
noncomputable def failedPartners (p : ℕ) : Finset ℕ :=
  (upperPrimes.erase p).filter fun q=>IsSquare ((p*q:ℕ):ZMod modulus)

attribute [local irreducible] failedPartners failures modulus residueUnit

private theorem row_cap (bt : BrunTitchmarshAP) (p : ℕ) (hp : p∈upperPrimes) :
    680*modulus.totient*(failedPartners p).card ≤ 7577955*(2*width) := by
  let u:=residueUnit p hp
  let S:=failures u
  let parts (v : (ZMod modulus)ˣ):=upperPrimes.filter fun (q:ℕ)=>(q:ZMod modulus)=(v:ZMod modulus)
  have incl : failedPartners p ⊆ S.biUnion parts := by
    intro q hq
    rw [failedPartners,mem_filter] at hq
    have mem : q∈upperPrimes:=mem_of_mem_erase hq.1
    let v:=residueUnit q mem
    have sm : v∈S := by
      dsimp only [S]
      rw [failures,mem_filter]
      exact ⟨mem_univ _,by simpa only [Units.val_mul,Nat.cast_mul,residueUnit,
        ZMod.coe_unitOfCoprime,u,v] using hq.2⟩
    exact mem_biUnion.mpr ⟨v,sm,mem_filter.mpr ⟨mem,by simp [v,residueUnit]⟩⟩
  have count : (failedPartners p).card ≤ ∑ v∈S,classSize upperPrimes v :=
    (card_le_card incl).trans (card_biUnion_le (s:=S) (t:=parts))
  calc
    _ ≤ 680*modulus.totient*(∑v∈S,classSize upperPrimes v) := Nat.mul_le_mul_left _ count
    _ = ∑v∈S,680*modulus.totient*classSize upperPrimes v := mul_sum ..
    _ ≤ ∑_v∈S,2*width := sum_le_sum fun v _=>class_cap bt v
    _ = 7577955*(2*width) := by simp [S,(counts u).1]

/-- For each fixed first prime from the sample, strictly fewer than one in
240 distinct partners has all nine public CM signs positive. -/
theorem full_width (bt : BrunTitchmarshAP) (du : WeightedCrowdingEstimates.Dusart)
    (p : ℕ) (hp : p∈upperPrimes) :
    240*(failedPartners p).card < upperPrimes.card-1 := by
  have h:=row_cap bt p hp
  rw [phi] at h
  have supply:=PrimePairSieveFrequency.dusart_supply du
  have room : 240*(7577955*(2*width)) < 680*3879912960*(X/1227) := by decide +kernel
  omega

end PrimeFactors.CubicHasseCMCoveragePopulation
