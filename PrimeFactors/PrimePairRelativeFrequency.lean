import PrimeFactors.PrimePairTwistBound
import PrimeFactors.PrimePairCollisionSpectrum

/-! # Removing the diagonal from a residue collision frequency

The main term for a uniformly chosen pair of distinct primes is the reciprocal
of the number of unit classes. The diagonal contributes one count per prime.
-/

namespace PrimeFactors.PrimePairRelativeFrequency

open MixedPrefixSample SumResiduePrimePairs

set_option exponentiation.threshold 8192

theorem sample_unit (p : ℕ) (hp : p∈upperPrimes) : modulus.Coprime p := by
  obtain ⟨h,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hr,pr⟩ := Finset.mem_filter.mp h
  have lo := (Finset.mem_Ico.mp hr).1
  exact (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt modulus_prime.pos
    ((by decide +kernel : modulus < X).trans_le lo))).symm

/-- A one-sided bound on the ordered collision excess, together with its
unconditional lower bound, gives a relative estimate for unordered, distinct
pairs. The two error budgets account for the diagonal and the spectrum. -/
theorem relative {H F C P E G : ℕ}
    (pop : 2*P=H*(H-1)) (supply : 1≤H) (classes : 1≤F)
    (lower : H^2≤F*(2*C+H)) (upper : F*(2*C+H)≤H^2+E)
    (diagonal : G*(F-1)<H-1) (spectrum : G*E<H*(H-1)) :
    G*P < G*(F*C)+P ∧ G*(F*C) < G*P+P := by
  have hH : H-1+1=H := Nat.sub_add_cancel supply
  have hF : F-1+1=F := Nat.sub_add_cancel classes
  have square : H^2=2*P+H := by
    calc
      H^2 = H*(H-1+1) := by rw [hH, pow_two]
      _ = 2*P+H := by rw [Nat.mul_add, Nat.mul_one, ←pop]
  have decomp : (F-1)*H+H=F*H := by
    calc
      (F-1)*H+H = (F-1+1)*H := by ring
      _ = _ := by rw [hF]
  have l : 2*P≤2*(F*C)+(F-1)*H := by nlinarith only [square,lower,decomp]
  have u : 2*(F*C)≤2*P+E := by nlinarith only [square,upper,decomp,Nat.zero_le ((F-1)*H)]
  have d := Nat.mul_lt_mul_of_pos_right diagonal (by omega : 0<H)
  have gl := Nat.mul_le_mul_left G l
  have gu := Nat.mul_le_mul_left G u
  constructor <;> nlinarith only [gl,gu,d,spectrum,pop]

/-- At the explicit 511-bit prime, an error of (φ−1)·2^1040 in
the scaled ordered collision count suffices for 471 bits of *relative*
accuracy for distinct pairs, even after subtracting the whole diagonal. -/
theorem full_size
    (energy : modulus.totient*(2*(hits upperPrimes modulus).card+upperPrimes.card)
      ≤ upperPrimes.card^2 + (modulus.totient-1)*(2^520)^2) :
    let P := (pairs upperPrimes).card
    let C := (hits upperPrimes modulus).card
    2^471*P < 2^471*(modulus.totient*C)+P ∧
      2^471*(modulus.totient*C) < 2^471*P+P := by
  let A := 5*2^1009
  have supply : A+1<upperPrimes.card := SumResiduePrimePairs.supply
  have lower : A≤upperPrimes.card := by omega
  have tot := Nat.totient_prime modulus_prime
  apply relative (pairs_card _) (by omega)
    (by rw [tot]; decide +kernel) (collision modulus_prime.pos sample_unit) energy
  · rw [tot]
    exact (by decide +kernel : 2^471*((modulus-1)-1)<A-1).trans_le
      (Nat.sub_le_sub_right lower 1)
  · rw [tot]
    exact (by decide +kernel : 2^471*((modulus-1-1)*(2^520)^2)<A*(A-1)).trans_le
      (Nat.mul_le_mul lower (Nat.sub_le_sub_right lower 1))

private theorem natural_energy {H F C B : ℕ} (pos : 1≤F)
    (error : |(F:ℝ)*(2*(C:ℝ)+H)-(H:ℝ)^2|≤((F:ℝ)-1)*(B:ℝ)^2) :
    F*(2*C+H)≤H^2+(F-1)*B^2 := by
  have upper := sub_le_iff_le_add.mp (abs_le.mp error).2
  exact_mod_cast (show (F:ℝ)*(2*(C:ℝ)+H)≤(H:ℝ)^2+((F-1:ℕ):ℝ)*(B:ℝ)^2 by
    rw [Nat.cast_sub pos, Nat.cast_one, add_comm ((H:ℝ)^2)]
    exact upper)

private theorem energy_of_twists {m B : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P,m.Coprime p)
    (bound : ∀ χ : DirichletCharacter ℂ m, χ≠1 → ‖PrimePairCollisionSpectrum.twist P χ‖≤(B:ℝ)) :
    m.totient*(2*(hits P m).card+P.card) ≤ P.card^2 + (m.totient-1)*B^2 := by
  have estimate := PrimePairCollisionSpectrum.error_bound P unit (Nat.cast_nonneg B) bound
  apply natural_energy (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))
  simpa only [PrimePairCollisionSpectrum.orderedCount,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat] using estimate

attribute [local irreducible] upperPrimes pairs hits modulus

/-- Lee's explicit GRH estimate is the only external premise. In particular
the prime supply, collision identity, diagonal removal and numerical error
budget all concern the actual finite prime sample. -/
theorem lee_frequency (input : PrimePairTwistBound.LeeThetaInput) :
    let P := (pairs upperPrimes).card
    let C := (hits upperPrimes modulus).card
    2^471*P < 2^471*(modulus.totient*C)+P ∧
      2^471*(modulus.totient*C) < 2^471*P+P := by
  letI : NeZero modulus := ⟨modulus_prime.ne_zero⟩
  apply full_size
  apply energy_of_twists _ sample_unit
  intro χ hχ
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact PrimePairTwistBound.upper_prime_twist input χ hχ

end PrimeFactors.PrimePairRelativeFrequency
