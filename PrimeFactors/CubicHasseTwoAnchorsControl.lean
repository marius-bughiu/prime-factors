import PrimeFactors.CubicHasseTwoAnchors
import PrimeFactors.CubicHasseTrinomialControl
import PrimeFactors.CubicHassePairedTwistsGapControl

/-! Opposite worked examples for the two true anchors. All coefficient checks
use small indices and the proven integer recurrence. -/
namespace PrimeFactors.CubicHasseTwoAnchorsControl
open CubicHasseTrinomial CubicHasseWindowReflection CubicHasseTwoAnchors
open private near_sites small_cast from PrimeFactors.CubicHasseTwoAnchors
open private pair pair_correct from PrimeFactors.CubicHasseTrinomialControl

private theorem recon (n i : ℕ) {z : ℤ} (h : (pair i).1 % n = z % n) :
    T (ZMod n) i = (z:ZMod n) := by
  rw [←small_cast]
  apply (ZMod.intCast_eq_intCast_iff ..).mpr
  change T ℤ i % n = z % n
  rw [←show (pair i).1=T ℤ i from congrArg Prod.fst (pair_correct i)]
  exact h

private instance prime59 : Fact (Nat.Prime 59) := ⟨by norm_num1⟩
private instance prime52369 : Fact (Nat.Prime 52369) := ⟨by norm_num1⟩
private instance prime191 : Fact (Nat.Prime 191) := ⟨by norm_num1⟩
private instance prime337 : Fact (Nat.Prime 337) := ⟨by norm_num1⟩

set_option maxRecDepth 8192 in
/-- An unbalanced mixed pair refutes any unconditional nonvanishing rule. -/
theorem both_zero : T ℤ 1544885 ≡ 0 [ZMOD 3089771] ∧ T ℤ 1544886 ≡ 0 [ZMOD 3089771] := by
  have split : T (ZMod 52369) 29=0 := by simpa using recon 52369 29 (z:=0) (by decide +kernel)
  have digit : T (ZMod 59) 47=0 := by simpa using recon 59 47 (z:=0) (by decide +kernel)
  have inert : T (ZMod 59) 26184=0 := by
    change T (ZMod 59) (47+59*443)=0
    rw [lucas _ _ (by decide),digit,mul_zero]
  have iff := zeros_iff (p:=59) (q:=52369) (s:=29) (h:=26184) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨iff.1.mpr split,iff.2.mpr ⟨inert,split⟩⟩

set_option maxRecDepth 8192 in
/-- In the balanced zero-center example the second coefficient is 4718=14·337. -/
theorem rescued : T ℤ 32183 ≡ 0 [ZMOD 64367] ∧ T ℤ 32184 ≡ 4718 [ZMOD 64367] := by
  refine ⟨CubicHasseTrinomialControl.vanishes,?_⟩
  have P := (near_sites (p:=191) (q:=337) (s:=95) (h:=168) (by decide) (by decide) (by decide)).2
  have Q := (near_sites (p:=337) (q:=191) (s:=168) (h:=95) (by decide) (by decide) (by decide)).2
  change T (ZMod 191) 32184=T (ZMod 191) 168*T (ZMod 191) 96 at P
  change T (ZMod 337) 32184=T (ZMod 337) 95*T (ZMod 337) 169 at Q
  rw [recon 191 168 (z:=183) (by decide +kernel),recon 191 96 (z:=31) (by decide +kernel)] at P
  rw [recon 337 95 (z:=0) (by decide +kernel),Int.cast_zero,zero_mul] at Q
  change T ℤ 32184 ≡ 4718 [ZMOD (191:ℤ)*337]
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=191) (n:=337) (by decide)).mp
  constructor <;> apply (ZMod.intCast_eq_intCast_iff ..).mp <;> rw [small_cast]
  · rw [P];decide +kernel
  · rw [Q];decide +kernel

private theorem split_thirteen {q : ℕ} (prime : q.Prime) (room : 26<q)
    (div : (q:ℤ) ∣ CubicHassePairedTwistsGap.U 13) : q=3823 ∨ q=2097133 := by
  let w := 3*5*7*13*17*19*3823*2097133
  have cert : (CubicHassePairedTwistsGap.U 13).natAbs∣w^12 := by decide +kernel
  have dq : q∣(CubicHassePairedTwistsGap.U 13).natAbs := Int.natAbs_dvd_natAbs.mpr div
  have f := prime.dvd_of_dvd_pow (dq.trans cert)
  simp only [w,prime.dvd_mul,
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (3:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (5:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (7:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (13:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (17:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (19:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (3823:ℕ).Prime),
    Nat.prime_dvd_prime_iff_eq prime (by norm_num1 : (2097133:ℕ).Prime)] at f
  omega

/-- The gap 26 can defeat the center, but cannot defeat both anchors, at any prime size. -/
theorem through_thirteen {p q s h d : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*s+1) (hq : q=2*h+1) (inert : p%3=2) (split : q%3=1)
    (fitp : d≤s) (fitq : d≤h) (gap : h=s+d ∨ s=h+d) (le : d≤13) :
    ¬(T ℤ ((p*q-1)/2) ≡ 0 [ZMOD (p:ℤ)*q] ∧ T ℤ ((p*q-1)/2+1) ≡ 0 [ZMOD (p:ℤ)*q]) := by
  intro both
  have divides := (gap_iff hp hq inert split fitp fitq gap).mp both
  by_cases small : d≤12
  · have g := CubicHassePairedTwistsGapControl.guaranteed hp hq inert split fitq (by omega) small
    exact (CubicHassePairedTwistsGap.reading_iff hp hq inert split fitq (by omega)).mp g divides.2
  · obtain rfl : d=13 := by omega
    obtain eq|eq := split_thirteen (Fact.out : q.Prime) (by omega) divides.2
    · have eqp : p=3797 := by omega
      have bad : ¬(3797:ℤ)∣V 13 := by decide +kernel
      exact bad (by simpa only [eqp,Nat.cast_ofNat] using divides.1)
    · have eqp : p=2097107 := by omega
      have bad : ¬(2097107:ℤ)∣V 13 := by decide +kernel
      exact bad (by simpa only [eqp,Nat.cast_ofNat] using divides.1)

end PrimeFactors.CubicHasseTwoAnchorsControl
