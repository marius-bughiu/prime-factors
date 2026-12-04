import PrimeFactors.ChebyshevSeedFamilyControl
import PrimeFactors.ChebyshevPublicSeedFamily
import PrimeFactors.ChebyshevRareShortRepeats

/-! Compare two ways of using the very same uniformly chosen units on
a constructed product. Only the second method transforms the input seed. -/
namespace PrimeFactors.ChebyshevPairedSeedComparison

open Finset ChebyshevSeedFamilyControl ChebyshevRareShortRepeats ChebyshevSignedOrderControl

local instance : Fact p.Prime := ⟨p_prime⟩
local instance : Fact q.Prime := ⟨q_prime⟩

theorem coprime : p.Coprime q := (Nat.coprime_primes p_prime q_prime).mpr ordered.ne

private noncomputable def unitsIn {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : Finset (ZMod n)ˣ := by
  classical
  exact univ.filter (fun u => (u : ZMod n) ∈ S)

private theorem unitsIn_le {n : ℕ} [NeZero n] (S : Finset (ZMod n)) : (unitsIn S).card ≤ S.card := by
  classical
  apply card_le_card_of_injOn (fun u : (ZMod n)ˣ => (u : ZMod n))
  · intro u hu
    simpa only [unitsIn, mem_filter, mem_univ, true_and] using hu
  · exact fun _ _ _ _ h => Units.ext h

noncomputable def rawUnits (T : ℕ) : Finset (ZMod (p*q))ˣ := unitsIn (crtSeeds coprime T)

private theorem guard {n a : ℕ} (pr : a.Prime) (odd : Odd a) (div : a ∣ n)
    (period : ∀ {k}, ChebyshevOrbitShapeRealization.Signed a k → 2^126 ∣ k)
    {T : ℕ} (time : T < 2^126) : Obstruction n a T := by
  refine ⟨pr,odd,div,?_⟩
  intro k kp kt hit
  exact Nat.not_dvd_of_pos_of_lt kp (kt.trans_lt time) (period hit)

private theorem scale_bound {x A M : ℕ} (h : 2*x ≤ A) (s : 2^132*A < 2*M) :
    2^132*x < M := by
  have hs := (Nat.mul_le_mul_left (2^132) h).trans_lt s
  rwa [show 2^132*(2*x) = 2*(2^132*x) by ring, Nat.mul_lt_mul_left (by decide : 0<2)] at hs

theorem raw_rare {T : ℕ} (time : T < 2^126) :
    2^132*(rawUnits T).card < Fintype.card (ZMod (p*q))ˣ := by
  classical
  obtain ⟨pm,pp,qm,qp⟩ := progressions
  have cap := crt_twice coprime (by decide +kernel) (by decide +kernel)
    (guard r_prime width.2.2.2.1 pm (return_divisor (Or.inl rfl)) time)
    (guard s_prime width.2.2.2.2 pp (return_divisor (Or.inr rfl)) time)
    (guard r_prime width.2.2.2.1 qm (return_divisor (Or.inl rfl)) time)
    (guard t_prime (by decide +kernel) qp t_return_divisor time)
  have units : (rawUnits T).card ≤ (crtSeeds coprime T).card := unitsIn_le _
  have price : 2^132 * (((p-1)/r+(p+1)/s)*q + p*((q-1)/r+(q+1)/t)) < 2*((p-1)*(q-1)) := by
    decide +kernel
  rw [SingleBaseRepeat.unit_count p_prime q_prime ordered.ne]
  exact scale_bound ((Nat.mul_le_mul_left 2 units).trans cap) price

/-- Both sides count the same unit population, before and after the public
power-and-trace initialization. -/
theorem paired :
    2^132*(rawUnits (10^12)).card < Fintype.card (ZMod (p*q))ˣ ∧
    5*(ChebyshevPublicSeedFamily.successes (p*q) p).card = 4*Fintype.card (ZMod (p*q))ˣ :=
  ⟨raw_rare (by decide +kernel),
   ChebyshevPublicSeedFamily.four_fifths (G:=G) (p:=p) (q:=q) rfl rfl⟩

end PrimeFactors.ChebyshevPairedSeedComparison
