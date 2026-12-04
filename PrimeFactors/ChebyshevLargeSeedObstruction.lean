import PrimeFactors.ChebyshevLargeSeedControl
import PrimeFactors.ChebyshevRareShortRepeats

/-! A certified limit of comparing iterates of x²−2 at uniformly sampled
seeds for one deliberately constructed 2,048-bit product. -/
namespace PrimeFactors.ChebyshevLargeSeedObstruction

open ChebyshevLargeSeedControl ChebyshevSignedOrderControl ChebyshevRareShortRepeats

local instance : Fact p.Prime := ⟨p_prime⟩
local instance : Fact q.Prime := ⟨q_prime⟩

theorem coprime : p.Coprime q := (Nat.coprime_primes p_prime q_prime).mpr ordered.ne

private theorem guard {n a T : ℕ} (choice : a=r ∨ a=s) (div : a ∣ n)
    (time : T < 2^126) : Obstruction n a T := by
  refine ⟨choice.elim (fun h => h ▸ r_prime) (fun h => h ▸ s_prime),
    choice.elim (fun h => h ▸ width.2.2.2.1) (fun h => h ▸ width.2.2.2.2),div,?_⟩
  intro k kp kt hit
  exact Nat.not_dvd_of_pos_of_lt kp (kt.trans_lt time) (return_divisor choice hit)

/-- Even if all pairs of sampled positions are compared, a local equality
at either prime is confined to fewer than one in 2^132 uniform seeds. -/
theorem rare (T : ℕ) (time : T < 2^126) :
    2^132 * (crtSeeds coprime T).card < N := by
  obtain ⟨pm,pp,qm,qp⟩ := progressions
  have bound := crt_twice coprime (by decide +kernel) (by decide +kernel)
    (guard (Or.inl rfl) ((dvd_mul_left r (2^600)).trans pm) time)
    (guard (Or.inr rfl) pp time)
    (guard (Or.inl rfl) ((dvd_mul_left r (2^600)).trans qm) time)
    (guard (Or.inr rfl) qp time)
  have size : 2^132 * (((p-1)/r+(p+1)/s)*q + p*((q-1)/r+(q+1)/s)) < 2*N := by decide +kernel
  have scaled := (Nat.mul_le_mul_left (2^132) bound).trans_lt size
  rwa [show 2^132 * (2*(crtSeeds coprime T).card) = 2*(2^132*(crtSeeds coprime T).card) by ring,
    Nat.mul_lt_mul_left (by decide : 0<2)] at scaled

theorem trillion : 2^132 * (crtSeeds coprime (10^12)).card < N :=
  rare _ (by decide +kernel)

end PrimeFactors.ChebyshevLargeSeedObstruction
