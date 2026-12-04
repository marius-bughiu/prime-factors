import PrimeFactors.ChebyshevLargeSeedObstruction
import PrimeFactors.ChebyshevMixedOrderControl
import PrimeFactors.ChebyshevMixedSeedCount

/-! All branches of depth at most a trillion from a single seed on the
chosen product, ignoring globally identical move-count pairs. -/
namespace PrimeFactors.ChebyshevLargeBranchObstruction

open ChebyshevLargeSeedControl ChebyshevSignedOrderControl ChebyshevLargeSeedObstruction
open ChebyshevMixedTrace ChebyshevMixedSeedCount

local instance : Fact p.Prime := ⟨p_prime⟩
local instance : Fact q.Prime := ⟨q_prime⟩

private theorem guard {n a : ℕ} (choice : a=r ∨ a=s) (div : a ∣ n) :
    BranchObstruction n a (10^12) := by
  have pr : a.Prime := choice.elim (fun h => h ▸ r_prime) (fun h => h ▸ s_prime)
  have size : 3 < a := by
    rcases choice with h | h
    · exact h ▸ (by decide +kernel : 3 < r)
    · exact h ▸ (by decide +kernel : 3 < s)
  refine ⟨pr,size,div,?_⟩
  intro i j k l left right different same
  have cmp := (ChebyshevMixedOrderControl.signed_branch_iff a i j k l).mp same
  have eq := @ChebyshevMixedOrderControl.labels a i j k l choice left right cmp
  exact different (Prod.ext eq.1 eq.2)

private theorem scale_bound {x A M : ℕ} (h : 2*x ≤ A) (s : 2^132*A < 2*M) :
    2^132*x < M := by
  have hs := (Nat.mul_le_mul_left (2^132) h).trans_lt s
  rwa [show 2^132*(2*x) = 2*(2^132*x) by ring, Nat.mul_lt_mul_left (by decide : 0<2)] at hs

theorem trillion : 2^132*(branchCrtSeeds coprime (10^12)).card < N := by
  obtain ⟨pm,pp,qm,qp⟩ := progressions
  have upper := branch_crt_twice coprime (by decide +kernel) (by decide +kernel)
    (guard (Or.inl rfl) ((dvd_mul_left r (2^600)).trans pm)) (guard (Or.inr rfl) pp)
    (guard (Or.inl rfl) ((dvd_mul_left r (2^600)).trans qm)) (guard (Or.inr rfl) qp)
  have size : 2^132 * (((p-1)/r+(p+1)/s)*q + p*((q-1)/r+(q+1)/s)) < 2*N := by decide +kernel
  exact scale_bound upper size

end PrimeFactors.ChebyshevLargeBranchObstruction
