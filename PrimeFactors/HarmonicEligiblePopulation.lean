import PrimeFactors.HarmonicIntervalPopulation
import PrimeFactors.SquareRootPhasePopulation

/-! The population seen by an arbitrary pair of early Pascal columns among
uniformly drawn distinct 1024-bit primes conditioned on a 2048-bit product. -/
namespace PrimeFactors.HarmonicEligiblePopulation
open Finset MixedPrefixSample HarmonicIntervalPopulation
open private mem_primes mem_sample from PrimeFactors.MixedPrefixSample

set_option exponentiation.threshold 4096

/-- An uncancelled integer difference, divided by the product. All columns
used in the probability theorem lie before both primes, making division exact. -/
def digit (N u v : ℕ) : ℤ :=
  (PascalHarmonicLifts.signed N v - PascalHarmonicLifts.signed N u)/(N:ℤ)

/-- Count even a gcd equal to the whole product. Each eligible unordered pair
is represented once, with its smaller prime first. -/
noncomputable def hits (K : ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact eligible.filter fun z => ∃ u v, u<v ∧ v≤K ∧
    1<(digit (z.1*z.2) u v).natAbs.gcd (z.1*z.2)

private theorem localize {p q K u v : ℕ} (pp : p.Prime) (qp : q.Prime)
    (below : K<min p q) (uv : u<v) (vK : v≤K)
    (lo : 2^1023≤p) (hi : p<2^1024)
    (div : p∣(digit (p*q) u v).natAbs) : p∈exceptional K :=
  caught pp qp below uv vK lo hi
    (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr div))

attribute [local irreducible] eligible primes ordered

private def sorted (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)

/-- A touched prime and its partner determine the sorted pair uniquely,
including when either or both primes are touched. -/
theorem count {K : ℕ} (small : K<X) : (hits K).card≤(exceptional K).card*primes.card := by
  classical
  have sub : hits K ⊆ ((exceptional K) ×ˢ primes).image sorted := by
    rintro ⟨p,q⟩ hz
    rw [hits,mem_filter] at hz
    obtain ⟨ok,u,v,uv,vK,hit⟩ := hz
    rw [eligible,sample,mem_filter] at ok
    obtain ⟨pair,ord⟩ := ok
    obtain ⟨pm,qm,_,_,_⟩ := mem_ordered.mp pair
    obtain ⟨⟨pl,ph⟩,pp⟩ := mem_primes.mp pm
    obtain ⟨⟨ql,qh⟩,qp⟩ := mem_primes.mp qm
    change p<q at ord
    change 1<(digit (p*q) u v).natAbs.gcd (p*q) at hit
    have cap : 2*X=(2:ℕ)^1024 := by decide +kernel
    have below : K<min p q := lt_min (small.trans_le pl) (small.trans_le ql)
    by_cases div : p∣(digit (p*q) u v).natAbs
    · have h := localize pp qp below uv vK pl (cap ▸ ph) div
      exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨h,qm⟩,by simp [sorted,ord.le]⟩
    · have dq : q∣(digit (p*q) u v).natAbs := by
        by_contra miss
        have co := ((pp.coprime_iff_not_dvd.mpr div).symm).mul_right
          ((qp.coprime_iff_not_dvd.mpr miss).symm)
        exact (lt_irrefl 1) (co.gcd_eq_one ▸ hit)
      have h := localize qp pp (min_comm p q ▸ below) uv vK ql (cap ▸ qh)
        (by simpa only [Nat.mul_comm q p] using dq)
      exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨h,pm⟩,
        by simp [sorted,min_eq_right ord.le,max_eq_left ord.le]⟩
  simpa only [card_product] using (card_le_card sub).trans card_image_le

/-- The factor 41056 comes from the kernel-checked Chebyshev bound on the
size of the eligible sample and the upper bound on the number of partners. -/
theorem fraction {K T : ℕ} (small : K<X) (budget : 41056*T*(exceptional K).card≤X) :
    T*(hits K).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  calc
    _ ≤ 41056*(T*((exceptional K).card*primes.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (count small))
    _ = (41056*T*(exceptional K).card)*primes.card := by ring
    _ ≤ X*primes.card := Nat.mul_le_mul_right _ budget
    _ < _ := SquareRootPhasePopulation.marginal

/-- Work with the integral bound before rounding the exceptional-prime count
to a power of two. This avoids losing a bit at the billion-column cutoff. -/
theorem dyadic {d T : ℕ} (width : 2^d<X)
    (budget : 41056*T*((2^d)*(2^d)*(d*(2^d+1)/1023))≤X) :
    T*(hits (2^d)).card<eligible.card :=
  fraction width ((Nat.mul_le_mul_left (41056*T) (union_bound (le_refl ((2:ℕ)^d)))).trans budget)

/-- Even allowing all intervals through column 2^30, the probability of a
nonunit reading is strictly below 2^-922 on the stated conditioned sample. -/
theorem billion_columns : 2^922*(hits (2^30)).card<eligible.card :=
  dyadic (by decide +kernel) (by decide +kernel)

/-- Half the eligible pairs cannot be covered even if the endpoints may be
chosen adaptively anywhere through column 2^336. -/
theorem half_coverage : 2*(hits (2^336)).card<eligible.card :=
  dyadic (by decide +kernel) (by decide +kernel)

end PrimeFactors.HarmonicEligiblePopulation
