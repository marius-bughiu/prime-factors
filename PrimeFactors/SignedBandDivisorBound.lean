import PrimeFactors.SignedBandQuadratic
import PrimeFactors.UniformDivisorCount
import Mathlib.Data.Finset.Option

/-! For fixed nonzero signed group sums S and T, a square discriminant specifies
two ordered integer roots with fixed product S*T. Their sum recovers the input.
This bounds the number of possible positive inputs by the number of divisors
of |S*T|, without assumptions on primality or on the origin of the sums. -/
namespace PrimeFactors.SignedBandDivisorBound

open Finset SignedBandQuadratic

set_option exponentiation.threshold 150000

/-- A direct specialization of the width-independent prime-power bound. -/
theorem below_4100 {n : ℕ} (pos : 0<n) (size : n<2^4100) : n.divisors.card<2^435 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 336≠0)).mp
  refine (UniformDivisorCount.below_power_two pos size).trans ?_
  rw [←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by decide)

/-- A tighter numerical version for the unscaled product of two group sums. -/
theorem below_4098 {n : ℕ} (pos : 0<n) (size : n<2^4098) : n.divisors.card≤3*2^433 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 336≠0)).mp
  exact (UniformDivisorCount.below_power_two pos size).le.trans (by decide +kernel)

private def key (x y : ℤ) : Option ℕ :=
  if x<0 ∧ x=y then none else some x.natAbs

private theorem key_injective {m x y u v : ℤ} (nz : m≠0) (xy : x*y=m) (uv : u*v=m)
    (order : y≤x) (order' : v≤u) (eq : key x y=key u v) : x=u ∧ y=v := by
  have xn : x≠0 := by intro h; simp [h] at xy; omega
  have same (h : x=u) : x=u ∧ y=v :=
    ⟨h,mul_left_cancel₀ xn (xy.trans (h ▸ uv).symm)⟩
  by_cases extra : x<0 ∧ x=y <;> by_cases other : u<0 ∧ u=v
  · have squares : x*x=u*u := by simpa only [←extra.2,←other.2] using xy.trans uv.symm
    apply same
    have factors : (x-u)*(x+u)=0 := by linear_combination squares
    rcases mul_eq_zero.mp factors with h|h <;> omega
  · simp only [key,if_pos extra,if_neg other] at eq
    contradiction
  · simp only [key,if_neg extra,if_pos other] at eq
    contradiction
  · have absEq : x.natAbs=u.natAbs := by simpa [key,extra,other] using eq
    rcases Int.natAbs_eq_natAbs_iff.mp absEq with h|h
    · exact same h
    · have eqmul : x*y=x*(-v) := by calc
        x*y = u*v := xy.trans uv.symm
        _ = x*(-v) := by rw [h]; ring
      have neg := mul_left_cancel₀ xn eqmul
      omega

private theorem square_roots {n : ℕ} {S T : ℤ}
    (square : ∃ w : ℤ, ((n:ℤ)-S-T)^2-4*S*T=w^2) :
    low n S T≤high n S T ∧ high n S T*low n S T=S*T ∧ high n S T+low n S T=n-S-T := by
  obtain ⟨w,hw⟩ := square
  have root : (Int.sqrt (discriminant n S T))^2=discriminant n S T := by
    rw [pow_two]
    exact (Int.exists_mul_self _).mp ⟨w,by simpa only [discriminant,pow_two] using hw.symm⟩
  have halves := square_halves root
  have nonneg := Int.sqrt_nonneg (discriminant n S T)
  have total := square_sum root
  refine ⟨by omega,?_,total⟩
  linear_combination square_shifted_product root - S*total

/-- Include zero if desired. Record the magnitude of the larger signed root.
Only the negative double root needs an extra symbol: opposite larger roots
of equal magnitude force both ordered pairs to have a repeated root. -/
theorem square_fiber_sharp {S T : ℤ} (h : S*T≠0) (A : Finset ℕ)
    (squares : ∀ n∈A, ∃ w : ℤ, ((n:ℤ)-S-T)^2-4*S*T=w^2) :
    A.card≤(S*T).natAbs.divisors.card+1 := by
  let code (n : ℕ) := key (high n S T) (low n S T)
  rw [←Finset.card_insertNone]
  apply Finset.card_le_card_of_injOn code
  · intro n hn
    obtain ⟨_,product,_⟩ := square_roots (squares n hn)
    dsimp only [code,key]
    split
    · exact none_mem_insertNone
    · apply some_mem_insertNone.mpr
      exact Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨low n S T,product.symm⟩,
        Int.natAbs_ne_zero.mpr h⟩
  · intro n hn k hk eq
    obtain ⟨ord,prod,total⟩ := square_roots (squares n hn)
    obtain ⟨ord',prod',total'⟩ := square_roots (squares k hk)
    obtain ⟨a,b⟩ := key_injective h prod prod' ord ord' eq
    omega

/-- Zero always satisfies the same square test. Reserving its place in the
previous bound removes the extra symbol for a family of positive inputs. -/
theorem square_fiber_positive {S T : ℤ} (h : S*T≠0) (A : Finset ℕ)
    (pos : ∀ n∈A, 0<n) (squares : ∀ n∈A, ∃ w : ℤ, ((n:ℤ)-S-T)^2-4*S*T=w^2) :
    A.card≤(S*T).natAbs.divisors.card := by
  have hz : 0∉A := fun mem => (Nat.lt_irrefl 0) (pos 0 mem)
  have cap := square_fiber_sharp h (insert 0 A) (by
    intro n hn
    rcases mem_insert.mp hn with rfl|ha
    · exact ⟨S-T,by push_cast; ring⟩
    · exact squares n ha)
  simpa only [card_insert_of_not_mem hz,Nat.add_le_add_iff_right] using cap

/-- The signed-divisor form obtained by leaving the factor of four in the
difference of squares. It also permits zero among the candidate inputs. -/
theorem square_fiber {S T : ℤ} (h : S*T≠0) (A : Finset ℕ)
    (squares : ∀ n∈A, ∃ w : ℤ, ((n:ℤ)-S-T)^2-4*S*T=w^2) :
    A.card≤2*(4*S*T).natAbs.divisors.card := by
  have nz : 4*S*T≠0 := by rw [mul_assoc]; exact mul_ne_zero (by decide) h
  have dvd : S*T ∣ 4*S*T := ⟨4,by ring⟩
  have more := Finset.card_le_card (Nat.divisors_subset_of_dvd (Int.natAbs_ne_zero.mpr nz)
    (Int.natAbs_dvd_natAbs.mpr dvd))
  have one := Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr nz)
  have live := Finset.card_pos.mpr ⟨1,one⟩
  have cap := square_fiber_sharp h A squares
  omega

/-- The positive-input bound is attained: the fixed sums 1 and 4 admit
three positive inputs, with square roots 0, 0 and 3. -/
theorem sharp_control :
    ({1,9,10} : Finset ℕ).card=(4:ℕ).divisors.card ∧
    ∀ n∈({1,9,10} : Finset ℕ), ∃ w : ℤ, ((n:ℤ)-1-4)^2-4*1*4=w^2 := by
  refine ⟨by decide,?_⟩
  intro n hn
  simp only [mem_insert,mem_singleton] at hn
  rcases hn with rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨0,by decide⟩
  · exact ⟨3,by decide⟩

end PrimeFactors.SignedBandDivisorBound
