import PrimeFactors.SmoothedCharacterWindow
import PrimeFactors.QuotientStripSupportPopulation

/-! A lower bound on composite square candidates surviving all positive Jacobi
readings in a finite interval. The construction uses a Chebyshev prime supply
and a small table of multipliers, without factoring any of the periods. -/
namespace PrimeFactors.SmoothedSquareSurvivors

open Finset ChebyshevPrimePowers QuotientStripSupportPopulation SmoothedCharacterWindow

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Count actual square values in the filtered interval, excluding all primes. -/
noncomputable def falseSquares {k : ℕ} (D : Fin k → ℕ) (lo hi : ℕ) : Finset ℕ := by
  classical
  exact (candidates D lo hi).filter fun f => IsSquare f ∧ ¬ f.Prime

/-- The positive-sign tests cannot distinguish a square unit from a true hit. -/
theorem square_mem {k : ℕ} (D : Fin k → ℕ) {lo hi x : ℕ}
    (low : lo ≤ x^2) (high : x^2 ≤ hi) (wheel : x.Coprime 60)
    (units : ∀ i, x.Coprime (D i)) : x^2 ∈ falseSquares D lo hi := by
  classical
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨low,high⟩,wheel.pow_left 2,?_⟩,
    ⟨x,pow_two x⟩,Nat.Prime.not_prime_pow (by decide)⟩
  intro i
  rw [TwoCharacterWindow.char,Nat.cast_pow]
  exact jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact units i)

private theorem unpack {p : ℕ} (mem : p ∈ primesIn (2^501) (2^502)) :
    2^501 < p ∧ p ≤ 2^502 ∧ p.Prime := by
  simpa only [primesIn,mem_filter,mem_Ioc,and_assoc] using mem

attribute [local irreducible] primesIn

/-- Finite Chebyshev bounds supply the prime bases, including a reserve for
the primes dividing one of the proposed periods. -/
theorem prime_supply : 2^492+2^18 < (primesIn (2^501) (2^502)).card := by
  let C := (primesIn (2^501) (2^502)).card
  let m := 2^502/30
  have lo := (lower m).trans (Nat.mul_le_mul_left _ (L_mono (show 30*m≤2^502 by decide +kernel)))
  have hi := ChebyshevPrimeSample.upper L L_mono (fun _ h => L_crude h) step 7 (2^501) (by decide +kernel)
  have cut := lcm_cut (x:=2^501) (n:=2^502) (t:=2^251) (by positivity) (by decide +kernel) (by decide +kernel)
  have combined : 2^(39*m)≤2^(32768+ChebyshevPrimeSample.budget 7 (2^501)+502*(2^251+C)) := calc
    _ ≤ 2^32768*L (2^502) := lo
    _ ≤ 2^32768*(L (2^501)*(2^502)^(2^251+C)) := Nat.mul_le_mul_left _ cut
    _ ≤ 2^32768*(2^(ChebyshevPrimeSample.budget 7 (2^501))*(2^502)^(2^251+C)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
    _ = _ := by rw [←pow_mul,←pow_add,←pow_add,Nat.add_assoc]
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp combined
  have slack : 32768+ChebyshevPrimeSample.budget 7 (2^501)+502*(2^251+(2^492+2^18))<39*m := by decide +kernel
  change 2^492+2^18<C
  omega

private theorem factor_bound {d : ℕ} (size : d ≤ 2^1024) (dp : 0 < d) :
    d.primeFactors.card ≤ 1024 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p :=
      pow_card_le_prod _ _ _ fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd dp (Nat.prod_primeFactors_dvd d)
    _ ≤ _ := size

private def bin (p : ℕ) : Fin 16 :=
  ⟨((p-1-2^501)/2^497)%16, Nat.mod_lt _ (by decide)⟩

private theorem locate {p : ℕ} (low : 2^501 < p) (high : p ≤ 2^502) :
    (16+(bin p).val)*2^497 ≤ p ∧ p ≤ (17+(bin p).val)*2^497 := by
  simp only [bin]
  rw [Nat.mod_eq_of_lt (by omega : (p-1-2^501)/2^497 < 16)]
  omega

/-- A table of sixteen rescalings places the squares of all the prime bases
in the desired interval. Every multiplier is smaller than every base. -/
theorem good_bases (D : Fin 256 → ℕ) (Y : Fin 16 → ℕ) (lo hi : ℕ)
    (three : ∀ i, D i % 4 = 3) (size : ∀ i, D i ≤ 2^1024)
    (units : ∀ j, (Y j).Coprime 60 ∧ ∀ i, (Y j).Coprime (D i))
    (fits : ∀ j, 0 < Y j ∧ Y j < 2^501 ∧ lo ≤ (Y j*((16+j.val)*2^497))^2 ∧
      (Y j*((17+j.val)*2^497))^2 ≤ hi) :
    ∃ P : Finset ℕ, ∃ bin : ℕ → Fin 16, 2^492 < P.card ∧
      ∀ p ∈ P, 2^501 < p ∧ p ≤ 2^502 ∧ p.Prime ∧ lo ≤ (Y (bin p)*p)^2 ∧
        (Y (bin p)*p)^2 ≤ hi ∧ (Y (bin p)*p).Coprime 60 ∧
        ∀ i, (Y (bin p)*p).Coprime (D i) := by
  classical
  let bad := univ.biUnion fun i => (D i).primeFactors
  have positive (i) : 0 < D i := by have := three i; omega
  have small : bad.card ≤ 2^18 := calc
    _ ≤ ∑ i, (D i).primeFactors.card := card_biUnion_le
    _ ≤ ∑ _i : Fin 256, 1024 := sum_le_sum (fun i _ => factor_bound (size i) (positive i))
    _ = _ := by simp
  let P := primesIn (2^501) (2^502)
  have bound : 2^492 < (P \ bad).card := by
    have pool : 2^492+2^18 < P.card := prime_supply
    have cut : P.card ≤ (P \ bad).card+bad.card := card_le_card_sdiff_add_card
    omega
  refine ⟨P \ bad,bin,bound,?_⟩
  intro p hp
  obtain ⟨mem,miss⟩ := mem_sdiff.mp hp
  obtain ⟨low,high,pr⟩ := unpack mem
  obtain ⟨a,b⟩ := locate low high
  obtain ⟨_,_,l,h⟩ := fits (bin p)
  refine ⟨low,high,pr,l.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a) 2),
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ b) 2).trans h,?_,?_⟩
  · apply Nat.coprime_mul_iff_left.mpr
    refine ⟨(units (bin p)).1,pr.coprime_iff_not_dvd.mpr ?_⟩
    intro dv
    have := Nat.le_of_dvd (by decide : 0 < 60) dv
    omega
  · intro i
    apply Nat.coprime_mul_iff_left.mpr
    refine ⟨(units (bin p)).2 i,pr.coprime_iff_not_dvd.mpr ?_⟩
    intro dv
    exact miss (mem_biUnion.mpr ⟨i,mem_univ _,Nat.mem_primeFactors.mpr ⟨pr,dv,(positive i).ne'⟩⟩)

theorem many (D : Fin 256 → ℕ) (Y : Fin 16 → ℕ) (lo hi : ℕ)
    (three : ∀ i, D i % 4 = 3) (size : ∀ i, D i ≤ 2^1024)
    (units : ∀ j, (Y j).Coprime 60 ∧ ∀ i, (Y j).Coprime (D i))
    (fits : ∀ j, 0 < Y j ∧ Y j < 2^501 ∧ lo ≤ (Y j*((16+j.val)*2^497))^2 ∧
      (Y j*((17+j.val)*2^497))^2 ≤ hi) :
    2^492 < (falseSquares D lo hi).card := by
  obtain ⟨P,bin,bound,good⟩ := good_bases D Y lo hi three size units fits
  apply bound.trans_le
  apply card_le_card_of_injOn (fun p => (Y (bin p)*p)^2)
  · intro p hp
    obtain ⟨_,_,_,l,h,u,v⟩ := good p hp
    exact square_mem D l h u v
  intro p hp q hq same
  obtain ⟨low,_,pr,_⟩ := good p hp
  have qr := (good q hq).2.2.1
  have eq : Y (bin p)*p = Y (bin q)*q := Nat.pow_left_injective (by decide : 2 ≠ 0) same
  have dv : p ∣ Y (bin q)*q := eq ▸ dvd_mul_left p (Y (bin p))
  rcases pr.dvd_mul.mp dv with left|right
  · have := Nat.le_of_dvd (fits (bin q)).1 left
    exact False.elim ((not_le_of_gt low) (this.trans (fits (bin q)).2.1.le))
  exact ((Nat.dvd_prime qr).mp right).resolve_left pr.ne_one

end PrimeFactors.SmoothedSquareSurvivors
