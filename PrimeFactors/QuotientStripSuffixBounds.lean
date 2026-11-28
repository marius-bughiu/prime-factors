import PrimeFactors.QuotientStripSuffixCurve
import PrimeFactors.QuotientStripLiftOccupancy
import PrimeFactors.QuotientStripLowWordAdvice

/-!
# Coverage limits for suffix-selected exact-product ratio formulas

Each odd suffix can choose different numerator and denominator polynomials
with arbitrary real coefficients. The formula reads the whole product and
succeeds if its returned interval of width `2^-683` contains the prime ratio.
The theorems compare successful pairs with the full eligible prime population.
-/

namespace PrimeFactors.QuotientStripSuffixBounds
open QuotientStripSuffixCurve QuotientStripLiftOccupancy MixedPrefixSample QuotientStripRatioPredictor
open scoped Polynomial
set_option exponentiation.threshold 4096

private theorem combine {k H A B E C : ℕ} (kp : 0<k) (a : A<2^k) (b : B<2^k)
    (ab : A*B<2^k) (wr : (2^k)^2=2^E) (ha : 2^k*A=3*H) (hb : 2^k*B=4*H)
    (budget : 2^k/2+40*A*B/3≤C) : RectangleCap (2^E) H C := by
  intro w _ wo lo hi T rows
  apply le_trans _ budget
  apply physical (k:=k) (lo:=lo) (hi:=hi) kp wo a b ab
  intro z zm
  simpa only [ha,hb,wr] using rows z zm

private theorem cap512 : RectangleCap (2^512) (2^380) (3*2^255) := by
  intro w _ wo a b T rows
  exact (physical_512 wo T rows).trans (by decide +kernel)

private theorem cap1024 : RectangleCap (2^1024) (2^764) (3*2^511) := by
  apply combine (k:=512) (A:=3*2^252) (B:=4*2^252) <;> decide +kernel

private theorem cap1280 : RectangleCap (2^1280) (2^956) (3*2^639) := by
  apply combine (k:=640) (A:=3*2^316) (B:=4*2^316) <;> decide +kernel

theorem suffix_512 {e : ℕ} (read : e≤512) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^579*(rationalHits e A B).card<eligible.card :=
  at_512 read cap512 A B degrees

theorem suffix_1024 {e : ℕ} (read : e≤1024) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^195*(rationalHits e A B).card<eligible.card :=
  at_1024 read cap1024 A B degrees

theorem suffix_1280 {e : ℕ} (read : e≤1280) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^3*(rationalHits e A B).card<eligible.card :=
  at_1280 read cap1280 A B degrees

/-- Any suffix lookup with real-valued entries is a degree-zero formula. -/
theorem lookup_eq (e : ℕ) (lower : ℕ→ℝ) :
    QuotientStripLowWordAdvice.hits e lower =
      rationalHits e (fun w => Polynomial.C (lower w)) (fun _ => 1) := by
  classical
  ext z
  simp [QuotientStripLowWordAdvice.hits,rationalHits,Fits,RationalPredictionTurns.ratio]

private theorem lookup_fraction {e used H C K bits : ℕ} (read : used≤e+1)
    (cap : RectangleCap (2^(e+1)) H C) (hp : 0<H) (kp : 0<K)
    (sc : K*H=X) (prec : K≤2^683) (lower : ℕ→ℝ)
    (budget : 21000000*2^bits*(2^e*((2*K+1)*C))≤2^2046) :
    2^bits*(QuotientStripLowWordAdvice.hits used lower).card<eligible.card := by
  rw [lookup_eq]
  apply fraction (d:=0) read cap hp kp sc prec _ _ (fun w => by simp)
  simpa only [Nat.mul_zero,Nat.zero_add,Nat.one_mul] using budget

theorem lookup_512 {e : ℕ} (read : e≤512) (lower : ℕ→ℝ) :
    2^610*(QuotientStripLowWordAdvice.hits e lower).card<eligible.card :=
  lookup_fraction (e:=511) (K:=2^643) read cap512 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower (by decide +kernel)

theorem lookup_1024 {e : ℕ} (read : e≤1024) (lower : ℕ→ℝ) :
    2^226*(QuotientStripLowWordAdvice.hits e lower).card<eligible.card :=
  lookup_fraction (e:=1023) (K:=2^259) read cap1024 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower (by decide +kernel)

theorem lookup_1280 {e : ℕ} (read : e≤1280) (lower : ℕ→ℝ) :
    2^34*(QuotientStripLowWordAdvice.hits e lower).card<eligible.card :=
  lookup_fraction (e:=1279) (K:=2^67) read cap1280 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) lower (by decide +kernel)

end PrimeFactors.QuotientStripSuffixBounds
