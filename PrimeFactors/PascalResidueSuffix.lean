import PrimeFactors.FactorSumPascalCoefficient
import Mathlib.RingTheory.Coprime.Lemmas

/-! # The low digits of the reduced Pascal entry

For q=2u+1 and the canonical residue C in the second plateau, the
polynomial 4u³−(2C+1)u−N−C vanishes. At every dyadic precision each
residue of C specifies one u and conversely. This is a statement about
an already reduced observation. -/
namespace PrimeFactors.PascalResidueSuffix
open FactorSumPascalCoefficient
set_option exponentiation.threshold 4096

def equation (n c u : ℤ) := 4*u^3-(2*c+1)*u-n-c
def slope (c u : ℤ) := 12*u^2-(2*c+1)

private theorem odd_unit (a : ℤ) : IsCoprime (2:ℤ) (2*a+1) :=
  ⟨-a, 1, by ring⟩

private theorem unit_slope (c u : ℤ) : IsCoprime (2:ℤ) (slope c u) := by
  convert odd_unit (6*u^2-c-1) using 1
  unfold slope
  ring

/-- All input differences have exactly the same divisibility by a power
of two after evaluation. -/
theorem difference (n c x y : ℤ) (k : ℕ) :
    equation n c x ≡ equation n c y [ZMOD (2:ℤ)^k] ↔ x ≡ y [ZMOD (2:ℤ)^k] := by
  let a := 2*(x^2+x*y+y^2)-c-1
  have delta : equation n c y-equation n c x=(2*a+1)*(y-x) := by
    dsimp [equation,a]; ring
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,delta]
  exact ⟨(odd_unit a).pow_left.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

/-- As C varies with the trial value u fixed, the same equivalence holds. -/
theorem observation_difference (n u a b : ℤ) (k : ℕ) :
    equation n a u ≡ equation n b u [ZMOD (2:ℤ)^k] ↔ a ≡ b [ZMOD (2:ℤ)^k] := by
  have delta : equation n b u-equation n a u=(2*(-u-1)+1)*(b-a) := by
    unfold equation; ring
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,delta]
  exact ⟨(odd_unit (-u-1)).pow_left.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩

theorem actual {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) :
    equation (p*q) (raw (p*q)) (q/2:ℕ)=0 := by
  have h := raw_identity hp hq lt op oq bal
  have e : q=2*(q/2)+1 := by obtain ⟨j,hj⟩ := oq; omega
  have H := congrArg (fun x : ℕ => (x:ℤ)) h
  push_cast at H
  have E : (q:ℤ)=2*((q/2:ℕ):ℤ)+1 := by exact_mod_cast e
  rw [E] at H
  have value : (raw (p*q):ℤ)=2*((q/2:ℕ):ℤ)^2-(q/2:ℕ)-p := by nlinarith only [H]
  unfold equation
  rw [value,E]
  ring

/-- A residue supplied at k bits specifies precisely the low k bits of
half the odd larger prime. -/
theorem characterizes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (c x : ℤ) (k : ℕ)
    (reading : c ≡ raw (p*q) [ZMOD (2:ℤ)^k]) :
    equation (p*q) c x ≡ 0 [ZMOD (2:ℤ)^k] ↔ x ≡ (q/2:ℕ) [ZMOD (2:ℤ)^k] := by
  have change := (observation_difference (p*q) (q/2:ℕ) c (raw (p*q)) k).mpr reading
  rw [actual hp hq lt op oq bal] at change
  exact ⟨fun h => (difference ..).mp (h.trans change.symm),
    fun h => ((difference ..).mpr h).trans change⟩

/-- One step of linearization lifts t correct bits to 2t+2. The extra
two powers of two come from the coefficient of the cubic term. -/
theorem newton {n c x y v : ℤ} {t : ℕ} (correct : x ≡ y [ZMOD (2:ℤ)^t])
    (root : equation n c y ≡ 0 [ZMOD (2:ℤ)^(2*t+2)])
    (step : equation n c x+slope c x*(v-x) ≡ 0 [ZMOD (2:ℤ)^(2*t+2)]) :
    v ≡ y [ZMOD (2:ℤ)^(2*t+2)] := by
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp correct
  have rem : (2:ℤ)^(2*t+2) ∣ equation n c y-(equation n c x+slope c x*(y-x)) := by
    refine ⟨d^2*(2*x+y), ?_⟩
    calc
      _ = 4*(y-x)^2*(2*x+y) := by unfold equation slope; ring
      _ = _ := by rw [hd,pow_add,show 2*t=t*2 by omega,pow_mul]; ring
  have lin := (Int.modEq_iff_dvd.mpr rem).trans root
  have eq := Int.modEq_iff_dvd.mp (step.trans lin.symm)
  have div : (2:ℤ)^(2*t+2) ∣ slope c x*(y-v) := by
    convert eq using 1; ring
  exact Int.modEq_iff_dvd.mpr ((unit_slope c x).pow_left.dvd_of_dvd_mul_left div)

/-- Every target value is reached exactly once modulo each power of two,
including for parameters unrelated to actual prime factors. -/
theorem permutation (n c : ℤ) (k : ℕ) :
    Function.Bijective (fun u : ZMod (2^k) => 4*u^3-(2*(c:ZMod _)+1)*u-(n:ZMod _)-(c:ZMod _)) := by
  have inj : Function.Injective (fun u : ZMod (2^k) => 4*u^3-(2*(c:ZMod _)+1)*u-(n:ZMod _)-(c:ZMod _)) := by
    rintro u v eq
    obtain ⟨i,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective v
    have modEq : equation n c i ≡ equation n c j [ZMOD (2:ℤ)^k] := by
      rw [show (2:ℤ)^k=((2^k:ℕ):ℤ) by push_cast; rfl]
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      simpa only [equation,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_one,
        Int.cast_ofNat] using eq
    apply (ZMod.intCast_eq_intCast_iff ..).mpr
    push_cast
    exact (difference ..).mp modEq
  exact ⟨inj,Finite.surjective_of_injective inj⟩

def precision : ℕ → ℕ
  | 0 => 0
  | i+1 => 2*precision i+2

/-- Extended Euclid supplies the inverse of the odd slope. Reduction
after each update keeps the stored approximation within the new width. -/
def update (n c x : ℤ) (k : ℕ) :=
  let m := (2:ℤ)^k
  (x-Int.gcdB m (slope c x)*equation n c x)%m

def solve (n c : ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => update n c (solve n c i) (precision (i+1))

private theorem linearized (n c x : ℤ) (k : ℕ) :
    equation n c x+slope c x*(update n c x k-x) ≡ 0 [ZMOD (2:ℤ)^k] := by
  let m := (2:ℤ)^k
  let f := equation n c x
  let d := slope c x
  have cop : IsCoprime m d := (unit_slope c x).pow_left
  have h := Int.gcd_eq_gcd_ab m d
  rw [Int.isCoprime_iff_gcd_eq_one.mp cop, Nat.cast_one] at h
  have eq : f+d*((x-Int.gcdB m d*f)-x) ≡ 0 [ZMOD m] := by
    refine Int.modEq_iff_dvd.mpr ⟨-f*Int.gcdA m d,?_⟩
    linear_combination -f * h
  have rounded : update n c x k ≡ x-Int.gcdB m d*f [ZMOD m] := by
    dsimp only [update,m,d,f,Int.ModEq]
    rw [Int.emod_emod]
  exact ((Int.ModEq.refl f).add ((Int.ModEq.refl d).mul (rounded.sub (Int.ModEq.refl x)))).trans eq

theorem solve_correct (n c y : ℤ) (i : ℕ)
    (root : equation n c y ≡ 0 [ZMOD (2:ℤ)^(precision i)]) :
    solve n c i ≡ y [ZMOD (2:ℤ)^(precision i)] := by
  induction i with
  | zero => simp [precision,Int.ModEq]
  | succ i ih =>
    apply newton (ih (root.of_dvd (pow_dvd_pow _ (show precision i≤precision (i+1) by
      simp only [precision]; omega)))) root (linearized ..)

/-- Nine refinements on a supplied 1,022-bit suffix determine a 1,024-bit
larger prime: its top bit and its parity are already fixed. -/
theorem suffix_read {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p) (lo : 2^1023≤q) (hi : q<2^1024)
    (c : ℤ) (reading : c ≡ raw (p*q) [ZMOD (2:ℤ)^1022]) :
    (q:ℤ)=2^1023+2*(solve (p*q) c 9%(2^1022))+1 := by
  have r := (characterizes hp hq lt op oq bal c (q/2:ℕ) 1022 reading).mpr (Int.ModEq.refl _)
  have wt : precision 9=1022 := by decide
  have root : equation (p*q) c (q/2:ℕ) ≡ 0 [ZMOD (2:ℤ)^precision 9] := by rwa [wt]
  have got := solve_correct (p*q) c (q/2:ℕ) 9 root
  rw [wt] at got
  change solve (p*q) c 9%(2^1022)=_ at got
  rw [got]
  have half : (q:ℤ)=2*((q/2:ℕ):ℤ)+1 := by
    exact_mod_cast (show q=2*(q/2)+1 by obtain ⟨j,hj⟩ := oq; omega)
  have low : (2:ℤ)^1023≤q := by exact_mod_cast lo
  have high : (q:ℤ)<2^1024 := by exact_mod_cast hi
  have cut : (2:ℤ)^1023=2*2^1022 := by norm_num1
  have cap : (2:ℤ)^1024=4*2^1022 := by norm_num1
  let u := ((q/2:ℕ):ℤ)
  have lower : (2:ℤ)^1022≤u := by dsimp [u]; omega
  have upper : u-(2:ℤ)^1022<2^1022 := by dsimp [u]; omega
  have rem : u%2^1022=u-2^1022 := by
    have red := Int.emod_eq_of_lt (by omega : 0≤u-(2:ℤ)^1022) upper
    rwa [Int.sub_emod_right] at red
  change (q:ℤ)=2^1023+2*(u%2^1022)+1
  rw [rem]
  dsimp only [u]
  omega

end PrimeFactors.PascalResidueSuffix

