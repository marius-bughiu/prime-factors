import PrimeFactors.ExtensionTrace
import PrimeFactors.ShiftedResidues
import PrimeFactors.SumResidueGainPopulation
import PrimeFactors.PositiveTwoChartBudget
import PrimeFactors.HalfPeriodWindow
import PrimeFactors.PositiveTwoNormDecision

/-! # Local square sieves on the two positive-two norm charts

The shared polynomial 2x²−b has b=N in the even chart and b=2N in the
odd chart. The latter polynomial is four times the second chart's root
test. We count accepted coordinates, including the zero radicand, rather
than counting the number of square roots.
-/

namespace PrimeFactors.QuadraticNormChartWheel

set_option exponentiation.threshold 4096

open Finset
open scoped Classical
open private PrimeFactors.ExtensionTrace.shifted_square from PrimeFactors.ExtensionTrace
open private PrimeFactors.squareIndicator PrimeFactors.twice_squareIndicator from PrimeFactors.ShiftedResidues
open private PrimeFactors.SumResidueGainPopulation.crt PrimeFactors.SumResidueGainPopulation.local_inputs
  from PrimeFactors.SumResidueGainPopulation
open private PrimeFactors.PositiveTwoChartBudget.scale from PrimeFactors.PositiveTwoChartBudget

def good {m : ℕ} (b : ℕ) (x : ZMod m) : Prop := IsSquare (2*x^2-b)

noncomputable def count (m b : ℕ) := Nat.card {x : ZMod m // good b x}

/-- Projected root count at one odd prime, with a full contribution at
radicand zero. The hypothesis excludes primes dividing the constant. -/
theorem prime_count {p b : ℕ} [Fact p.Prime] (odd : p ≠ 2) (unit : (b:ZMod p) ≠ 0) :
    2*(count p b:ℤ) = p+1 - quadraticChar (ZMod p) 2 + quadraticChar (ZMod p) (2*b) := by
  classical
  have ch : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have two : (2:ZMod p) ≠ 0 := Ring.two_ne_zero ch
  let d : ZMod p := b/2
  have dn : d ≠ 0 := div_ne_zero unit two
  have ident (x : ZMod p) : 2*x^2-b = 2*(x^2-d) := by dsimp [d]; field_simp; ring
  have eq (x : ZMod p) : 2*x^2-b=0 ↔ x^2=d := by rw [ident, mul_eq_zero, or_iff_right two, sub_eq_zero]
  have trace : (∑ x : ZMod p, quadraticChar (ZMod p) (2*x^2-b)) = -quadraticChar (ZMod p) 2 := by
    simp_rw [ident, map_mul, ← mul_sum, PrimeFactors.ExtensionTrace.shifted_square ch d, if_neg dn]
    ring
  have zeros : (∑ x : ZMod p, if 2*x^2-b=0 then (1:ℤ) else 0) = quadraticChar (ZMod p) d+1 := by
    simp_rw [eq]
    rw [sum_boole]
    simpa only [Set.toFinset_setOf] using quadraticChar_card_sqrts ch d
  have chi : quadraticChar (ZMod p) d = quadraticChar (ZMod p) (2*b) := by
    have same : 2*(b:ZMod p) = 2^2*d := by dsimp [d]; field_simp; ring
    rw [same, map_mul, quadraticChar_sq_one' two, one_mul]
  have total : (count p b:ℤ) = ∑ x : ZMod p, PrimeFactors.squareIndicator (2*x^2-b) := by
    simp only [PrimeFactors.squareIndicator, sum_boole, count, Nat.card_eq_fintype_card,
      Fintype.card_subtype, good]
  rw [total, mul_sum]
  simp_rw [PrimeFactors.twice_squareIndicator, sum_add_distrib]
  rw [trace, zeros, chi]
  simp
  ring

/-- Odd-chart square test written as its division-free polynomial. -/
theorem odd_chart {p n : ℕ} [Fact p.Prime] (odd : p ≠ 2) (x : ZMod p) :
    good (2*n) x ↔ IsSquare ((x^2-n)/2) := by
  have two : (2:ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have form : 2*x^2-(2*n:ℕ) = 2^2*((x^2-n)/2) := by push_cast; field_simp; ring
  unfold good
  rw [form]
  constructor
  · rintro ⟨z,eq⟩
    refine ⟨z/2,?_⟩
    field_simp at eq ⊢
    linear_combination eq
  · rintro ⟨z,eq⟩
    exact ⟨2*z, by rw [eq]; ring⟩

theorem chart_counts {p n : ℕ} [Fact p.Prime] (odd : p ≠ 2) (unit : (n:ZMod p) ≠ 0) :
    2*(count p n:ℤ) = p+1-quadraticChar (ZMod p) 2+quadraticChar (ZMod p) (2*n) ∧
    2*(count p (2*n):ℤ) = p+1-quadraticChar (ZMod p) 2+quadraticChar (ZMod p) n := by
  have two : (2:ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨prime_count odd unit,?_⟩
  have second := prime_count (p:=p) (b:=2*n) odd (by push_cast; exact mul_ne_zero two unit)
  push_cast at second
  rw [show 2*(2*(n:ZMod p)) = 2^2*n by ring, map_mul, quadraticChar_sq_one' two, one_mul] at second
  exact second

/-- Exact multiplication of the local counts for a squarefree positive
wheel. IsSquare over the wheel is equivalent to its coordinate conditions. -/
theorem wheel_count {m : ℕ} (sf : Squarefree m) (b : ℕ) :
    count m b = ∏ i : SumResidueGainPopulation.Places m, count i.val b := by
  classical
  let e := PrimeFactors.SumResidueGainPopulation.crt sf
  let A := fun (i : SumResidueGainPopulation.Places m) (x : ZMod i.val) => good b x
  have changeOfBase (x : ZMod m) : good b x ↔ ∀ i, A i (e x i) := by
    have eval (i : SumResidueGainPopulation.Places m) :
        e (2*x^2-b) i = 2*(e x i)^2-b := by
      rw [show (2:ZMod m)=1+1 by norm_num,map_sub,map_mul,map_add,map_one,map_pow,map_natCast]
      change (1+1)*(e x i)^2-b = _
      ring
    constructor
    · rintro ⟨z,eq⟩ i
      refine ⟨e z i,?_⟩
      rw [←eval,eq,map_mul,Pi.mul_apply]
    · intro valid
      choose z hz using valid
      refine ⟨e.symm z, e.injective ?_⟩
      rw [map_mul, e.apply_symm_apply]
      exact funext fun i => (eval i).trans (hz i)
  have total := Nat.card_congr ((e.toEquiv.subtypeEquiv (p:=fun x => good b x)
    (q:=fun z => ∀ i, A i (z i)) changeOfBase).trans (Equiv.subtypePiEquivPi (p:=A)))
  exact total.trans Nat.card_pi

private theorem three_values : ∀ z : ZMod 3, (2:ZMod 3) ≠ z*z := by decide +kernel
private theorem five_values : ∀ z : ZMod 5, (2:ZMod 5) ≠ z*z := by decide +kernel

private theorem three_sign : quadraticChar (ZMod 3) (2:ZMod 3) = -1 := by
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  rintro ⟨x, eq⟩
  exact three_values x eq

/-- At three exactly one chart rejects a residue. The other retains every
coordinate. Which chart benefits is determined by the product modulo three. -/
theorem mod_three {n : ℕ} (unit : n%3 ≠ 0) :
    count 3 n = (if n%3=1 then 2 else 3) ∧
    count 3 (2*n) = (if n%3=1 then 3 else 2) := by
  have nz : (n:ZMod 3) ≠ 0 := fun z => unit (Nat.mod_eq_zero_of_dvd
    ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z))
  obtain ⟨ev,od⟩ := chart_counts (p:=3) (by decide) nz
  have rem : n%3=1 ∨ n%3=2 := by omega
  rcases rem with first | second
  · have nc : (n:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff n 1 3).mpr first
    rw [nc, mul_one, three_sign] at ev
    rw [nc, three_sign, map_one] at od
    simp only [first, if_true]
    omega
  · have nc : (n:ZMod 3)=2 := (ZMod.natCast_eq_natCast_iff n 2 3).mpr second
    rw [nc, show (2:ZMod 3)*2=1 by decide +kernel, map_one, three_sign] at ev
    rw [nc, three_sign] at od
    rw [if_neg (by omega : n%3 ≠ 1), if_neg (by omega : n%3 ≠ 1)]
    omega

/-- If α,β are the per-coordinate densities after any fixed sieve, the
variable part of the leading cost is (α+2β)y−βx on 2y²−x²=n.
The squared cost attains its lower bound exactly at (α+2β)x=2βy. -/
theorem weighted_optimum {a b x y n : ℝ} (form : n=2*y^2-x^2) :
    2*((a+2*b)*y-b*x)^2 - ((a+2*b)^2-2*b^2)*n = ((a+2*b)*x-2*b*y)^2 ∧
    (2*((a+2*b)*y-b*x)^2 = ((a+2*b)^2-2*b^2)*n ↔ (a+2*b)*x=2*b*y) := by
  have eq : 2*((a+2*b)*y-b*x)^2 - ((a+2*b)^2-2*b^2)*n = ((a+2*b)*x-2*b*y)^2 := by
    rw [form]
    ring
  refine ⟨eq,?_⟩
  rw [←sub_eq_zero, eq, sq_eq_zero_iff, sub_eq_zero]

/-- Squared cutoffs for the optimum after the mod-three filter. -/
theorem mod_three_cuts {x y n : ℝ} (form : n=2*y^2-x^2) :
    (5*x=3*y → 41*y^2=25*n ∧ 41*(2*y-x)^2=49*n) ∧
    (5*x=2*y → 46*y^2=25*n ∧ 46*(2*y-x)^2=64*n) := by
  rw [form]
  constructor <;> intro ratio
  · have xeq : x=3*y/5 := by linarith only [ratio]
    rw [xeq]
    constructor <;> ring
  · have xeq : x=2*y/5 := by linarith only [ratio]
    rw [xeq]
    constructor <;> ring

private theorem local_lower {p b : ℕ} [Fact p.Prime] (odd : p≠2) (unit : (b:ZMod p)≠0) :
    p ≤ (count p b)^2 := by
  have charNe : (2:ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have h := prime_count odd unit
  have chi := quadraticChar_dichotomy (mul_ne_zero charNe unit)
  have sign := quadraticChar_dichotomy charNe
  have prime := (Fact.out : p.Prime)
  by_cases small : p < 7
  · have cases : p=3 ∨ p=5 := by
      interval_cases p <;> norm_num at prime odd ⊢
    have minus : quadraticChar (ZMod p) (2:ZMod p) = -1 := by
      apply quadraticChar_neg_one_iff_not_isSquare.mpr
      rcases cases with rfl | rfl
      · rintro ⟨x,eq⟩
        exact three_values x eq
      · rintro ⟨x,eq⟩
        exact five_values x eq
    rcases cases with rfl | rfl <;> rw [minus] at h
    · have low : 2 ≤ count 3 b := by omega
      exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_left low 2)
    · have low : 3 ≤ count 5 b := by omega
      exact (by decide : 5≤3^2).trans (Nat.pow_le_pow_left low 2)
  · have bound : p ≤ 2*count p b+1 := by rcases sign with a|a <;> rcases chi with c|c <;> omega
    have floor : 3 ≤ count p b := by omega
    have product := Nat.mul_le_mul_left (count p b) floor
    nlinarith only [product,bound,floor]

/-- Every such wheel retains at least its square root in complete-period
residue classes, uniformly in the unit constant. -/
theorem wheel_lower {m b : ℕ} (sf : Squarefree m) (odd : m.Coprime 2) (unit : m.Coprime b) :
    m ≤ (count m b)^2 := by
  classical
  rw [wheel_count sf]
  let P := SumResidueGainPopulation.Places m
  have prod : (∏ i : P, i.val) = m :=
    (prod_coe_sort m.primeFactors id).trans (Nat.prod_primeFactors_of_squarefree sf)
  calc
    m = ∏ i : SumResidueGainPopulation.Places m, i.val := prod.symm
    _ ≤ ∏ i : SumResidueGainPopulation.Places m, (count i.val b)^2 := by
      apply prod_le_prod'
      intro i _
      letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
      have well := PrimeFactors.SumResidueGainPopulation.local_inputs odd unit i
      exact local_lower well.1 well.2
    _ = _ := Finset.prod_pow ..

/-- Indices in a finite chart progression whose radicand passes the wheel. -/
noncomputable def admitted {m : ℕ} [NeZero m] (b first step L : ℕ) : Finset ℕ :=
  CharacterInterval.surviving (univ.filter (good (m:=m) b)) first step L

/-- Each complete period contributes every accepted residue once when the
step is a unit modulo the wheel. The incomplete final period is discarded. -/
theorem period_floor {m : ℕ} [NeZero m] (b first step L : ℕ) (unit : step.Coprime m) :
    (L/m)*count m b ≤ (admitted (m:=m) b first step L).card := by
  let A := univ.filter (good (m:=m) b)
  have card : A.card = count m b := by
    simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype, A]
  have invertible : IsUnit (step : ZMod m) := by
    rw [← ZMod.coe_unitOfCoprime step unit]
    exact Units.isUnit _
  rw [←card, ←HalfPeriodWindow.full_periods A first step (L/m) invertible]
  exact card_le_card (filter_subset_filter _ (range_mono (Nat.div_mul_le_self L m)))

/-- Count and index the even chart starting at its first even coordinate. -/
def firstEven (n : ℕ) := 2*(PositiveTwoChartBudget.evenLower n/2+1)

theorem even_locations {n m : ℕ} [NeZero m] {y : ℕ} :
    (y ∈ PositiveTwoChartBudget.evenYs n ∧ good (m:=m) n y) ↔
    ∃ i ∈ admitted (m:=m) n (firstEven n) 2 (PositiveTwoChartBudget.evenCost n),
      y = firstEven n+2*i := by
  let A := PositiveTwoChartBudget.evenLower n
  let B := PositiveTwoChartBudget.evenUpper n
  have ordered : A ≤ B := Nat.sqrt_le_sqrt (by omega)
  simp only [PositiveTwoChartBudget.evenYs, admitted, CharacterInterval.surviving,
    mem_filter, mem_univ, true_and, mem_range, mem_Ioc]
  constructor
  · rintro ⟨⟨⟨low,high⟩,even⟩,accepted⟩
    let i := y/2-(A/2+1)
    have eq : y = firstEven n + 2*i := by
      change A<y at low
      change y=2*(A/2+1)+2*(y/2-(A/2+1))
      omega
    refine ⟨i, ⟨?_,?_⟩, eq⟩
    · change i < B/2-A/2
      change y≤B at high
      dsimp only [i]
      omega
    · rw [eq] at accepted
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using accepted
  · rintro ⟨i,⟨bound,accepted⟩,rfl⟩
    change i < B/2-A/2 at bound
    constructor
    · change (A<2*(A/2+1)+2*i ∧ 2*(A/2+1)+2*i≤B) ∧ (2*(A/2+1)+2*i)%2=0
      omega
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using accepted

/-- The even chart alone contains at least this many rows at the full width. -/
private theorem even_length {n : ℕ} (big : 2^2047 ≤ n) :
    2^1017 + 2^128 ≤ PositiveTwoChartBudget.evenCost n := by
  have r : 2^1023 ≤ n.sqrt :=
    Nat.le_sqrt'.mpr ((by decide +kernel : ((2:ℕ)^1023)^2≤2^2047).trans big)
  have small := (PrimeFactors.PositiveTwoChartBudget.scale (n:=n) (d:=2) (s:=1) (k:=707106)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).2
  simp only [one_mul] at small
  have large := (PrimeFactors.PositiveTwoChartBudget.scale (n:=n) (d:=7) (s:=4) (k:=755928)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).1
  change 1000000*PositiveTwoChartBudget.evenLower n < 707107*(n.sqrt+1) at small
  change 755928*n.sqrt < 1000000*(PositiveTwoChartBudget.evenUpper n+1) at large
  unfold PositiveTwoChartBudget.evenCost
  omega

/-- For all squarefree odd wheels up to 128 bits, every 2,048-bit product
coprime to the wheel leaves at least 2^953 even-chart candidates. In a
negative instance all those rows are local false positives. -/
theorem full_size {n m : ℕ} [NeZero m] (big : 2^2047 ≤ n) (short : m ≤ 2^128)
    (sf : Squarefree m) (odd : m.Coprime 2) (unit : m.Coprime n) :
    2^953 ≤ (admitted (m:=m) n (firstEven n) 2 (PositiveTwoChartBudget.evenCost n)).card := by
  let L := PositiveTwoChartBudget.evenCost n
  let C := count m n
  have mp := NeZero.pos m
  have cp : m ≤ C^2 := wheel_lower sf odd unit
  have density : m ≤ 2^64*C := by
    have compare := Nat.mul_le_mul cp short
    have squares : m^2 ≤ (2^64*C)^2 := by
      calc
        m^2 = m*m := pow_two _
        _ ≤ C^2*2^128 := compare
        _ = (2^64*C)^2 := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp squares
  have whole : 2^1017 + 2^128 ≤ L := even_length big
  have power : 2^1017 + m ≤ L := by omega
  have covered : 2^1017 ≤ L/m*m := by
    have remainder := Nat.mod_lt L mp
    have eq := Nat.div_add_mod L m
    rw [mul_comm m] at eq
    omega
  have scaled := covered.trans (Nat.mul_le_mul_left (L/m) density)
  have converted : 2^64*(2^953) ≤ 2^64*((L/m)*C) := by
    rw [←pow_add]
    exact scaled.trans_eq (by ring)
  have bound := Nat.le_of_mul_le_mul_left converted (by positivity)
  exact bound.trans (period_floor n (firstEven n) 2 L odd.symm)

/-- On a negative square decision every surviving index is a false positive
for the integer equation, even when the wheel depends on the given input. -/
theorem false_positives {n m : ℕ} [NeZero m] (sf : Squarefree n) (br : n%8=7)
    (negative : ¬IsSquare (2:ZMod n)) {i : ℕ}
    (hit : i ∈ admitted (m:=m) n (firstEven n) 2 (PositiveTwoChartBudget.evenCost n)) :
    let y := firstEven n+2*i
    good (m:=m) n y ∧ ¬∃ x : ℕ, x^2+n=2*y^2 := by
  obtain ⟨within,passed⟩ := (even_locations (n:=n) (m:=m) (y:=firstEven n+2*i)).mpr ⟨i,hit,rfl⟩
  obtain ⟨⟨lo,hi⟩,even⟩ := (mem_filter.mp within).imp mem_Ioc.mp id
  refine ⟨passed,?_⟩
  rintro ⟨x,eq⟩
  exact negative ((PositiveTwoNormDecision.square_iff sf br).mpr (Or.inl ⟨_,x,lo,hi,even,eq⟩))

/-- For the small controls, enumerate every possible local square root. The
equation is written without natural subtraction. -/
private def localTest (p b x : ℕ) : Bool := (List.range p).any fun r =>
  (2*x^2)%p == (r^2+b)%p

private theorem localTest_iff {p : ℕ} [NeZero p] (b x : ℕ) :
    localTest p b x = true ↔ good (m:=p) b x := by
  simp only [localTest, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨r, _, h⟩
    have eq := (ZMod.natCast_eq_natCast_iff (2*x^2) (r^2+b) p).mpr h
    push_cast at eq
    exact ⟨(r:ZMod p), by rw [eq]; ring⟩
  · rintro ⟨r, h⟩
    refine ⟨r.val, ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination h

/-- Exhaust both fixed control intervals. Each coordinate is counted once if
it has the required parity or mod-sixteen class and passes every listed prime. -/
private def controlCounts (primes : List ℕ) (n ylo yhi ulo uhi : ℕ) : ℕ × ℕ :=
  let ys := (List.range (yhi-ylo)).countP fun k =>
    let y := ylo+k+1
    y%2 == 0 && primes.all fun p => localTest p n y
  let us := (List.range (uhi-ulo)).countP fun k =>
    let u := ulo+k+1
    u^2%16 == (n+2)%16 && primes.all fun p => localTest p (2*n) u
  (ys,us)

/-- Counts of actual modular passes, in the even and odd charts respectively.
Multiplying the local primes gives the wheels 105 and 1155. -/
theorem classroom_controls :
    controlCounts [3,5,7] 568759 533 570 754 855 = (4,11) ∧
    controlCounts [3,5,7,11] 568759 533 570 754 855 = (2,5) ∧
    controlCounts [3,5,7] 830903 644 689 911 1033 = (9,3) ∧
    controlCounts [3,5,7,11] 830903 644 689 911 1033 = (5,1) := by
  decide +kernel

/-- The remaining odd row of the negative control passes modulo 1155
with the explicit local root 23. Two adjacent integer squares exclude it. -/
theorem spurious_odd_control :
    (971^2-830903)/2=55969 ∧ 55969 ≡ 23^2 [MOD 1155] ∧
    236^2 < 55969 ∧ 55969 < 237^2 := by decide +kernel

end PrimeFactors.QuadraticNormChartWheel
