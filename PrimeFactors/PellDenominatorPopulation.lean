import PrimeFactors.WeightedMultiplierRoots
import PrimeFactors.SmoothSignedPairs
import PrimeFactors.PrimeGridWindowPopulation
import Mathlib.NumberTheory.Pell

/-! A finite upper bound on how many radicands have a norm-one Pell solution
with bounded positive denominator. The prime population is only used in the
final comparison. The counting argument applies to arbitrary integer radicands. -/
namespace PrimeFactors.PellDenominatorPopulation

open Finset
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- A nontrivial integral solution, with either sign of each coordinate allowed
by passing to absolute values. -/
def Admits (D Y : ℕ) : Prop := ∃ y ∈ Icc 1 Y, ∃ x : ℕ, x^2 = 1 + D*y^2

theorem admits_iff_integer (D Y : ℕ) : Admits D Y ↔
    ∃ x y : ℤ, 0 < y.natAbs ∧ y.natAbs ≤ Y ∧ x^2 - (D : ℤ)*y^2 = 1 := by
  constructor
  · rintro ⟨y,hy,x,he⟩
    refine ⟨x,y,(mem_Icc.mp hy).1,(mem_Icc.mp hy).2,?_⟩
    have h : (x : ℤ)^2 = 1 + D*(y : ℤ)^2 := by exact_mod_cast he
    linarith
  · rintro ⟨x,y,hy,high,he⟩
    refine ⟨y.natAbs,mem_Icc.mpr ⟨hy,high⟩,x.natAbs,?_⟩
    exact_mod_cast (show (x.natAbs : ℤ)^2 = 1 + D*(y.natAbs : ℤ)^2 by
      rw [Int.natAbs_sq,Int.natAbs_sq]; linarith)

theorem of_unit {D Y : ℕ} (a : Pell.Solution₁ (D : ℤ))
    (positive : 0 < a.y.natAbs) (small : a.y.natAbs ≤ Y) : Admits D Y := by
  exact (admits_iff_integer D Y).mpr ⟨a.x,a.y,positive,small,by linarith only [a.prop_x]⟩

noncomputable def hits (S : Finset ℕ) (c Y : ℕ) := S.filter fun n => Admits (c*n) Y

private noncomputable def row (S : Finset ℕ) (c y : ℕ) :=
  S.filter fun n => ∃ x : ℕ, x^2 = 1 + (c*n)*y^2

/-- For one denominator, the residue and quotient of a possible positive
numerator determine it, and hence determine the radicand. -/
theorem fixed_denominator (S : Finset ℕ) {R c y : ℕ} (hc : 0<c) (hy : 0<y)
    (size : ∀ n∈S, c*n<R^2) :
    (S.filter fun n => ∃ x : ℕ, x^2=1+(c*n)*y^2).card ≤
      2^(y.primeFactors.card+1)*(R/y+1) := by
  let F := row S c y
  let roots := (range (y^2)).filter fun a => a^2 ≡ 1 [MOD y^2]
  let box := roots ×ˢ range (R/y+1)
  let x (n : ℕ) := Nat.sqrt (1+(c*n)*y^2)
  have eq (n : ℕ) (hn : n∈F) : (x n)^2=1+(c*n)*y^2 := by
    obtain ⟨k,hk⟩ := (mem_filter.mp hn).2
    simp [x,←hk,Nat.sqrt_eq']
  let code (n : ℕ) := (x n % y^2, x n / y^2)
  have bound : F.card≤box.card := by
    apply card_le_card_of_injOn code
    · intro n hn
      have smaller := Nat.mul_lt_mul_of_pos_right (size n (mem_filter.mp hn).1) (pow_pos hy 2)
      have xn : x n≤R*y := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp (by
        rw [mul_pow,eq n hn]; omega)
      have xn' : x n / y^2 ≤ R/y := calc
        _ ≤ (R*y)/y^2 := Nat.div_le_div_right xn
        _ = R/y := by rw [sq,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ hy]
      apply mem_product.mpr
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hy 2)),?_⟩,
        mem_range.mpr (Nat.lt_succ_of_le xn')⟩
      apply ((Nat.mod_modEq (x n) (y^2)).pow 2).trans
      simp [Nat.ModEq,eq n hn,Nat.add_mod]
    · intro n hn n' hn' he
      have rem := congrArg Prod.fst he
      have quot := congrArg Prod.snd he
      change x n % y^2 = x n' % y^2 at rem
      change x n / y^2 = x n' / y^2 at quot
      have h : x n=x n' := by
        calc
          x n = x n%y^2 + y^2*(x n/y^2) := (Nat.mod_add_div ..).symm
          _ = x n' := by rw [rem,quot,Nat.mod_add_div]
      have h' : (x n)^2=(x n')^2 := congrArg (·^2) h
      rw [eq n hn,eq n' hn'] at h'
      exact Nat.eq_of_mul_eq_mul_left hc
        (Nat.eq_of_mul_eq_mul_right (pow_pos hy 2) (Nat.add_left_cancel h'))
  apply bound.trans
  simp only [box,card_product,card_range]
  exact Nat.mul_le_mul_right _ (WeightedMultiplierRoots.slope_count (t:=1) hy squarefree_one)

private theorem root_divisor_bound {y : ℕ} (hy : 0<y) :
    2^(y.primeFactors.card+1) ≤ 2*y.divisors.card := by
  have prod : (∏ _ ∈ y.primeFactors, 2) ≤ y.divisors.card := by
    rw [Nat.card_divisors hy.ne']
    apply prod_le_prod'
    intro p hp
    have pos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hy.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  simp only [prod_const] at prod
  simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 2 prod

/-- Each divisor decomposition y=a*b contributes 1/(a*b). Relaxing a*b≤Y to
a≤Y and b≤Y bounds the weighted sum by the square of a harmonic number. -/
theorem reciprocal_divisors (Y : ℕ) :
    (∑ y ∈ Icc 1 Y, (y.divisors.card : ℚ) / y) ≤ (harmonic Y)^2 := by
  let I := Icc 1 Y
  let w (p : ℕ×ℕ) : ℚ := (p.1 : ℚ)⁻¹ * (p.2 : ℚ)⁻¹
  have localSum (y : ℕ) :
      (y.divisors.card : ℚ)/y = ∑ z ∈ y.divisorsAntidiagonal, w z := by
    have card : y.divisorsAntidiagonal.card=y.divisors.card := by
      rw [←Nat.map_div_right_divisors,card_map]
    rw [←card,div_eq_mul_inv,←nsmul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro z hz
    have prod := (Nat.mem_divisorsAntidiagonal.mp hz).1
    dsimp [w]
    rw [←prod,Nat.cast_mul,mul_inv]
  have dis : Set.PairwiseDisjoint (I : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ ne
    apply Finset.disjoint_left.mpr
    intro z ha hb
    exact ne ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  have incl : I.biUnion Nat.divisorsAntidiagonal ⊆ I ×ˢ I := by
    intro z hz
    obtain ⟨y,hy,hz⟩ := mem_biUnion.mp hz
    have ha := Nat.fst_mem_divisors_of_mem_antidiagonal hz
    have hb := Nat.snd_mem_divisors_of_mem_antidiagonal hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
      (Nat.divisor_le ha).trans (mem_Icc.mp hy).2⟩,
      mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,(Nat.divisor_le hb).trans (mem_Icc.mp hy).2⟩⟩
  calc
    _ = ∑ z ∈ I.biUnion Nat.divisorsAntidiagonal, w z := by
      rw [sum_biUnion dis]; exact sum_congr rfl fun y _ => localSum y
    _ ≤ ∑ z ∈ I ×ˢ I, w z := sum_le_sum_of_subset_of_nonneg incl
      (fun z _ _ => by dsimp [w]; positivity)
    _ = _ := by simp [I,w,sum_product,harmonic_eq_sum_Icc,pow_two,sum_mul,mul_sum,mul_comm]

/-- Uniform over the population and over how the solution is selected. -/
theorem population_bound (S : Finset ℕ) {R c : ℕ} (Y : ℕ) (hc : 0<c)
    (size : ∀ n∈S, c*n<R^2) :
    ((hits S c Y).card : ℚ) ≤ 2*R*(harmonic Y)^2+2*Y*harmonic Y := by
  let I := Icc 1 Y
  have cover : hits S c Y ⊆ I.biUnion (row S c) := by
    intro n hn
    obtain ⟨hs,y,hy,x,hx⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hs,x,hx⟩⟩
  have natural : (hits S c Y).card ≤ ∑ y ∈ I, 2*y.divisors.card*(R/y+1) := by
    refine (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun y hy => ?_))
    have yp := (mem_Icc.mp hy).1
    exact (fixed_denominator S hc yp size).trans (Nat.mul_le_mul_right _ (root_divisor_bound yp))
  calc
    _ ≤ ((∑ y ∈ I, 2*y.divisors.card*(R/y+1) : ℕ) : ℚ) := by exact_mod_cast natural
    _ ≤ ∑ y ∈ I, (2*R*((y.divisors.card:ℚ)/y) + 2*y.divisors.card) := by
      push_cast
      apply sum_le_sum
      intro y _
      have cap := Nat.cast_div_le (α:=ℚ) (m:=R) (n:=y)
      calc
        _ ≤ 2*(y.divisors.card:ℚ)*((R:ℚ)/y+1) :=
          mul_le_mul_of_nonneg_left (add_le_add_right cap 1) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (reciprocal_divisors Y) (by positivity : 0≤(2:ℚ)*R)
      have h2 := mul_le_mul_of_nonneg_left (SmoothSignedPairs.divisor_sum Y)
        (by norm_num : (0:ℚ)≤2)
      exact (add_le_add h1 h2).trans_eq (by ring)

/-- The same product can choose between the two radicands. -/
noncomputable def either (S : Finset ℕ) (Y : ℕ) := hits S 1 Y ∪ hits S 2 Y

theorem either_bound (S : Finset ℕ) {R Y : ℕ} (size : ∀ n∈S, n<R^2)
    (H : ℕ) (cap : harmonic Y ≤ (H : ℚ)) :
    (either S Y).card ≤ 6*R*H^2+4*Y*H := by
  have first := population_bound S (R:=R) (c:=1) Y (by decide) (by simpa using size)
  have second := population_bound S (R:=2*R) (c:=2) Y (by decide) (by
    intro n hn; have h := size n hn; nlinarith)
  have both := card_union_le (hits S 1 Y) (hits S 2 Y)
  have hsum : ((either S Y).card : ℚ) ≤ (hits S 1 Y).card + (hits S 2 Y).card := by
    exact_mod_cast both
  have pos : 0 ≤ harmonic Y := by simp [harmonic_eq_sum_Icc]; positivity
  have mono := pow_le_pow_left₀ pos cap 2
  have h1 := mul_le_mul_of_nonneg_left mono (by positivity : 0 ≤ (6:ℚ)*R)
  have h2 := mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ (4:ℚ)*Y)
  exact_mod_cast (hsum.trans ((add_le_add first second).trans (by
    push_cast; linarith only [h1,h2] : _ ≤ (6:ℚ)*R*H^2+4*Y*H)))

private theorem harmonic_power_cap (j H : ℕ)
    (round : 1 + (j : ℝ)*0.693147181 ≤ H) : harmonic (2^j) ≤ (H : ℚ) := by
  have h := harmonic_le_one_add_log (2^j)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have l := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) j)
  exact_mod_cast h.trans (by linarith only [round,l] : 1 + (j:ℝ)*Real.log 2 ≤ H)

open PrimeGridWindowPopulation
open private PrimeFactors.PrimeGridWindowPopulation.bounds
  PrimeFactors.PrimeGridWindowPopulation.fraction from PrimeFactors.PrimeGridWindowPopulation

attribute [local irreducible] products hits either MixedPrefixSample.eligible

private theorem product_limit {n : ℕ} (hn : n∈products) : n < (2^1024)^2 := by
  rw [←pow_mul]
  exact (PrimeFactors.PrimeGridWindowPopulation.bounds (n:=n) hn).2

/-- A finite bound for every choice of radicands below the maximum
2,048-bit endpoint, including composite and prime radicands. -/
theorem explicit_count (S : Finset ℕ) (limit : ∀ n∈S, n<2^2048) :
    (either S (2^1024)).card ≤ 3035970*2^1024 := by
  have size : ∀ n∈S, n<(2^1024)^2 := by
    intro n hn; rw [←pow_mul]; exact limit n hn
  have cap := either_bound S (R:=2^1024) (Y:=2^1024) size
    711 (harmonic_power_cap 1024 711 (by norm_num))
  exact cap.trans (by decide +kernel)

/-- The absolute count also bounds every restricted product population whose
cardinality exceeds 2^1998, even if the restriction is correlated with the units. -/
theorem subpopulation (S : Finset ℕ) (limit : ∀ n∈S, n<2^2048) (large : 2^1998<S.card) :
    2^952 * (either S (2^1024)).card < S.card := by
  exact ((Nat.mul_le_mul_left (2^952) (explicit_count S limit)).trans
    (by decide +kernel : 2^952*(3035970*2^1024) ≤ 2^1998)).trans_lt large

/-- Strict population comparison for genuine, distinct full-width products of
two different 1,024-bit primes. The condition is existence of any solution for
either radicand, without a minimality assumption. -/
theorem full_width : 2^976 * (either products (2^1024)).card < products.card := by
  have count := explicit_count products (fun n hn => (PrimeFactors.PrimeGridWindowPopulation.bounds (n:=n) hn).2)
  exact PrimeFactors.PrimeGridWindowPopulation.fraction count (by decide +kernel)

/-- Even a denominator up to 2^1900 is rare in this population. -/
theorem larger_denominator : 2^109 * (either products (2^1900)).card < products.card := by
  have count := either_bound products (R:=2^1024) (Y:=2^1900) (fun _ hn => product_limit hn)
    1318 (harmonic_power_cap 1900 1318 (by norm_num))
  exact PrimeFactors.PrimeGridWindowPopulation.fraction count (by decide +kernel)

end PrimeFactors.PellDenominatorPopulation
