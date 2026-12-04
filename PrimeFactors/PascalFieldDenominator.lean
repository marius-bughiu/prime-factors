import PrimeFactors.PascalMaskDenominator

/-! The minimal cyclic denominator of a repeated block word over an arbitrary
field. The proof uses Bézout identities and polynomial divisibility, including
when the characteristic divides the period. -/

namespace PrimeFactors.PascalFieldDenominator

open Finset Polynomial
open scoped Classical Polynomial

variable {K : Type*} [Field K]

/-- Repeat each block coefficient at p consecutive positions. -/
noncomputable def repeatBlock (K : Type*) [Semiring K] (p : ℕ) : K[X] :=
  ∑ i ∈ range p, X^i

/-- The extra linear factor survives exactly when the block's coefficient sum
is nonzero in the coefficient field. -/
noncomputable def denominator (p q : ℕ) (P : K[X]) : K[X] :=
  if P.eval 1 = 0 then expand K p (cyclotomic q K)
  else (X-1) * expand K p (cyclotomic q K)

private theorem repeat_ne_zero {p : ℕ} (hp : 0 < p) : repeatBlock K p ≠ 0 := by
  intro zero
  have coeff := congrArg (fun f : K[X] => f.coeff 0) zero
  simp [repeatBlock, finset_sum_coeff, coeff_X_pow, hp] at coeff

private theorem factor_period (p : ℕ) {q : ℕ} (hq : q.Prime) :
    X^(p*q)-1 = repeatBlock K p * ((X-1) * expand K p (cyclotomic q K)) := by
  letI : Fact q.Prime := ⟨hq⟩
  have expanded := congrArg (expand K p) (cyclotomic_prime_mul_X_sub_one K q)
  simp only [map_mul,map_sub,map_one,map_pow,expand_X,←pow_mul] at expanded
  rw [←mul_assoc,repeatBlock,geom_sum_mul]
  exact expanded.symm.trans (mul_comm _ _)

private theorem at_one (p : ℕ) (P : K[X]) : (expand K p P).eval 1 = P.eval 1 := by
  rw [expand_eval,one_pow]

private theorem root_iff (p : ℕ) (P : K[X]) :
    ((X : K[X])-1) ∣ expand K p P ↔ P.eval 1 = 0 := by
  rw [←C_1,dvd_iff_isRoot,IsRoot.def,at_one]

/-- The criterion for every cyclic annihilator of the repeated polynomial.
The only coprimality assumption is before the substitution X ↦ X^p. -/
theorem annihilator {p q : ℕ} {P : K[X]} (hp : 0 < p) (hq : q.Prime)
    (cop : IsCoprime (cyclotomic q K) P) (V : K[X]) :
    X^(p*q)-1 ∣ (repeatBlock K p * expand K p P)*V ↔ denominator p q P ∣ V := by
  have lifted := cop.map (expand K p).toRingHom
  change IsCoprime (expand K p (cyclotomic q K)) (expand K p P) at lifted
  rw [factor_period p hq,mul_assoc,mul_dvd_mul_iff_left (repeat_ne_zero hp),denominator]
  by_cases zero : P.eval 1 = 0
  · rw [if_pos zero]
    constructor
    · intro divides
      exact lifted.dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans divides)
    · intro divides
      exact mul_dvd_mul ((root_iff p P).mpr zero) divides
  · rw [if_neg zero]
    have irreducible : Irreducible ((X : K[X])-1) := by simpa using irreducible_X_sub_C (1:K)
    have reduced := (irreducible.coprime_iff_not_dvd.mpr (fun divides => zero ((root_iff p P).mp divides))).mul_left lifted
    exact ⟨reduced.dvd_of_dvd_mul_left,fun divides => divides.trans (dvd_mul_left ..)⟩

/-- In characteristic q the local cyclotomic polynomial vanishes at one, so
the assumed Bézout identity forces the branch with the extra linear factor. -/
theorem nonzero_at_one_of_char {q : ℕ} {P : K[X]} (hq : q.Prime)
    (characteristic : (q : K) = 0) (cop : IsCoprime (cyclotomic q K) P) : P.eval 1 ≠ 0 := by
  letI : Fact q.Prime := ⟨hq⟩
  have cyclo : (cyclotomic q K).eval 1 = 0 := by
    simpa [cyclotomic_prime, Polynomial.eval_finset_sum] using characteristic
  rintro zero
  obtain ⟨A,B,id⟩ := cop
  have := congrArg (Polynomial.eval (1:K)) id
  simp [cyclo,zero] at this

/-- Apply the field result to any supplied original period polynomial with a
verified block decomposition. -/
theorem whole_period {p q : ℕ} {P W : K[X]} (hp : 0 < p) (hq : q.Prime)
    (cop : IsCoprime (cyclotomic q K) P)
    (period : W = repeatBlock K p * expand K p P) (V : K[X]) :
    X^(p*q)-1 ∣ W*V ↔ denominator p q P ∣ V := by
  rw [period,annihilator hp hq cop]

theorem denominator_monic {p q : ℕ} {P : K[X]} (hp : 0 < p) :
    (denominator p q P).Monic := by
  have expanded := (monic_expand_iff hp).mpr (cyclotomic.monic q K)
  unfold denominator
  split
  · exact expanded
  · exact (show ((X : K[X])-1).Monic by simpa using monic_X_sub_C (1:K)).mul expanded

theorem denominator_degree {p q : ℕ} (hp : 0 < p) (hq : q.Prime) (P : K[X]) :
    (denominator p q P).natDegree = p*(q-1) + (if P.eval 1 = 0 then 0 else 1) := by
  by_cases zero : P.eval 1 = 0
  · simp [denominator,zero,natDegree_expand,natDegree_cyclotomic,Nat.totient_prime hq,Nat.mul_comm]
  · have lifted := (monic_expand_iff hp).mpr (cyclotomic.monic q K)
    have xn := (monic_X_sub_C (1:K)).ne_zero
    rw [denominator,if_neg zero,natDegree_mul (by simpa using xn) lifted.ne_zero,natDegree_expand,
      natDegree_cyclotomic,Nat.totient_prime hq,←C_1,natDegree_X_sub_C,if_neg zero]
    ac_rfl

/-- The nonzero cyclic annihilators of a given period attain exactly this
least degree, including when the period polynomial has repeated roots. -/
theorem least_order {p q : ℕ} {P W : K[X]} (hp : 0 < p) (hq : q.Prime)
    (cop : IsCoprime (cyclotomic q K) P)
    (period : W = repeatBlock K p * expand K p P) :
    IsLeast {d : ℕ | ∃ V : K[X], V ≠ 0 ∧ V.natDegree = d ∧ X^(p*q)-1 ∣ W*V}
      (p*(q-1) + if P.eval 1 = 0 then 0 else 1) := by
  let D := denominator p q P
  have deg := denominator_degree hp hq P
  have nz := (denominator_monic (q:=q) (P:=P) hp).ne_zero
  refine ⟨⟨D,nz,deg,(whole_period hp hq cop period D).mpr dvd_rfl⟩,?_⟩
  rintro _ ⟨V,vn,rfl,ann⟩
  rw [←deg]
  exact natDegree_le_of_dvd ((whole_period hp hq cop period V).mp ann) vn

/-- Zero-one indicator polynomial before or after a change of coefficients. -/
noncomputable def indicator (R : Type*) [Semiring R] (S : Finset ℕ) : R[X] :=
  ∑ i ∈ S, X^i

/-- Quotient positions selected by the Lucas criterion in the Pascal mask. -/
noncomputable def liveBlocks (p q : ℕ) : Finset ℕ :=
  (range q).filter fun j => ¬ p ∣ (q-1).choose j

theorem map_indicator {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Finset ℕ) :
    (indicator R A).map f = indicator S A := by
  simp [indicator,Polynomial.map_sum,Polynomial.map_pow]

theorem indicator_eval_one (S : Finset ℕ) : (indicator K S).eval 1 = (S.card : K) := by
  simp [indicator,Polynomial.eval_finset_sum]

/-- An integral Bézout identity specializes to every field, including
characteristics dividing the period. -/
theorem specialize_coprime {q : ℕ} {S : Finset ℕ}
    (cop : IsCoprime (cyclotomic q ℤ) (indicator ℤ S)) :
    IsCoprime (cyclotomic q K) (indicator K S) := by
  have mapped := cop.map (Polynomial.mapRingHom (Int.castRingHom K))
  change IsCoprime ((cyclotomic q ℤ).map (Int.castRingHom K)) ((indicator ℤ S).map (Int.castRingHom K)) at mapped
  simpa only [map_cyclotomic_int,map_indicator] using mapped

/-- The combinatorial decomposition previously checked over ℚ has integer
coefficients. Lift the equality to ℤ and then specialize to any field. -/
theorem pascal_word {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    indicator K (PascalValuationBlocks.units (p*q)) =
      repeatBlock K p * expand K p (indicator K (liveBlocks p q)) := by
  have integral : indicator ℤ (PascalValuationBlocks.units (p*q)) =
      indicator ℤ (range p) * expand ℤ p (indicator ℤ (liveBlocks p q)) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul,map_expand,map_indicator,map_indicator,map_indicator]
    exact PascalMaskDenominator.period_word hp hq lt
  have baseChange := congrArg (Polynomial.map (Int.castRingHom K)) integral
  rw [Polynomial.map_mul,map_expand,map_indicator,map_indicator,map_indicator] at baseChange
  exact baseChange

/-- Supplying the local cyclotomic Bézout identity suffices for the actual
product-defined Pascal unit mask in every characteristic. -/
theorem pascal_annihilator {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (cop : IsCoprime (cyclotomic q K) (indicator K (liveBlocks p q))) (V : K[X]) :
    X^(p*q)-1 ∣ indicator K (PascalValuationBlocks.units (p*q))*V ↔
      denominator p q (indicator K (liveBlocks p q)) ∣ V :=
  whole_period hp.pos hq cop (pascal_word hp hq lt) V

theorem pascal_least_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (cop : IsCoprime (cyclotomic q K) (indicator K (liveBlocks p q))) :
    IsLeast {d : ℕ | ∃ V : K[X], V ≠ 0 ∧ V.natDegree = d ∧
      X^(p*q)-1 ∣ indicator K (PascalValuationBlocks.units (p*q))*V}
      (p*(q-1) + if ((liveBlocks p q).card : K) = 0 then 0 else 1) := by
  simpa only [indicator_eval_one] using least_order hp.pos hq cop (pascal_word hp hq lt)

end PrimeFactors.PascalFieldDenominator
