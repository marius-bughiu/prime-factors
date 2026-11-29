import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! # Euler derivatives at one of a periodic rational generating function

The substitution X = exp(t) turns an Euler derivative at X = 1 into a
factorial-scaled Taylor coefficient at t = 0. All series and coefficients
in this module are formal over the rationals.
-/

namespace PrimeFactors.PeriodicEulerDerivative

open Finset
open scoped Polynomial PowerSeries

noncomputable section

abbrev Series := PowerSeries ℚ

/-- Coefficient in the exponential generating convention. -/
def jet (m : ℕ) (S : Series) : ℚ := m.factorial * PowerSeries.coeff ℚ m S

/-- Formal substitution X = exp(t). -/
def series : Polynomial ℚ →+* Series :=
  Polynomial.eval₂RingHom (PowerSeries.C ℚ) (PowerSeries.exp ℚ)

private theorem series_X : series Polynomial.X = PowerSeries.exp ℚ := Polynomial.eval₂_X ..
theorem series_C (c : ℚ) : series (Polynomial.C c) = PowerSeries.C ℚ c :=
  Polynomial.eval₂_C ..

/-- The formal Euler derivative of the monomial X^a at one is a^m,
including a=m=0. -/
theorem monomial_jet (a m : ℕ) : jet m (series (Polynomial.X^a)) = (a:ℚ)^m := by
  unfold jet
  rw [map_pow,series_X,PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  simp [mul_left_comm, Nat.factorial_ne_zero]

theorem jet_sum {ι : Type*} (s : Finset ι) (f : ι → Series) (m : ℕ) :
    jet m (∑ i∈s,f i) = ∑ i∈s,jet m (f i) := by simp [jet,mul_sum]

theorem jet_const_mul (c : ℚ) (S : Series) (m : ℕ) :
    jet m (PowerSeries.C ℚ c * S) = c*jet m S := by
  unfold jet; rw [PowerSeries.coeff_C_mul]; ring

private theorem jet_add (m : ℕ) (S T : Series) :
    jet m (S+T) = jet m S + jet m T := by simp [jet,mul_add]

private theorem jet_monomial (a m : ℕ) (c : ℚ) :
    jet m (series (Polynomial.monomial a c)) = c*(a:ℚ)^m := by
  rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,series_C,jet_const_mul,monomial_jet]

/-- The jet order shift is precisely the polynomial Euler operator X d/dX. -/
theorem euler_step (P : Polynomial ℚ) (m : ℕ) :
    jet (m+1) (series P) = jet m (series (Polynomial.X*P.derivative)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,mul_add,jet_add,hp,hq]
  | monomial a c =>
    cases a with
    | zero => simp [jet_monomial,Polynomial.derivative_monomial,jet,series_C]
    | succ a =>
      rw [Polynomial.derivative_monomial_succ,Polynomial.X_mul_monomial,jet_monomial,jet_monomial,
        pow_succ]
      push_cast; ring

private theorem jet_zero_polynomial (P : Polynomial ℚ) : jet 0 (series P) = P.eval 1 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,jet_add,hp,hq,Polynomial.eval_add]
  | monomial a c => simp [jet_monomial,Polynomial.eval_monomial]

/-- Literal repeated Euler differentiation followed by evaluation at one. -/
theorem polynomial_euler (P : Polynomial ℚ) (m : ℕ) :
    jet m (series P) = ((fun p : Polynomial ℚ => Polynomial.X*p.derivative)^[m] P).eval 1 := by
  induction m generalizing P with
  | zero => exact jet_zero_polynomial P
  | succ m ih => rw [euler_step,Function.iterate_succ_apply,ih]

/-- Finite integral coefficients, including zero and negative entries. -/
def numerator (B : ℕ) (c : ℕ → ℤ) : Polynomial ℚ :=
  ∑ a∈range B, Polynomial.C (c a:ℚ)*Polynomial.X^a

/-- The numerator jets are the ordinary integer power sums. -/
theorem numerator_jet (B : ℕ) (c : ℕ → ℤ) (m : ℕ) :
    jet m (series (numerator B c)) = ((∑ a∈range B,c a*(a:ℤ)^m : ℤ):ℚ) := by
  rw [numerator,map_sum,jet_sum]
  push_cast
  apply sum_congr rfl
  intro a _
  rw [map_mul,series_C,jet_const_mul,monomial_jet]

/-- A unit denominator after substituting exp(t), for N positive. -/
def denominator (N : ℕ) (u : ℕ → ℕ) : Polynomial ℚ := ∑ i∈range N,Polynomial.X^(u i)

theorem denominator_jet (N : ℕ) (u : ℕ → ℕ) (m : ℕ) :
    jet m (series (denominator N u)) = ∑ i∈range N,(u i:ℚ)^m := by
  simp only [denominator,map_sum,jet_sum,monomial_jet]

private theorem denominator_constant (N : ℕ) (u : ℕ → ℕ) :
    PowerSeries.constantCoeff ℚ (series (denominator N u)) = N := by
  simpa [jet,PowerSeries.coeff_zero_eq_constantCoeff_apply] using denominator_jet N u 0

/-- The regular quotient A(exp(t))/Q(exp(t)). -/
def quotient (A : Polynomial ℚ) (N : ℕ) (u : ℕ → ℕ) : Series :=
  series A * (series (denominator N u))⁻¹

theorem quotient_mul (A : Polynomial ℚ) {N : ℕ} (pos : 0<N) (u : ℕ → ℕ) :
    quotient A N u * series (denominator N u) = series A := by
  have nz : PowerSeries.constantCoeff ℚ (series (denominator N u)) ≠ 0 := by
    rw [denominator_constant]; exact_mod_cast pos.ne'
  rw [quotient,mul_assoc,mul_comm _ (series (denominator N u)),PowerSeries.mul_inv_cancel _ nz,mul_one]

/-- Leibniz's rule for all factorial-scaled Taylor coefficients. -/
theorem leibniz (S T : Series) (m : ℕ) :
    jet m (S*T) = ∑ j∈range (m+1),(m.choose j:ℚ)*jet (m-j) T*jet j S := by
  unfold jet
  rw [PowerSeries.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,mul_sum]
  apply sum_congr rfl
  intro j hj
  have le : j≤m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have fact : (m.choose j:ℚ)*j.factorial*(m-j).factorial=m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  rw [←fact]; ring

/-- Triangular moment identity for any finite denominator. Its j=m term
is N times the new jet. -/
theorem quotient_leibniz (A : Polynomial ℚ) {N : ℕ} (pos : 0<N) (u : ℕ → ℕ) (m : ℕ) :
    jet m (series A) = ∑ j∈range (m+1), (m.choose j:ℚ)*
      (∑ i∈range N,(u i:ℚ)^(m-j))*jet j (quotient A N u) := by
  simpa only [denominator_jet,quotient_mul A pos u] using
    leibniz (quotient A N u) (series (denominator N u)) m

/-- Specialization in the order used by the modular transfer. -/
theorem integer_recurrence (B : ℕ) (c : ℕ → ℤ) {N : ℕ} (pos : 0<N) (U m : ℕ) :
    ((∑ a∈range B,c a*(a:ℤ)^m : ℤ):ℚ) = ∑ j∈range (m+1), (m.choose j:ℚ)*
      (∑ i∈range N,((U*i:ℕ):ℚ)^(m-j))*jet j (quotient (numerator B c) N (U*·)) := by
  rw [←numerator_jet]
  exact quotient_leibniz _ pos _ _

/-- Clearing the ordinary denominator before substitution preserves the
period identity even though 1-exp(Dt) has zero constant coefficient. -/
theorem period_identity (P A : Polynomial ℚ) {N : ℕ} (pos : 0<N) (u : ℕ → ℕ) (D : ℕ)
    (cross : P*denominator N u = A*(1-Polynomial.X^D)) :
    series P = (1-(PowerSeries.exp ℚ)^D)*quotient A N u := by
  have eq := congrArg series cross
  simp only [map_mul,map_sub,map_one,map_pow,series_X] at eq
  have nz : PowerSeries.constantCoeff ℚ (series (denominator N u))≠0 := by
    rw [denominator_constant]; exact_mod_cast pos.ne'
  calc
    _ = (series P*series (denominator N u))*(series (denominator N u))⁻¹ := by
      rw [mul_assoc,PowerSeries.mul_inv_cancel _ nz,mul_one]
    _ = _ := by rw [eq,quotient]; ring

/-- The elementary zero-order-first, all-orders identity for the original
period. The j=m+1 terms cancel, so only earlier quotient jets appear. -/
theorem period_leibniz (D : ℕ) (χ : ℕ → ℤ) (A : Polynomial ℚ)
    {N : ℕ} (pos : 0<N) (u : ℕ → ℕ)
    (cross : numerator D χ * denominator N u = A*(1-Polynomial.X^D)) (m : ℕ) :
    ((∑ a∈range D,χ a*(a:ℤ)^(m+1) : ℤ):ℚ) =
      -(∑ j∈range (m+1),((m+1).choose j:ℚ)*(D:ℚ)^(m+1-j)*jet j (quotient A N u)) := by
  let H := quotient A N u
  have product := leibniz H (series (Polynomial.X^D)) (m+1)
  simp only [monomial_jet,sum_range_succ _ (m+1),Nat.sub_self,pow_zero,Nat.choose_self,
    Nat.cast_one,one_mul,mul_one] at product
  have eq := period_identity _ _ pos u D cross
  have j := congrArg (jet (m+1)) eq
  rw [numerator_jet,sub_mul,one_mul,mul_comm ((PowerSeries.exp ℚ)^D)] at j
  change _=jet (m+1) (H-H*(PowerSeries.exp ℚ)^D) at j
  have sub (S T : Series) : jet (m+1) (S-T) = jet (m+1) S-jet (m+1) T := by simp [jet,mul_sub]
  rw [sub,←series_X,←map_pow,product] at j
  linarith only [j]

private def bernBlock (D a : ℕ) : Series :=
  PowerSeries.rescale (D:ℚ) (PowerSeries.mk fun n =>
    Polynomial.aeval ((a:ℚ)/D) ((1 / (n.factorial:ℚ)) • Polynomial.bernoulli n))

private theorem bern_jet (D a n : ℕ) :
    jet n (bernBlock D a) = (D:ℚ)^n*(Polynomial.bernoulli n).eval ((a:ℚ)/D) := by
  unfold jet bernBlock
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_mk,map_smul,Algebra.id.smul_eq_mul,
    Polynomial.coe_aeval_eq_eval]
  field_simp

private theorem bern_generating {D : ℕ} (dp : 0<D) (a : ℕ) :
    bernBlock D a * ((PowerSeries.exp ℚ)^D-1) =
    (PowerSeries.C ℚ D*PowerSeries.X)*(PowerSeries.exp ℚ)^a := by
  have eq := congrArg (PowerSeries.rescale (D:ℚ))
    (Polynomial.bernoulli_generating_function ((a:ℚ)/D))
  simp only [map_mul,map_sub,map_one,PowerSeries.rescale_X] at eq
  have composition := DFunLike.congr_fun (PowerSeries.rescale_mul ((a:ℚ)/D) (D:ℚ)) (PowerSeries.exp ℚ)
  rw [div_mul_cancel₀ _ (by exact_mod_cast dp.ne')] at composition
  simp only [RingHom.comp_apply] at composition
  rw [←composition] at eq
  simpa only [bernBlock,PowerSeries.exp_pow_eq_rescale_exp] using eq

private def bernSum (D : ℕ) (χ : ℕ → ℤ) : Series :=
  ∑ a∈range D,PowerSeries.C ℚ (χ a:ℚ)*bernBlock D a

private theorem bern_sum_generating {D : ℕ} (dp : 0<D) (χ : ℕ → ℤ) :
    bernSum D χ * ((PowerSeries.exp ℚ)^D-1) =
    (PowerSeries.C ℚ D*PowerSeries.X)*series (numerator D χ) := by
  simp only [bernSum,sum_mul,numerator,map_sum,map_mul,series_C,map_pow,series_X,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc,bern_generating dp]; ring

private theorem exp_pow_ne_one {D : ℕ} (dp : 0<D) : (PowerSeries.exp ℚ)^D≠1 := by
  intro h
  have co := congrArg (PowerSeries.coeff ℚ 1) h
  rw [PowerSeries.exp_pow_eq_rescale_exp,PowerSeries.coeff_rescale,PowerSeries.coeff_exp] at co
  simpa using (show (D:ℚ)≠0 by exact_mod_cast dp.ne') (by simpa using co)

private theorem bern_series {D : ℕ} (dp : 0<D) (χ : ℕ → ℤ) (A : Polynomial ℚ)
    {N : ℕ} (pos : 0<N) (u : ℕ → ℕ)
    (cross : numerator D χ * denominator N u = A*(1-Polynomial.X^D)) :
    bernSum D χ = -(PowerSeries.C ℚ D)*(PowerSeries.X*quotient A N u) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (exp_pow_ne_one dp))
  rw [bern_sum_generating dp,period_identity _ _ pos u D cross]
  ring

private theorem jet_X_mul (S : Series) (m : ℕ) :
    jet (m+1) (PowerSeries.X*S) = (m+1:ℕ)*jet m S := by
  unfold jet
  rw [PowerSeries.coeff_succ_X_mul,Nat.factorial_succ,Nat.cast_mul,mul_assoc]

/-- The usual finite polynomial expression for B_(m+1,χ). -/
def bernoulliValue (D : ℕ) (χ : ℕ → ℤ) (m : ℕ) : ℚ :=
  (D:ℚ)^m * ∑ a∈range D,(χ a:ℚ)*(Polynomial.bernoulli (m+1)).eval ((a:ℚ)/D)

/-- A positive period and an ordinary polynomial cross identity suffice for
every order. Only the interpretation L(-m,χ) = -B_(m+1,χ)/(m+1) uses the
classical special-value formula, outside this formal-series calculation. -/
theorem bernoulli_jet {D : ℕ} (dp : 0<D) (χ : ℕ → ℤ) (A : Polynomial ℚ)
    {N : ℕ} (pos : 0<N) (u : ℕ → ℕ)
    (cross : numerator D χ * denominator N u = A*(1-Polynomial.X^D)) (m : ℕ) :
    bernoulliValue D χ m = -((m+1:ℕ):ℚ)*jet m (quotient A N u) := by
  have h := congrArg (jet (m+1)) (bern_series dp χ A pos u cross)
  simp only [bernSum,jet_sum,jet_const_mul,bern_jet,←map_neg,jet_X_mul] at h
  have hs : (∑ a∈range D,(χ a:ℚ)*((D:ℚ)^(m+1)*(Polynomial.bernoulli (m+1)).eval ((a:ℚ)/D))) =
      (D:ℚ)*bernoulliValue D χ m := by
    unfold bernoulliValue
    rw [←mul_assoc, mul_comm (D:ℚ) _,←pow_succ,mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  apply mul_left_cancel₀ (show (D:ℚ)≠0 by exact_mod_cast dp.ne')
  rw [←hs]
  linear_combination h

/-- Analytic interpretation under the classical generalized Bernoulli formula
for the specified Dirichlet character at this order. -/
theorem dirichlet_value {D : ℕ} [NeZero D] (χ : ℕ → ℤ) (ψ : DirichletCharacter ℂ D)
    (A : Polynomial ℚ) {N : ℕ} (pos : 0<N) (u : ℕ → ℕ)
    (cross : numerator D χ * denominator N u = A*(1-Polynomial.X^D)) (m : ℕ)
    (special : ψ.LFunction (-(m:ℂ)) = -(bernoulliValue D χ m:ℂ)/(m+1)) :
    ψ.LFunction (-(m:ℂ)) = (jet m (quotient A N u):ℂ) := by
  rw [special,bernoulli_jet (Nat.pos_of_ne_zero (NeZero.ne D)) χ A pos u cross]
  push_cast
  have nz : (m:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero m)
  field_simp [nz]
  ring

/-- The character of period four gives X/(1+X²). The first three jets
exhibit the signs and factorial normalization. -/
theorem period_four_control :
    let S := quotient Polynomial.X 2 (2*·)
    jet 0 S = 1/2 ∧ jet 1 S = 0 ∧ jet 2 S = -1/2 := by
  let S := quotient Polynomial.X 2 (2*·)
  have eq (m : ℕ) := quotient_leibniz (Polynomial.X:Polynomial ℚ) (by decide : 0<2) (2*·) m
  have single (m : ℕ) : jet m (series Polynomial.X)=1 := by simpa using monomial_jet 1 m
  have h0 := eq 0
  have h1 := eq 1
  have h2 := eq 2
  change jet 0 S = _ ∧ jet 1 S = _ ∧ jet 2 S = _
  have abbrevS : quotient Polynomial.X 2 (2*·)=S := rfl
  rw [abbrevS] at h0 h1 h2
  norm_num [single, Finset.sum_range_succ, Nat.choose_succ_succ] at h0 h1 h2
  exact ⟨by linarith,by linarith,by linarith⟩

end

end PrimeFactors.PeriodicEulerDerivative
