import PrimeFactors.CubicHasseSextic

/-! The translated root specialization as a generalized central trinomial
coefficient, and its denominator-free differential recurrence. -/
noncomputable section
namespace PrimeFactors.CubicHasseTrinomial
open Polynomial CubicHasseCoefficient CubicHasseSextic
open scoped Polynomial

def quadratic (R : Type*) [Semiring R] : R[X] := X^2+3*X+3
def T (R : Type*) [Semiring R] (n : ℕ) := ((quadratic R)^n).coeff n

theorem map_T {A B : Type*} [CommSemiring A] [CommSemiring B] (f : A→+*B) (n : ℕ) :
    f (T A n)=T B n := by
  simp [T,←coeff_map,Polynomial.map_pow,quadratic]

variable {R : Type*} [CommRing R]

theorem root_specialization (h : ℕ) : value (model (-1:R)) h 1 = T R h := by
  have shape : (model (-1:R)).comp (X+C 1)=X*quadratic R := by
    simp [model,quadratic];ring
  rw [value,shape,mul_pow,show 2*h=h+h by omega,coeff_X_pow_mul,T]

/-- At every unit root t, allowing the constant term b=-t³ to vary with it
adds only the invertible scalar t^h. -/
theorem root_scale (h : ℕ) (t : R) (unit : IsUnit t) :
    value (model (-t^3)) h t=t^h*T R h := by
  have c3 : C (3:R)=(3:R[X]):=C_eq_natCast 3
  let G : R[X]:=X^2+C (3*t)*X+C (3*t^2)
  have shape : (model (-t^3)).comp (X+C t)=X*G:=by simp [model,G,c3];ring
  have scaling : G.comp (C t*X)=C (t^2)*quadratic R:=by simp [G,quadratic,c3];ring
  have E:=congrArg (fun P : R[X]=>P.coeff h) (congrArg (fun P : R[X]=>P^h) scaling)
  simp only [←pow_comp,comp_C_mul_X_coeff,mul_pow,←map_pow,coeff_C_mul] at E
  rw [value,shape,mul_pow,show 2*h=h+h by omega,coeff_X_pow_mul]
  apply (unit.pow h).mul_right_inj.mp
  calc _ = (t^2)^h*T R h:=(mul_comm ..).trans E
       _ = _:=by rw [←pow_mul,show 2*h=h+h by omega,pow_add];ring

theorem initial : T R 0=1 ∧ T R 1=3 := by
  simp [T,quadratic,coeff_add,coeff_X_pow,coeff_X]

/-- The coefficient of X^(k+2) in (k+2)G−XG' vanishes identically.
Taking G=(3−X²)f^(k+1) gives the second-order recurrence. -/
theorem step (k : ℕ) :
    ((k:R)+2)*T R (k+2)=3*(2*k+3)*T R (k+1)+3*(k+1)*T R k := by
  let f:=quadratic R
  let g:=(3-X^2)*f^(k+1)
  have c2 : C (2:R)=(2:R[X]):=C_eq_natCast 2
  have c3 : C (3:R)=(3:R[X]):=C_eq_natCast 3
  have fd : derivative f=2*X+3:=by simp [f,quadratic,derivative_pow,c2]
  have gd : derivative g= (-2*X)*f^(k+1)+(3-X^2)*(C ((k:R)+1)*f^k*(2*X+3)):=by
    dsimp only [g];rw [derivative_mul,derivative_pow_succ,fd,derivative_sub,derivative_pow X 2]
    simp [c2]
  have sid : C ((k:R)+2)*g-X*derivative g=
      C ((k:R)+2)*f^(k+2) -C (3*(2*(k:R)+3))*(X*f^(k+1))-C (3*((k:R)+1))*(X^2*f^k) := by
    rw [gd];simp only [g,map_add,map_mul,c2,c3,C_1,show k+2=k+1+1 by omega,pow_succ f]
    dsimp only [f,quadratic];ring
  have cancel : (C ((k:R)+2)*g-X*derivative g).coeff (k+2)=0:=by
    simp only [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_ofNat,
      Nat.cast_one];ring
  rw [sid] at cancel
  simp only [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_pow_mul] at cancel
  change _*((f^(k+2)).coeff (k+2))= _* ((f^(k+1)).coeff (k+1))+_*(f^k).coeff k
  linear_combination cancel

theorem recurrence (n : ℕ) :
    ((n:R)+1)*T R (n+1)=3*(2*n+1)*T R n+3*n*T R (n-1) := by
  cases n with
  | zero=>simp [initial.1,initial.2]
  | succ k=>
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination step (R:=R) k

/-- The ordinary integer coefficient grows at least as fast as the
contribution made by selecting the middle term in every factor. -/
theorem magnitude (n : ℕ) : 3^n≤T ℕ n := by
  induction n with
  | zero=>simp [T]
  | succ k ih=>
    have h : ((quadratic ℕ)^k).coeff k*(quadratic ℕ).coeff 1≤
        ∑z∈Finset.antidiagonal (k+1),((quadratic ℕ)^k).coeff z.1*(quadratic ℕ).coeff z.2:=
      Finset.single_le_sum (a:=(k,1)) (f:=fun z : ℕ×ℕ=>((quadratic ℕ)^k).coeff z.1*(quadratic ℕ).coeff z.2)
        (fun _ _=>Nat.zero_le _) (Finset.mem_antidiagonal.mpr (rfl : k+1=k+1))
    have one : (quadratic ℕ).coeff 1=3:=by simp [quadratic,coeff_add,coeff_X_pow,coeff_X]
    rw [one,←coeff_mul,←pow_succ] at h
    exact (Nat.mul_le_mul_right 3 ih).trans h

end PrimeFactors.CubicHasseTrinomial
