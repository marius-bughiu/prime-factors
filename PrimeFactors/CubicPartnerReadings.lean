import PrimeFactors.MatrixPartnerTrace
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-! Two norm-one cubic trace readings over a semiprime. The two coefficients
describe reciprocal cubics. Their traces at pq reduce at each prime to the
partner's index, and can match at opposite primes. -/
namespace PrimeFactors.CubicPartnerReadings

open Matrix MatrixPartnerTrace

def companion (r s : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := !![0,0,1;1,0,-s;0,1,r]

/-- Adjacent power sums for X³−rX²+sX−1. -/
def terms (r s : ℤ) : ℕ→ℤ×ℤ×ℤ
  | 0 => (3,r,r^2-2*s)
  | j+1 => let (a,b,c):=terms r s j
           (b,c,r*c-s*b+a)

def moment (r s : ℤ) (j : ℕ) := (terms r s j).1

private theorem cube (r s : ℤ) :
    (companion r s)^3=r • (companion r s)^2 - s • (companion r s) + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [companion,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

private theorem step (r s : ℤ) (j : ℕ) : reading (companion r s) (j+3)=
    r*reading (companion r s) (j+2)-s*reading (companion r s) (j+1)+reading (companion r s) j := by
  dsimp only [reading]
  rw [pow_add,cube,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_smul,mul_one,
    ←pow_add,←pow_succ,trace_add,trace_sub,trace_smul,trace_smul]
  rfl

theorem represent (r s : ℤ) (j : ℕ) : terms r s j=
    (reading (companion r s) j,reading (companion r s) (j+1),reading (companion r s) (j+2)) := by
  induction j with
  | zero =>
    simp [terms,reading,companion,Matrix.trace,Matrix.mul_apply,pow_succ,Fin.sum_univ_succ]
    ring
  | succ j ih =>
    rw [terms,ih,step]

theorem local_index (r s : ℤ) {p : ℕ} (pp : p.Prime) (q k : ℕ) :
    moment r s (p*q*k) ≡ moment r s (q*k) [ZMOD p] := by
  simpa only [moment,represent] using partner (companion r s) pp q k

/-- Power sums computed from three actual roots of product one. This
argument does not require distinct roots or division by two or three. -/
theorem from_roots {K : Type*} [Field K] (x y z : K) (r s : ℤ)
    (tr : (r:K)=x+y+z) (pair : (s:K)=x*y+x*z+y*z) (norm : x*y*z=1) (j : ℕ) :
    (moment r s j:K)=x^j+y^j+z^j := by
  let f (k : ℕ) := x^k+y^k+z^k
  have root (w : K) (member : w=x ∨ w=y ∨ w=z) : w^3=(r:K)*w^2-(s:K)*w+1 := by
    rw [tr,pair,←norm]
    rcases member with rfl|rfl|rfl <;> ring
  have recur (k : ℕ) : f (k+3)=(r:K)*f (k+2)-(s:K)*f (k+1)+f k := by
    simp only [f,pow_add,pow_one]
    rw [root x (Or.inl rfl),root y (Or.inr (Or.inl rfl)),root z (Or.inr (Or.inr rfl))]
    ring
  suffices all : ∀k : ℕ, ((terms r s k).1:K)=f k ∧ ((terms r s k).2.1:K)=f (k+1) ∧
      ((terms r s k).2.2:K)=f (k+2) from (all j).1
  intro k
  induction k with
  | zero =>
    simp [terms,f,tr,pair]
    constructor <;> ring
  | succ k ih =>
    simp only [terms,Int.cast_add,Int.cast_sub,Int.cast_mul,ih.1,ih.2.1,ih.2.2,recur]
    exact ⟨trivial,trivial,trivial⟩

end PrimeFactors.CubicPartnerReadings
