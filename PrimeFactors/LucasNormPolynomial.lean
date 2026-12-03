import PrimeFactors.VariableLucasRank
import Mathlib.Algebra.Polynomial.Roots

/-! For fixed nonzero trace in a field, regard the Lucas term at index
`j+1` as a polynomial in the norm parameter. Its constant coefficient is
the trace to the power j and its degree is at most ⌊j/2⌋. -/
namespace PrimeFactors.LucasNormPolynomial

open Polynomial Finset CyclotomicPascal VariableLucasRank

noncomputable def poly {K : Type*} [Field K] (a : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C a
  | j+2 => C a * poly a (j+1) - X * poly a j

theorem at_zero {K : Type*} [Field K] (a : K) (j : ℕ) :
    (poly a j).eval 0=a^j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more j _ h => simp [poly, h, pow_succ, mul_comm]

theorem degree_bound {K : Type*} [Field K] (a : K) (j : ℕ) :
    (poly a j).natDegree≤j/2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [poly]
  | one => simp [poly]
  | more j h k =>
    apply (natDegree_sub_le ..).trans
    apply max_le
    · exact (natDegree_mul_le.trans (by simp)).trans (k.trans (by omega))
    · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

theorem at_norm {K : Type*} [Field K] (P Q : ℤ) (j : ℕ) :
    (poly (P:K) j).eval (Q:K)=(lucasU P Q (j+1):K) := by
  induction j using Nat.twoStepInduction with
  | zero => simp [poly,lucasU]
  | one => simp [poly,lucasU]
  | more j h k => simp only [poly,eval_sub,eval_mul,eval_C,eval_X,h,k,
      show lucasU P Q (j+2+1)=P*lucasU P Q (j+1+1)-Q*lucasU P Q (j+1) from rfl,
      Int.cast_sub,Int.cast_mul]

/-- Every field root, including any multiple roots, is counted once. -/
noncomputable def choices {K : Type*} [Field K] [Fintype K] (a : K) (j : ℕ) : Finset K :=
  letI := Classical.decEq K
  univ.filter fun q=>(poly a (j-1)).eval q=0

theorem choice_iff {K : Type*} [Field K] [Fintype K] {a q : K} {j : ℕ} :
    q∈choices a j ↔ (poly a (j-1)).eval q=0 := by
  classical
  simp [choices]

theorem count {K : Type*} [Field K] [Fintype K] {a : K} (ha : a≠0) (j : ℕ) :
    (choices a j).card≤(j-1)/2 := by
  have nz : poly a (j-1)≠0 := by
    intro eq
    have h := at_zero a (j-1)
    rw [eq,eval_zero] at h
    exact pow_ne_zero _ ha h.symm
  refine (card_le_degree_of_subset_roots (p:=poly a (j-1)) ?_).trans (degree_bound a _)
  intro q hq
  exact (mem_roots nz).mpr (choice_iff.mp hq)

theorem dvd_iff_choice {p : ℕ} [Fact p.Prime] (P Q : ℤ) {j : ℕ} (jp : 0<j) :
    p∣term P Q j ↔ (Q:ZMod p)∈choices (P:ZMod p) j := by
  rw [term_dvd_iff,←ZMod.intCast_zmod_eq_zero_iff_dvd,choice_iff,at_norm,Nat.sub_add_cancel jp]

end PrimeFactors.LucasNormPolynomial
