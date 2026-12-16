import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Reuse a single product and remainder tree for complete periods of the tilted table. -/
namespace PrimeFactors.TiltedPeriods

open Polynomial Finset
noncomputable section

variable {R ι : Type*} [CommRing R] [Nontrivial R]

private theorem move_linear (x s : R) :
    (X-C x).scaleRoots s = X-C (s*x) := by
  ext i
  rw [coeff_scaleRoots,natDegree_X_sub_C]
  cases i with
  | zero => simp [mul_comm]
  | succ i => simp [coeff_X,coeff_C]

/-- Pull a common multiplier through a product of monic factors, even with zero divisors. -/
theorem move_product (S : Finset ι) (f : ι → R[X]) (s : R)
    (mon : ∀ i, (f i).Monic) :
    (∏ i ∈ S, f i).scaleRoots s = ∏ i ∈ S, (f i).scaleRoots s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [one_scaleRoots]
  | @insert a S ha ih =>
    have p : (∏ i ∈ S, f i).Monic := monic_prod_of_monic _ _ fun i _ => mon i
    rw [prod_insert ha, prod_insert ha, mul_scaleRoots', ih]
    rw [(mon a).leadingCoeff, p.leadingCoeff,one_mul]
    exact one_ne_zero

/-- Each position is a residue in the first period, followed by a period number. -/
def blocks (q : R) (S : Finset ι) (x : ι → R) (w : ℕ) : R[X] :=
  ∏ k ∈ range w, ∏ i ∈ S, (X-C (q^k*x i))

omit [Nontrivial R] in
theorem monic_blocks (q : R) (S : Finset ι) (x : ι → R) (w : ℕ) :
    (blocks q S x w).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_prod_X_sub_C _ _

/-- The append operation creates a whole translated subtree by changing coefficients.
Taking u = v doubles a stored block. Taking v = 1 appends a final period. -/
theorem append (q : R) (S : Finset ι) (x : ι → R) (u v : ℕ) :
    blocks q S x (u+v) = blocks q S x u * (blocks q S x v).scaleRoots (q^u) := by
  unfold blocks
  rw [prod_range_add,move_product _ _ _ (fun _ => monic_prod_X_sub_C _ _)]
  congr 1
  apply prod_congr rfl
  intro k _
  rw [move_product _ _ _ (fun _ => monic_X_sub_C _)]
  simp only [move_linear,pow_add,mul_assoc]

omit [Nontrivial R] in
/-- This is the exact expanded polynomial over the original baby exponents. -/
theorem periods (a : R) (M w : ℕ) (S : Finset ℕ) :
    blocks (a^M) S (fun i => a^i) w =
      ∏ k ∈ range w, ∏ i ∈ S, (X-C (a^(i+M*k))) := by
  simp only [blocks,pow_add,pow_mul]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro i _
  rw [mul_comm]

omit [Nontrivial R] in
/-- To query the translated subtree, change the input variable and reduce against
the stored, untranslated polynomial. The original points may have repeated values. -/
theorem descend (f : R[X]) (q c : R) (S : Finset ι) (x : ι → R) {v k : ℕ} {i : ι}
    (hk : k < v) (hi : i ∈ S) :
    eval (q^k*x i) (f.comp (C c * X) %ₘ blocks q S x v) =
      eval (c*(q^k*x i)) f := by
  have zero : eval (q^k*x i) (blocks q S x v) = 0 := by
    rw [blocks,eval_prod]
    apply prod_eq_zero (mem_range.mpr hk)
    rw [eval_prod]
    apply prod_eq_zero hi
    simp
  have h := congrArg (eval (q^k*x i)) (modByMonic_add_div (f.comp (C c * X))
    (monic_blocks q S x v))
  simpa only [eval_add,eval_mul,zero,zero_mul,add_zero,eval_comp,eval_C,eval_X] using h

omit [Nontrivial R] in
/-- Equivalently reduce first, then change the variable of only the short remainder.
No division by the shift or field hypothesis is necessary. -/
theorem normalize (f p : R[X]) (c x : R) (mon : p.Monic) (root : eval x p = 0) :
    eval x ((f %ₘ p.scaleRoots c).comp (C c * X)) = eval (c*x) f := by
  have zero : eval (c*x) (p.scaleRoots c) = 0 :=
    scaleRoots_eval₂_eq_zero (p:=p) (s:=c) (r:=x) (RingHom.id R) root
  have h := congrArg (eval (c*x)) (modByMonic_add_div f ((monic_scaleRoots_iff c).mpr mon))
  rw [eval_comp,eval_C_mul,eval_X]
  simpa only [eval_add,eval_mul,zero,zero_mul,add_zero] using h

end
end PrimeFactors.TiltedPeriods
