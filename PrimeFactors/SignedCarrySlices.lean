import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import PrimeFactors.SignedDigitResidueRead

/-! Transporting a signed carry from degree i to i+1 changes just two
neighboring residue slices. Every two digit polynomials with the same
integer value differ by a multiple of X-b. Summed over consecutive residue
slices, the entire carry correction depends only on the two endpoints. -/
namespace PrimeFactors.SignedCarrySlices
open Polynomial
open scoped BigOperators

abbrev Slices (d : ℕ) := AddMonoidAlgebra ℤ (ZMod d)

/-- Replace X by a shift of one residue position with weight equal to the base. -/
noncomputable def fold (b : ℤ) (d : ℕ) : ℤ[X] →+* Slices d :=
  eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single 1 b)

private theorem fold_C (b a : ℤ) (d : ℕ) : fold b d (C a)=AddMonoidAlgebra.single 0 a := by
  change (C a).eval₂ AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single 1 b : Slices d)=_
  rw [eval₂_C]
  rfl

private theorem fold_X (b : ℤ) (d : ℕ) : fold b d X=AddMonoidAlgebra.single 1 b := by
  change X.eval₂ AddMonoidAlgebra.singleZeroRingHom (AddMonoidAlgebra.single 1 b : Slices d)=_
  rw [eval₂_X]

theorem fold_monomial (b a : ℤ) (d j : ℕ) :
    fold b d (monomial j a) = AddMonoidAlgebra.single (j:ZMod d) (a*b^j) := by
  rw [←C_mul_X_pow_eq_monomial, map_mul, map_pow]
  rw [fold_C,fold_X]
  rw [AddMonoidAlgebra.single_pow,AddMonoidAlgebra.single_mul_single]
  simp

/-- Every equality at base b admits an integer carry polynomial. -/
theorem exists_carry (b : ℤ) {P Q H : ℤ[X]} (same : H.eval b=P.eval b*Q.eval b) :
    ∃ C' : ℤ[X], H=P*Q+(X-C b)*C' := by
  have div : X-C b ∣ H-P*Q := dvd_iff_isRoot.mpr (by simp [IsRoot,same])
  obtain ⟨C',h⟩ := div
  exact ⟨C',by rw [←h]; ring⟩

/-- In a grid-supported factor all evaluated digits lie in the zero residue.
The other factor may have digits in arbitrary classes. -/
theorem local_carry {b p : ℤ} {d : ℕ} {P Q H C' : ℤ[X]}
    (grid : fold b d P=AddMonoidAlgebra.single 0 p)
    (carry : H=P*Q+(X-C b)*C') (r : ZMod d) :
    fold b d H r = p*fold b d Q r + b*(fold b d C' (r-1)-fold b d C' r) := by
  rw [carry,map_add,map_mul,map_mul,grid,map_sub,sub_mul,fold_C,fold_X]
  change ((AddMonoidAlgebra.single 0 p * fold b d Q : Slices d)) r +
    ((AddMonoidAlgebra.single 1 b * fold b d C' - AddMonoidAlgebra.single 0 b * fold b d C' : Slices d)) r = _
  rw [Finsupp.sub_apply]
  simp only [AddMonoidAlgebra.single_mul_apply, neg_zero, zero_add]
  rw [show -(1 : ZMod d) + r = r - 1 by abel]
  ring

/-- Sum any consecutive run of slices, including one that wraps around zero. -/
noncomputable def block {d : ℕ} (f : Slices d) (r : ZMod d) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, f (r+i)

theorem block_carry {b p : ℤ} {d : ℕ} {P Q H C' : ℤ[X]}
    (grid : fold b d P=AddMonoidAlgebra.single 0 p)
    (carry : H=P*Q+(X-C b)*C') (r : ZMod d) (n : ℕ) :
    block (fold b d H) r n = p*block (fold b d Q) r n +
      b*(fold b d C' (r-1)-fold b d C' (r+n-1)) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    simp only [block,Finset.sum_range_succ] at ih ⊢
    rw [ih,local_carry grid carry]
    push_cast
    rw [show r+((n:ZMod d)+1)-1=r+n by abel]
    ring

/-- For a factor coprime to the base, an interval sum is divisible by the
factor exactly when its two carry endpoints agree modulo that factor. -/
theorem divisible_iff {b p : ℤ} {d : ℕ} {P Q H C' : ℤ[X]} (unit : IsCoprime p b)
    (grid : fold b d P=AddMonoidAlgebra.single 0 p)
    (carry : H=P*Q+(X-C b)*C') (r : ZMod d) (n : ℕ) :
    p ∣ block (fold b d H) r n ↔ p ∣ fold b d C' (r-1)-fold b d C' (r+n-1) := by
  rw [block_carry grid carry,dvd_add_right (dvd_mul_right _ _)]
  exact ⟨unit.dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h b⟩

open SignedBinaryWeight

/-- Store a signed word as a polynomial before any base-two carry. -/
noncomputable def digitPolynomial : List Digit → ℤ[X]
  | [] => 0
  | x :: xs => monomial x.1 (sign x.2) + digitPolynomial xs

theorem digitPolynomial_value (xs : List Digit) : (digitPolynomial xs).eval 2 = value xs := by
  induction xs with
  | nil => simp [digitPolynomial, value]
  | cons x xs ih => simp [digitPolynomial, eval_add, eval_monomial, ih, value, term]

/-- The polynomial coordinate is the signed digit sum computed by the reader. -/
theorem digitPolynomial_slice (d : ℕ) [NeZero d] (r : ZMod d) (xs : List Digit) :
    fold 2 d (digitPolynomial xs) r = SignedDigitResidueRead.slice d r.val xs := by
  induction xs with
  | nil => simp [digitPolynomial, SignedDigitResidueRead.slice]
  | cons x xs ih =>
    have eq : (x.1 : ZMod d) = r ↔ x.1 % d = r.val := by
      rw [← ZMod.val_natCast]
      exact (ZMod.val_injective d).eq_iff.symm
    rw [digitPolynomial, map_add, fold_monomial, Finsupp.add_apply, ih]
    change (Finsupp.single (x.1 : ZMod d) (sign x.2 * 2^x.1)) r + _ = _
    simp [Finsupp.single_apply, eq, SignedDigitResidueRead.slice, term]

theorem digitPolynomial_grid {d : ℕ} (xs : List Digit) (grid : ∀ x∈xs, d ∣ x.1) :
    fold 2 d (digitPolynomial xs) = AddMonoidAlgebra.single 0 (value xs) := by
  induction xs with
  | nil => simp [digitPolynomial, value, AddMonoidAlgebra.single]
  | cons x xs ih =>
    rw [digitPolynomial, map_add, fold_monomial,
      (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (grid _ List.mem_cons_self),
      ih (fun z hz => grid _ (List.mem_cons_of_mem _ hz))]
    exact (Finsupp.single_add _ _ _).symm

/-- The same hidden carry polynomial works for all public cyclic intervals.
Only the mathematical explanation uses the factors or the carry polynomial. -/
theorem canonical_intervals {d p q : ℕ} [NeZero d] (odd : Odd p)
    (grid : ∀ x∈target p, d ∣ x.1) :
    ∃ carry : ℤ[X], ∀ (r : ZMod d) (n : ℕ),
      (p : ℤ) ∣ (∑ i ∈ Finset.range n, SignedDigitResidueRead.slice d (r+i).val (target (p*q))) ↔
      (p : ℤ) ∣ fold 2 d carry (r-1) - fold 2 d carry (r+n-1) := by
  have val (a : ℕ) : (digitPolynomial (target a)).eval 2 = a := by
    rw [digitPolynomial_value, (target_spec a).1]
  have prod : (digitPolynomial (target (p*q))).eval 2 =
      (digitPolynomial (target p)).eval 2 * (digitPolynomial (target q)).eval 2 := by simp [val]
  obtain ⟨carry, relation⟩ := exists_carry 2 prod
  have packed := digitPolynomial_grid _ grid
  rw [(target_spec p).1] at packed
  have cop : IsCoprime (p : ℤ) 2 := odd.coprime_two_right.isCoprime
  refine ⟨carry, fun r n => ?_⟩
  simpa only [block, digitPolynomial_slice] using divisible_iff cop packed relation r n

end PrimeFactors.SignedCarrySlices
