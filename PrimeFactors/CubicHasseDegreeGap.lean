import PrimeFactors.CubicHasseUnitTwistDegree
import PrimeFactors.HasseShiftDegree

/-! The leading term of a nonzero translated cubic power lies within one
place of the last index allowed by the base-characteristic carry. -/
namespace PrimeFactors.CubicHasseDegreeGap

open Polynomial CubicHasseCoefficient
open scoped Polynomial
open private carry_test from PrimeFactors.CubicHasseUnitTwistDegree

/-- Last translation exponent permitted by the degree and by Lucas's theorem. -/
def cap (q h : ℕ) := min h (q-1-(2*h)%q)

private theorem edge {K : Type*} [CommRing K] (A B : K[X]) {d k : ℕ}
    (deg : A.natDegree≤d) (gap : ∀j,k<j → j≤k+d → B.coeff j=0) :
    (A*B).coeff (k+d)=A.coeff d*B.coeff k := by
  classical
  rw [coeff_mul,Finset.sum_eq_single (d,k)]
  · rintro ⟨i,j⟩ mem diff
    have eq:=Finset.mem_antidiagonal.mp mem
    change i+j=k+d at eq
    change A.coeff i*B.coeff j=0
    by_cases hi : d < i
    · rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt hi),zero_mul]
    have unequal : i≠d := fun e=>diff (Prod.ext e (by omega))
    rw [gap j (by omega) (by omega),mul_zero]
  · simp [Nat.add_comm]

/-- Two missing successors, followed by a zero derivative coefficient,
force the surviving index to equal the total degree in the field. -/
private theorem isolated {K : Type*} [Field K] (F : K[X]) {h n : ℕ}
    (degree : F.natDegree=3) (pos : 0<n) (nonzero : (F^h).coeff n≠0)
    (gap : ∀j,n<j → j≤n+2 → (F^h).coeff j=0)
    (last : (F^h).derivative.coeff (n+2)=0) : (n:K)=3*(h:K) := by
  let V:=F^h
  have ode : F*V.derivative=C (h:K)*(F.derivative*V) := by
    cases h with
    | zero => simp [V]
    | succ k =>
      dsimp only [V]
      rw [derivative_pow_succ, pow_succ]
      push_cast
      simp only [map_add,map_one]
      ring
  have dg : F.derivative.natDegree≤2 := by have :=natDegree_derivative_le F;omega
  have left := edge F V.derivative (k:=n-1) degree.le (by
    intro j lo hi
    by_cases atEnd : j=n+2
    · exact atEnd ▸ last
    rw [coeff_derivative,gap (j+1) (by omega) (by omega),zero_mul])
  have right := edge F.derivative V (k:=n) dg (by intro j lo hi; exact gap j lo (by omega))
  have eq:=congrArg (fun P : K[X]=>P.coeff (n+2)) ode
  change (F*V.derivative).coeff (n+2)=(C (h:K)*(F.derivative*V)).coeff (n+2) at eq
  rw [show n+2=n-1+3 by omega,left,show n-1+3=n+2 by omega,coeff_C_mul,right,
    coeff_derivative,coeff_derivative,show n-1+1=n by omega] at eq
  have nz : F.coeff 3≠0 := by
    rw [←degree,coeff_natDegree,leadingCoeff_ne_zero];intro z;simp [z] at degree
  apply (mul_left_inj' (mul_ne_zero nz nonzero)).mp
  change (n:K)*(F.coeff 3*V.coeff n)=(3*(h:K))*(F.coeff 3*V.coeff n)
  have index : ((n-1:ℕ):K)+1=(n:K) := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun m : ℕ => (m:K)) (show n-1+1=n by omega)
  rw [index] at eq
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at eq
  linear_combination eq

private theorem slot {q h j : ℕ} [Fact q.Prime] (F : (ZMod q)[X]) (small : h<q)
    (le : j≤cap q h) : (shift F h).coeff j≠0 ↔ (F^h).coeff (j+2*h)≠0 := by
  have prime := (Fact.out : q.Prime).pos
  have rem := Nat.mod_lt (2*h) prime
  have bounds := le_min_iff.mp le
  rw [shift,hasseDeriv_coeff,mul_ne_zero_iff,and_iff_right
    ((carry_test (by omega : j<q)).2 (by omega))]

/-- Applies to every cubic, including singular reductions when the
translation polynomial survives. The last index is exact in the
degree-limited branch. -/
theorem degree {q h : ℕ} [Fact q.Prime] {F : (ZMod q)[X]} (deg : F.natDegree=3)
    (small : h<q) (survives : shift F h≠0) :
    let D:=(shift F h).natDegree
    D≤cap q h ∧ cap q h≤D+1 ∧ (cap q h=h → D=h) := by
  let D:=(shift F h).natDegree
  have top : (shift F h).coeff D≠0 := by simpa [D,coeff_natDegree] using survives
  have full : (F^h).natDegree=3*h := by rw [natDegree_pow,deg,Nat.mul_comm]
  have bound:=HasseShiftDegree.degree_from_carry (F^h) (2*h) (by omega)
  rw [full,show 3*h-2*h=h by omega] at bound
  change D≤cap q h at bound
  have highest := (slot F small bound).mp top
  have terminal (eq : cap q h=h) : D=h := by
    have lc : (F^h).coeff (h+2*h)≠0 := by
      rw [show h+2*h=(F^h).natDegree by omega,coeff_natDegree,leadingCoeff_ne_zero]
      exact pow_ne_zero _ (by intro zero;simp [zero] at deg)
    exact le_antisymm (bound.trans_eq eq) (le_natDegree_of_ne_zero ((slot F small eq.ge).mpr lc))
  refine ⟨bound,?_,terminal⟩
  by_contra! beyond
  change D+1<cap q h at beyond
  have ch : cap q h≤h := min_le_left ..
  have carry : cap q h=q-1-(2*h)%q := by
    by_cases e : cap q h=h
    · have eq:=terminal e;omega
    unfold cap at e ⊢;omega
  have gap (j : ℕ) (lo:D+2*h<j) (hi:j≤2*h+cap q h) : (F^h).coeff j=0 := by
    let i:=j-2*h
    have idx : i+2*h=j := by dsimp [i];omega
    have active:=slot F small (j:=i) (by dsimp [i];omega)
    by_contra nz
    rw [←idx] at nz
    exact (active.mpr nz) (coeff_eq_zero_of_natDegree_lt (by change D < i;dsimp [i];omega))
  have eq := isolated F deg (n:=D+2*h) (by omega) highest
    (by intro j lo hi; exact gap j lo (by omega)) (by
      rw [coeff_derivative]
      by_cases enough : D+3≤cap q h
      · rw [gap _ (by omega) (by omega),zero_mul]
      have pp:=(Fact.out : q.Prime).pos
      have rem:=Nat.mod_lt (2*h) pp
      have division:=Nat.mod_add_div (2*h) q
      have wraps : D+2*h+2+1=q*((2*h)/q+1) := by rw [Nat.mul_add,Nat.mul_one];omega
      have z : ((D+2*h+2+1:ℕ):ZMod q)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr ⟨_,wraps⟩
      push_cast at z ⊢
      rw [z,mul_zero])
  have pos : 0<3*h-(D+2*h) := by omega
  have below : 3*h-(D+2*h)<q := by omega
  have vanish : ((3*h-(D+2*h):ℕ):ZMod q)=0 := by
    rw [Nat.cast_sub (by omega),eq];push_cast;ring
  exact (Nat.not_dvd_of_pos_of_lt pos below) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp vanish)

end PrimeFactors.CubicHasseDegreeGap
