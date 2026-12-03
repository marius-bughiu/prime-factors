import PrimeFactors.CubicHasseUnitTwistDegree

/-! A complete orbit of twists vanishes precisely when its binomial divides
the compressed polynomial. Dense coefficients obstruct full small orbits. -/
noncomputable section
namespace PrimeFactors.CubicHassePairedTwists
open Finset Polynomial CubicHasseCoefficient CubicHasseSextic CubicHasseUnitTwists
open scoped Polynomial Classical
open private compressed_size from PrimeFactors.CubicHasseUnitTwists
variable {K : Type*} [Field K]

theorem orbit_iff (P : K[X]) {m : ℕ} (pos : 0<m) (A : K) (S : Finset K)
    (size : m≤S.card) (orbit : ∀x∈S,x^m=A) :
    (∀x∈S,P.eval x=0) ↔ X^m-C A ∣ P := by
  let G : K[X] := X^m-C A
  have mon : G.Monic:=monic_X_pow_sub_C _ pos.ne'
  have deg : G.natDegree=m:=natDegree_X_pow_sub_C
  have root (x : K) (hx : x∈S) : G.eval x=0:=by simp [G,orbit x hx]
  constructor
  · intro vanish
    apply (modByMonic_eq_zero_iff_dvd mon).mp
    by_contra nz
    have le : S.card≤(P%ₘG).natDegree:=by
      apply card_le_degree_of_subset_roots
      intro x hx
      apply (mem_roots nz).mpr
      have ident:=congrArg (fun F : K[X]=>F.eval x) (modByMonic_add_div P mon)
      simpa only [eval_add,eval_mul,root x hx,zero_mul,add_zero,vanish x hx] using ident
    have ng : G≠1:=by intro e;rw [e,natDegree_one] at deg;omega
    have lt:=natDegree_modByMonic_lt P mon ng
    omega
  · rintro ⟨Q,eq⟩ x hx
    rw [eq,eval_mul,root x hx,zero_mul]

/-- At least two full turns of the support, with the final endpoint omitted,
are needed for a whole root orbit to vanish. -/
theorem orbit_width {P : K[X]} (dense : ∀i≤P.natDegree,P.coeff i≠0)
    {m : ℕ} (pos : 0<m) {A : K} (div : X^m-C A∣P) : 2*m≤P.natDegree+1 := by
  obtain ⟨Q,eq⟩:=div
  have nz : P≠0:=by intro e;have := dense 0 (Nat.zero_le _);simp_all
  have gn : (X^m-C A:K[X])≠0:= (monic_X_pow_sub_C _ pos.ne').ne_zero
  have qn : Q≠0:=by rintro rfl;simp_all
  have deg : P.natDegree=m+Q.natDegree:=by rw [eq,natDegree_mul gn qn,natDegree_X_pow_sub_C]
  by_contra! thin
  have gap:=dense (m-1) (by omega)
  rw [eq,sub_mul,coeff_sub,coeff_C_mul,coeff_X_pow_mul',if_neg (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree<m-1)] at gap
  simp at gap

theorem dense {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5) (split : q%3=1)
    (band : 3*a+2<q) (i : ℕ) (le : i≤(compressed a (1:ZMod q)).natDegree) :
    (compressed a (1:ZMod q)).coeff i≠0 := by
  have top:=(CubicHasseUnitTwistDegree.support (k:=(compressed a (1:ZMod q)).natDegree) band).mp
    (coeff_natDegree (p:=compressed a (1:ZMod q)) ▸ leadingCoeff_ne_zero.mpr
      (compressed_size hp split band).1)
  exact (CubicHasseUnitTwistDegree.support band).mpr (by omega)

/-- If the supplied reciprocal twists form a complete nonzero m-point
orbit, dense support guarantees a hit from order floor((d+1)/2)+1 on. -/
theorem coset_survives {p q a m : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) (pos : 0<m) (A : ZMod q) (unit : A≠0)
    (S : Finset (ZMod q)) (size : m≤S.card) (orbit : ∀x∈S,x^m=A)
    (short : (compressed a (1:ZMod q)).natDegree+1<2*m) :
    ∃x∈S,value (model x⁻¹) (3*a+2) 1≠0 := by
  by_contra! none
  have vanish (x : ZMod q) (hx : x∈S) : (compressed a (1:ZMod q)).eval x=0:=by
    have non : x≠0:=by rintro rfl;have := orbit 0 hx;simp [zero_pow pos.ne',unit.symm] at this
    have eq:=none x hx
    rw [reciprocal a (inv_ne_zero non),inv_inv,mul_eq_zero,or_iff_right (pow_ne_zero _ (inv_ne_zero non))] at eq
    exact eq
  exact (not_le_of_gt short) (orbit_width (dense hp split band) pos ((orbit_iff _ pos A S size orbit).mp vanish))

/-- Exact opposite-twist obstruction at any nonzero unit parameter. -/
theorem opposite_iff (a : ℕ) {b : K} (unit : b≠0) (two : (2:K)≠0) :
    (value (model b) (3*a+2) 1=0 ∧ value (model (-b)) (3*a+2) 1=0) ↔
      X^2-C ((b⁻¹)^2) ∣ compressed a (1:K) := by
  classical
  let x:=b⁻¹
  have xn : x≠-x:=by
    intro e
    have h : (2:K)*x=0:=by linear_combination e
    exact (mul_ne_zero two (inv_ne_zero unit)) h
  have ob:=orbit_iff (compressed a (1:K)) (m:=2) (by decide) (x^2) {x,-x}
    (by simp [xn]) (by intro y hy;simp only [mem_insert,mem_singleton] at hy;rcases hy with rfl|rfl <;> ring)
  rw [←ob,reciprocal a unit,reciprocal a (neg_ne_zero.mpr unit)]
  simp [x,pow_ne_zero _ unit,pow_ne_zero _ (neg_ne_zero.mpr unit)]

/-- The two public opposite units always include a nonzero reading in a
carry range of compressed degree at most two. -/
theorem opposite_short {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) (short : min a ((q-3-(p-1)%q)/3)≤2)
    {b : ZMod q} (unit : b≠0) :
    value (model b) (3*a+2) 1≠0 ∨ value (model (-b)) (3*a+2) 1≠0 := by
  by_contra! fail
  have two : (2:ZMod q)≠0:=by
    intro e
    have d : q∣2 := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 q).mp (by exact_mod_cast e)
    have := Nat.le_of_dvd (by decide : 0<2) d
    have := (Fact.out : q.Prime).two_le
    omega
  have width:=orbit_width (dense hp split band) (by decide : 0<2) ((opposite_iff a unit two).mp fail)
  rw [CubicHasseUnitTwistDegree.degree_exact hp split band] at width
  omega

end PrimeFactors.CubicHassePairedTwists
