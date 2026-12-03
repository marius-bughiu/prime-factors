import PrimeFactors.CubicHasseSextic

/-! Unit twists of the sextic family at the fixed translation one. -/
noncomputable section
namespace PrimeFactors.CubicHasseUnitTwists

open Polynomial Finset CubicHasseCoefficient CubicHasseSextic
open scoped Polynomial Classical
open private deg from PrimeFactors.CubicHasseSextic

variable {K : Type*} [Field K]

private abbrev cross (a : ℕ) (b : K) := shift (model b) (3*a+2)

/-- The polynomial obtained by selecting translation degrees 2,5,8,.... -/
def compressed (a : ℕ) (b : K) : K[X] :=
  ∑ k ∈ range (a+1), monomial k ((cross a b).coeff (3*k+2))

private lemma coeff_compressed (a k : ℕ) (b : K) :
    (compressed a b).coeff k=(cross a b).coeff (3*k+2) := by
  by_cases le : k≤a
  · simp [compressed,finset_sum_coeff,coeff_monomial,Nat.lt_succ_iff,le]
  have zero := coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt (degree (deg b) (3*a+2)) (show 3*a+2 < 3*k+2 by omega))
  simp [compressed,finset_sum_coeff,coeff_monomial,Nat.lt_succ_iff,le,zero]

/-- Every surviving translation exponent is 2 mod 3. -/
theorem expand_identity (a : ℕ) (b : K) :
    shift (model b) (3*a+2)=X^2*expand K 3 (compressed a b) := by
  ext i
  rw [coeff_X_pow_mul',coeff_expand (by decide : 0<3)]
  by_cases form : i%3=2
  · rw [if_pos (by omega),if_pos (by omega),coeff_compressed]
    congr 1
    omega
  · rw [shift,hasseDeriv_coeff,coefficient,if_neg (by omega : ¬3∣i+2*(3*a+2)),mul_zero]
    split_ifs with two div
    · omega
    all_goals rfl

private theorem scale_coefficient (a k : ℕ) (b : K) :
    (cross a b).coeff (3*k+2)=(cross a (1:K)).coeff (3*k+2)*b^(a-k) := by
  simp only [cross,shift,hasseDeriv_coeff,coefficient,if_pos (by omega : 3∣3*k+2+2*(3*a+2)),
    show 3*a+2-(3*k+2+2*(3*a+2))/3=a-k by omega,one_pow,one_mul]
  ring

/-- Replacing the nonzero cubic constant by b at translation 1 evaluates the
one fixed compressed polynomial at the reciprocal of b. -/
theorem reciprocal (a : ℕ) {b : K} (unit : b≠0) :
    value (model b) (3*a+2) 1=b^a*(compressed a (1:K)).eval b⁻¹ := by
  rw [←shift_eval,expand_identity,eval_mul,eval_pow,eval_X,one_pow,one_mul]
  have e : (expand K 3 (compressed a b)).eval 1=(compressed a b).eval 1 := by
    change ((compressed a b).comp (X^3)).eval 1=_
    rw [eval_comp,eval_pow,eval_X,one_pow]
  rw [e]
  simp only [compressed,eval_finset_sum,eval_monomial,one_pow,mul_one,mul_sum]
  apply sum_congr rfl
  intro k hk
  have le : k≤a := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [scale_coefficient a k b]
  have pow : b^a*(b⁻¹)^k=b^(a-k) := by
    rw [inv_pow,←Nat.sub_add_cancel le,pow_add]
    field_simp
  rw [←pow]
  ring

private lemma compressed_size {q p a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=6*a+5) (split : q%3=1) (band : 3*a+2<q) :
    compressed a (1:ZMod q)≠0 ∧
    (shift (model (1:ZMod q)) (3*a+2)).natDegree=2+3*(compressed a (1:ZMod q)).natDegree := by
  have nz := cross_nonzero hp split band (one_ne_zero : (1:ZMod q)≠0)
  rw [expand_identity] at nz
  have ex : expand (ZMod q) 3 (compressed a 1)≠0 := right_ne_zero_of_mul nz
  exact ⟨fun zero => ex (by rw [zero,map_zero]),by
    rw [expand_identity,natDegree_mul (pow_ne_zero _ X_ne_zero) ex,natDegree_X_pow,natDegree_expand,
      Nat.mul_comm]⟩

/-- Bad unit choices over the ordinary prime. -/
def bad (q a : ℕ) [Fact q.Prime] : Finset (ZMod q)ˣ :=
  univ.filter fun b => value (model (b:ZMod q)) (3*a+2) 1=0

theorem bad_le_degree {q p a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=6*a+5) (split : q%3=1) (band : 3*a+2<q) :
    (bad q a).card≤(compressed a (1:ZMod q)).natDegree := by
  have nz := (compressed_size hp split band).1
  let image := (bad q a).image (fun b : (ZMod q)ˣ => ((b:ZMod q)⁻¹))
  have card : image.card=(bad q a).card := card_image_of_injective _ (fun x y eq => by
    apply Units.ext
    exact inv_injective eq)
  have size : image.card≤(compressed a (1:ZMod q)).natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    apply (mem_roots nz).mpr
    have test := (mem_filter.mp hb).2
    rw [reciprocal a b.ne_zero] at test
    exact (mul_eq_zero.mp test).resolve_left (pow_ne_zero _ b.ne_zero)
  rw [card] at size
  exact size

theorem bad_bound {q p a : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=6*a+5) (split : q%3=1) (band : 3*a+2<q) :
    9*(bad q a).card+6≤(if p<q then q else 2*q) := by
  have size := bad_le_degree hp split band
  have dg := (compressed_size hp split band).2
  have powSize := natDegree_pow_le (p:=model (1:ZMod q)) (n:=3*a+2)
  have degreeModel := deg (1:ZMod q)
  have size3 : ((model (1:ZMod q))^(3*a+2)).natDegree≤3*(3*a+2) :=
    powSize.trans (by simpa only [Nat.mul_comm (3*a+2)] using Nat.mul_le_mul_left (3*a+2) degreeModel)
  split_ifs with lt
  · have c := HasseShiftDegree.degree_small_partner _ size3 (show 2*(3*a+2)+1=p by omega) lt
    change 3*(shift (model (1:ZMod q)) (3*a+2)).natDegree≤q at c
    omega
  · have c := HasseShiftDegree.degree_large_partner _ size3 (show 2*(3*a+2)+1=p by omega)
      (show q<p by omega) (show p<2*q by omega)
    change 3*(shift (model (1:ZMod q)) (3*a+2)).natDegree≤2*q at c
    omega

end PrimeFactors.CubicHasseUnitTwists
