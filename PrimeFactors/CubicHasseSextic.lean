import PrimeFactors.CubicHasseCoefficient

/-! The central coefficient for the j=0 curve y²=X³+b. At shift zero
the coefficient cannot separate either prime in a balanced product.
At a mixed pair the first surviving translation term has degree two. -/
noncomputable section
namespace PrimeFactors.CubicHasseSextic

open Polynomial CubicHasseCoefficient
open scoped Polynomial
open private choose_unit product_half from PrimeFactors.TranslatedHasse
variable {R : Type*} [CommRing R]

def model (b : R) : R[X] := X^3+C b

private theorem deg (b : R) : (model b).natDegree≤3:=by unfold model;compute_degree

theorem coefficient (b : R) (h j : ℕ) :
    ((model b)^h).coeff j=if 3∣j then b^(h-j/3)*(h.choose (j/3):R) else 0 := by
  have shape : model b=expand R 3 (X+C b):=by simp [model]
  rw [shape,←map_pow,coeff_expand (by decide : 0<3),coeff_X_add_C_pow]

private theorem zero_shift (b : R) (h : ℕ) : value (model b) h 0=((model b)^h).coeff (2*h):=by
  simp [value]

private theorem survives {p h : ℕ} [Fact p.Prime] (small : h<p) {b : ZMod p} (unit : b≠0) :
    ((model b)^h).coeff (2*h)≠0 ↔ 3∣2*h := by
  rw [coefficient];split
  · rename_i d;exact iff_of_true (mul_ne_zero (pow_ne_zero _ unit) (choose_unit small (by omega))) d
  · simp_all

theorem unshifted_local {p q h k : ℕ} [Fact p.Prime] (hp : p=2*h+1) (hq : q=2*k+1)
    (bound : k<p) {b : ZMod p} (unit : b≠0) :
    value (model b) (h+p*k) 0≠0 ↔ p%3=1 ∧ q%3=1 := by
  rw [local_product hp (deg _) k,zero_shift,mul_ne_zero_iff,
    survives (by omega : h<p) unit,survives bound unit]
  omega

/-- At either prime of a balanced pair, the unshifted coefficient has
the same vanishing status. The result holds for every unit constant b. -/
theorem unshifted_product {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*h+1) (hq : q=2*k+1) (pq : k<p) (qp : h<q)
    {b : ℤ} (bp : (b:ZMod p)≠0) (bq : (b:ZMod q)≠0) :
    let z:=reading (model b) (p*q) 0
    ((z:ZMod p)≠0 ↔ p%3=1 ∧ q%3=1) ∧ ((z:ZMod q)≠0 ↔ p%3=1 ∧ q%3=1) := by
  have leg {u v i l : ℕ} [Fact u.Prime] (hu : u=2*i+1) (hv : v=2*l+1)
      (small : l<u) (unit : (b:ZMod u)≠0) :
      ((reading (model b) (u*v) 0:ℤ):ZMod u)≠0 ↔ u%3=1 ∧ v%3=1 := by
    change (Int.castRingHom (ZMod u)) (value (model b) ((u*v-1)/2) 0)≠0 ↔ _
    rw [map_value,product_half hu hv,map_zero]
    simpa only [model,Polynomial.map_add,Polynomial.map_pow,map_X,map_C,Int.coe_castRingHom] using
      unshifted_local hu hv small unit
  exact ⟨leg hp hq pq bp,by simpa only [Nat.mul_comm q p] using (leg hq hp qp bq).trans and_comm⟩

/-- The coefficient of the square of the translation parameter in the
inert case p=6a+5; the constant and linear terms vanish already over Z. -/
theorem first_translation (b : R) (a : ℕ) :
    let F:=shift (model b) (3*a+2)
    F.coeff 0=0 ∧ F.coeff 1=0 ∧
      F.coeff 2=((6*a+6).choose 2:R)*b^a*((3*a+2).choose (2*a+2):R) := by
  dsimp only [shift]
  simp only [hasseDeriv_coeff,coefficient]
  rw [if_neg (by omega : ¬3∣0+2*(3*a+2)),if_neg (by omega : ¬3∣1+2*(3*a+2)),
    if_pos (by omega : 3∣2+2*(3*a+2)),show (2+2*(3*a+2))/3=2*a+2 by omega,
    show 3*a+2-(2*a+2)=a by omega,show 2+2*(3*a+2)=6*a+6 by omega,
    Nat.choose_symm_of_eq_add (show 6*a+6=2*(3*a+2)+2 by omega)]
  simp [mul_assoc]

theorem second_nonzero {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) {b : ZMod q} (unit : b≠0) :
    (shift (model b) (3*a+2)).coeff 2≠0 := by
  have two : (6*a+6).choose 2=(3*a+3)*p := by
    rw [Nat.choose_two_right,show 6*a+6-1=p by omega,show (6*a+6)*p=((3*a+3)*p)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
  have small : 3*a+3<q:=by omega
  have pos : 0<3*a+3:=by omega
  have left : ((3*a+3:ℕ):ZMod q)≠0:=by
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd];exact Nat.not_dvd_of_pos_of_lt pos small
  have right : (p:ZMod q)≠0:=by
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd,
      Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)]
    omega
  have non : (((6*a+6).choose 2:ℕ):ZMod q)≠0:=by rw [two,Nat.cast_mul];exact mul_ne_zero left right
  rw [(first_translation b a).2.2]
  exact mul_ne_zero (mul_ne_zero non (pow_ne_zero _ unit)) (choose_unit band (by omega))

theorem cross_nonzero {p q a : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=6*a+5)
    (split : q%3=1) (band : 3*a+2<q) {b : ZMod q} (unit : b≠0) :
    shift (model b) (3*a+2)≠0 := by
  intro zero
  exact second_nonzero hp split band unit (by rw [zero,coeff_zero])

/-- At the mixed public input N=6u+5, the literal translated coefficient
at t=b=1 consists of exactly u+1 positive integer summands. -/
theorem literal_length (u : ℕ) :
    let N:=6*u+5
    (N-1)/2-(N-1+2)/3+1=u+1 := by dsimp only;omega

end PrimeFactors.CubicHasseSextic
