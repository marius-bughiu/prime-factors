import PrimeFactors.CharacterWindowMoment
import PrimeFactors.PhaseCharacters

/-! A quadratic convolution estimate over every odd squarefree modulus.
The proof uses the prime autocorrelation identity, then applies the two
factor estimates successively in Chinese remainder coordinates. -/
namespace PrimeFactors.JacobiEnergy
open Finset ReciprocalSumCharacter

def Good (d : ℕ) [NeZero d] : Prop :=
  (∑ x : ZMod d, sign x) = 0 ∧
  ∀ f : ZMod d → ℤ, ∑ y, (∑ x, f x * sign (y+x))^2 ≤ (d:ℤ)*∑ x, (f x)^2

private theorem prime_sign {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    sign x = quadraticChar (ZMod p) x := by
  rw [sign,←jacobiSym.legendreSym.to_jacobiSym,legendreSym,ZMod.coe_valMinAbs]

private theorem correlation {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) (a b : ZMod p) :
    ∑ y, sign (y+a) * sign (y+b) = (if a=b then (p:ℤ) else 0) - 1 := by
  by_cases same : a=b
  · subst b
    have term (y : ZMod p) : sign (y+a)*sign (y+a) = 1 - if y = -a then 1 else 0 := by
      by_cases zero : y = -a
      · simp [zero,prime_sign]
      rw [if_neg zero, prime_sign]
      rcases quadraticChar_dichotomy (show y+a ≠ 0 by simpa [eq_neg_iff_add_eq_zero] using zero)
        with h|h <;> rw [h] <;> decide
    simp [term,sum_sub_distrib,ZMod.card]
  rw [if_neg same,zero_sub]
  simp_rw [prime_sign,←map_mul]
  exact phaseCharacters_shift_sum (by rwa [ZMod.ringChar_zmod_n]) same

private theorem prime {p : ℕ} [Fact p.Prime] (odd : p ≠ 2) : Good p := by
  refine ⟨?_,fun f => ?_⟩
  · simp_rw [prime_sign]
    exact quadraticChar_sum_zero (by rwa [ZMod.ringChar_zmod_n])
  have term (a b : ZMod p) :
      ∑ y, f a*sign (y+a)*(f b*sign (y+b)) =
        (if b=a then (p:ℤ)*(f a)^2 else 0) - f a*f b := by
    simp_rw [mul_mul_mul_comm (f a) _ (f b),←mul_sum,correlation odd]
    by_cases h : a=b
    · subst b; simp; ring
    simp [h,Ne.symm h]
  calc
    _ = ∑ a, ∑ b, ∑ y, f a*sign (y+a)*(f b*sign (y+b)) := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = (p:ℤ)*(∑ x, (f x)^2) - (∑ x, f x)^2 := by
      simp_rw [term,sum_sub_distrib]
      simp [mul_sum,sq,sum_mul_sum]
      rw [←mul_sum,sum_mul_sum]
    _ ≤ _ := sub_le_self _ (sq_nonneg _)

private theorem tensor {a b : ℕ} [NeZero a] [NeZero b] (ha : Good a) (hb : Good b)
    (f : ZMod a × ZMod b → ℤ) :
    ∑ y : ZMod a × ZMod b,
      (∑ x : ZMod a × ZMod b, f x * (sign (y.1+x.1) * sign (y.2+x.2)))^2 ≤
        (a:ℤ)*b*∑ x, (f x)^2 := by
  let g (x : ZMod a) (v : ZMod b) := ∑ z : ZMod b, f (x,z)*sign (v+z)
  have rearrange (u : ZMod a) (v : ZMod b) :
      (∑ x : ZMod a × ZMod b, f x * (sign (u+x.1) * sign (v+x.2))) =
        ∑ x, g x v * sign (u+x) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [show g x v = _ from rfl, sum_mul]
    exact sum_congr rfl fun z _ => by dsimp; ring
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun x => (f x)^2)]
  simp_rw [rearrange]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s:=univ) fun v _ => ha.2 (fun x => g x v))
  rw [←mul_sum,mul_assoc,sum_comm (f:=fun v x => (g x v)^2),mul_sum (a:=(b:ℤ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum fun x _ => hb.2 (fun z => f (x,z))

private theorem combine {a b : ℕ} [NeZero a] [NeZero b]
    (cop : a.Coprime b) (ha : Good a) (hb : Good b) : Good (a*b) := by
  let e := ZMod.chineseRemainder cop
  have split (z : ZMod (a*b)) : sign z = sign (e z).1 * sign (e z).2 := by
    have h := ZMod.coe_valMinAbs z
    conv => lhs; rw [← h,sign_cast,jacobiSym.mul_right]
    conv => rhs; rw [← h,map_intCast]
    change _ = sign (z.valMinAbs : ZMod a) * sign (z.valMinAbs : ZMod b)
    rw [sign_cast,sign_cast]
  constructor
  · rw [Fintype.sum_equiv e.toEquiv _ (fun x => sign x.1*sign x.2) split,
      Fintype.sum_prod_type]
    simp [←mul_sum,hb.1]
  intro f
  let g (z : ZMod a × ZMod b) := f (e.symm z)
  have fg (x : ZMod (a*b)) : f x = g (e x) := by simp [g]
  have changeVars (y : ZMod (a*b)) :
      (∑ x, f x * sign (y+x))^2 =
      (∑ x : ZMod a × ZMod b, g x * (sign ((e y).1+x.1) * sign ((e y).2+x.2)))^2 := by
    congr 1
    apply Fintype.sum_equiv e.toEquiv
    intro x
    rw [fg x,split,map_add]
    rfl
  rw [Fintype.sum_equiv e.toEquiv _ (fun y =>
      (∑ x : ZMod a × ZMod b, g x * (sign (y.1+x.1) * sign (y.2+x.2)))^2) changeVars,
    Fintype.sum_equiv e.toEquiv _ (fun x => (g x)^2) (fun x => congrArg (· ^ 2) (fg x)),
    Nat.cast_mul]
  exact tensor ha hb g

theorem squarefree {d : ℕ} (large : 1 < d) (odd : Odd d)
    (sf : Squarefree d) : ∀ [NeZero d], Good d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro nz
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd large.ne'
    obtain ⟨m,eq⟩ := hpd
    subst d
    have om := Nat.odd_mul.mp odd
    have od : p ≠ 2 := by have := Nat.odd_iff.mp om.1; omega
    letI : Fact p.Prime := ⟨hp⟩
    by_cases one : m = 1
    · subst m; simp only [mul_one] at *; exact prime od
    have mp := om.2.pos
    letI : NeZero m := ⟨mp.ne'⟩
    obtain ⟨cop,_,sm⟩ := Nat.squarefree_mul_iff.mp sf
    have lt : m < p*m := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt mp
    exact combine cop (prime od) (ih m lt (by omega) om.2 sm)

end PrimeFactors.JacobiEnergy
