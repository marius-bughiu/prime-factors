import PrimeFactors.CubicDiscriminantPopulation
import PrimeFactors.CubicCoefficientPopulation

/-! Full-width population estimates after conditioning the uniform regular
coefficient draw on either value of its publicly measurable Jacobi sign. -/
namespace PrimeFactors.CubicDiscriminantConditioning

open Finset CubicCoefficientPopulation CubicCoefficientMeanBudget
open CubicCoefficientSampling CubicDiscriminantPopulation CubicRegularCoefficientCount MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open scoped Classical

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

noncomputable def signRate (same : Bool) (z : ℕ×ℕ) : ℚ :=
  if h : z.1.Prime ∧ z.2.Prime ∧ z.1≠z.2 then
    letI : Fact z.1.Prime:=⟨h.1⟩
    letI : Fact z.2.Prime:=⟨h.2.1⟩
    let co:=(Nat.coprime_primes h.1 h.2.1).mpr h.2.2
    let S:=bucket co same
    ((S∩tested (z.1*z.2)).card:ℚ)/S.card
  else 0

private theorem scale (same : Bool) (z : ℕ×ℕ) (hz : z∈eligible) :
    signRate same z≤(if same then 2 else 3)*rate true z := by
  obtain ⟨pm,qm,lt⟩:=eligible_props hz
  obtain ⟨pl,_,pp⟩:=prime_props pm
  obtain ⟨ql,_,qp⟩:=prime_props qm
  letI : Fact z.1.Prime:=⟨pp⟩
  letI : Fact z.2.Prime:=⟨qp⟩
  have twoX : 2<X:=by decide +kernel
  have op : z.1≠2:=by omega
  have oq : z.2≠2:=by omega
  let co:=(Nat.coprime_primes pp qp).mpr lt.ne
  let S:=sample co (regular z.1) (regular z.2)
  let B:=bucket co same
  let T:=tested (z.1*z.2)
  have incl : B⊆S:=fun x h=>((bucket_iff op oq co x same).mp h).1
  have num : ((B∩T).card:ℚ)≤(S∩T).card:=by exact_mod_cast card_le_card (inter_subset_inter_right incl)
  obtain ⟨cP,cM⟩:=bucket_size op oq co
  have cardS : S.card=(regular z.1).card*(regular z.2).card:=sample_card ..
  have min_reg {t : ℕ} [Fact t.Prime] (ht : t≠2) : 3≤(regular t).card:=by
    obtain ⟨_,h⟩:=local_counts ht; rw [h,negative_count ht]
    have big : 3≤t:=by have := (Fact.out : t.Prime).two_le;omega
    have d : 1≤(t-1)/2:=by omega
    nlinarith
  have large : 9≤S.card:=by rw [cardS];exact Nat.mul_le_mul (min_reg op) (min_reg oq)
  have sizes : 0<B.card ∧ S.card≤(if same then 2 else 3)*B.card:=by
    cases same <;> simp only [B,if_true,Bool.false_eq_true,if_false] <;> omega
  have bpos : (0:ℚ)<B.card:=by exact_mod_cast sizes.1
  have spos : (0:ℚ)<S.card:=by exact_mod_cast (show 0<S.card by omega)
  have den : (S.card:ℚ)≤(if same then 2 else 3)*(B.card:ℚ):=by
    cases same <;> exact_mod_cast sizes.2
  have coeff : (0:ℚ)≤(if same then 2 else 3):=by cases same <;> decide
  have ok : z.1.Prime ∧ z.2.Prime ∧ z.1≠z.2:=⟨pp,qp,lt.ne⟩
  change signRate _ _≤_
  simp only [signRate,rate,dif_pos ok,pool,if_true]
  change ((B∩T).card:ℚ)/B.card≤(if same then 2 else 3)*(((S∩T).card:ℚ)/S.card)
  rw [←mul_div_assoc,div_le_div_iff₀ bpos spos]
  calc _ ≤ ((S∩T).card:ℚ)*S.card:=mul_le_mul_of_nonneg_right num spos.le
       _ ≤ ((S∩T).card:ℚ)*((if same then 2 else 3)*(B.card:ℚ)):=by gcongr
       _ = _ := by ring

/-- Uniform eligible product, then uniform coefficients within the selected sign cell. -/
theorem conditional_mean (same : Bool) :
    mean (signRate same)<1/(2:ℚ)^(if same then 998 else 997) := by
  have sum := sum_le_sum (scale same)
  have out : mean (signRate same)≤(if same then 2 else 3)*mean (rate true):=by
    unfold mean
    rw [←mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right sum (by positivity)
  have h:=mean_lt true
  cases same <;> simp only [Bool.false_eq_true,if_true,if_false] at * <;> norm_num at h ⊢ <;> linarith

end PrimeFactors.CubicDiscriminantConditioning
