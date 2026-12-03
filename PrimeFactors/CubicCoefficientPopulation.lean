import PrimeFactors.CubicCoefficientMeanBudget
import PrimeFactors.CubicCoefficientSampling
import PrimeFactors.CubicPermutationTypeCoverage

/-! Average probability that both actual cubic central moments pass at a
full-width prime product under uniform draws of the two norm-one cubic coefficients. -/
namespace PrimeFactors.CubicCoefficientPopulation

open Finset CubicIrreducibleFamily CubicCoefficientSampling CubicRegularCoefficientCount
open CubicPermutationTypeCoverage MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

noncomputable def pool (separableOnly : Bool) (p : ℕ) [Fact p.Prime] : Finset (Row p) :=
  if separableOnly then regular p else univ

theorem pool_card (separableOnly : Bool) (p : ℕ) [Fact p.Prime] :
    (pool separableOnly p).card=if separableOnly then p^2-p+1 else p^2 := by
  cases separableOnly <;> simp [pool,CubicRegularCoefficientCount.count,ZMod.card,sq]

/-- At fixed distinct primes the sample takes each allowed coefficient
pair modulo the product once, using independent CRT reductions for both
coefficients. The numerator tests the ordinary integer recurrences. -/
noncomputable def rate (separableOnly : Bool) (z : ℕ×ℕ) : ℚ :=
  if h : z.1.Prime ∧ z.2.Prime ∧ z.1≠z.2 then
    letI : Fact z.1.Prime:=⟨h.1⟩
    letI : Fact z.2.Prime:=⟨h.2.1⟩
    let co:=(Nat.coprime_primes h.1 h.2.1).mpr h.2.2
    let S:=sample co (pool separableOnly z.1) (pool separableOnly z.2)
    ((S∩tested (z.1*z.2)).card:ℚ)/S.card
  else 0

/-- All six split-root orderings, the two nonbase seeds in the mixed
case, and the irreducible count enter with their own multiplicities. -/
theorem local_bound {p q : ℕ} [Fact p.Prime] (lt : p<q) :
    6*(regularRows p q).card ≤ ((p-1).gcd (q-1))^2+3*p+12*q := by
  have split:=CubicSplitPermutationCount.bound (G:=(ZMod p)ˣ) (show 0<q by omega)
  simp only [ZMod.card_units,Nat.gcd_comm (q-1) (p-1)] at split
  have all:=coverage lt
  have irreducible:=CubicIrreducibleFamilyCount.at_most_partner lt
  rw [sq];omega

private theorem pool_lower (separableOnly : Bool) {p : ℕ} [Fact p.Prime] (pl : X≤p-1) :
    X^2≤(pool separableOnly p).card := by
  have pos : 0<p:=(Fact.out : p.Prime).pos
  have low:=Nat.pow_le_pow_left pl 2
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [pool_card]
  have sqr : (k+1)^2=k^2+2*k+1:=by ring
  simp only [Nat.succ_sub_one] at low
  cases separableOnly <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.succ_eq_add_one,sqr] <;> omega

private theorem scale (separableOnly : Bool) (z : ℕ×ℕ) (hz : z∈eligible) :
    6*(X:ℚ)^2*rate separableOnly z≤(((z.1-1).gcd (z.2-1):ℕ):ℚ)^2+42*(X:ℚ) := by
  obtain ⟨pm,qm,lt⟩:=eligible_props hz
  obtain ⟨pl,_,pp⟩:=prime_props pm
  obtain ⟨ql,_,qp⟩:=prime_props qm
  have pu:=(mem_primes.mp pm).1.2;have qu:=(mem_primes.mp qm).1.2
  letI : Fact z.1.Prime:=⟨pp⟩;letI : Fact z.2.Prime:=⟨qp⟩
  let g:=(z.1-1).gcd (z.2-1)
  let U:=regularRows z.1 z.2 ∪ (regular z.1)ᶜ
  let L:=pool separableOnly z.1;let R:=pool separableOnly z.2
  let co:=(Nat.coprime_primes pp qp).mpr lt.ne
  let S:=sample co L R
  let H:=(S∩tested (z.1*z.2)).card
  have cap : H≤U.card*R.card:=by
    apply sample_bound;intro r _ per
    by_cases h : r∈regular z.1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2,per⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  have size := card_union_le (regularRows z.1 z.2) (regular z.1)ᶜ
  have singular : (regular z.1)ᶜ.card=z.1-1:=by
    rw [card_compl,CubicRegularCoefficientCount.count,Fintype.card_prod,ZMod.card,←sq]
    have pos:=pp.pos
    have low : z.1≤z.1^2:=by nlinarith
    omega
  rw [singular] at size
  have count:=local_bound lt
  have ucount : 6*U.card≤g^2+42*X:=by dsimp only [U,g];omega
  have minL : X^2≤L.card:=pool_lower separableOnly pl
  have minR : X^2≤R.card:=pool_lower separableOnly ql
  have xp : 0<(X:ℚ):=by exact_mod_cast (by decide +kernel : 0<X)
  have ml : (X:ℚ)^2≤L.card:=by exact_mod_cast minL
  have mr : (X:ℚ)^2≤R.card:=by exact_mod_cast minR
  have lp : 0<(L.card:ℚ):=lt_of_lt_of_le (by positivity : 0<(X:ℚ)^2) ml
  have rp : 0<(R.card:ℚ):=lt_of_lt_of_le (by positivity : 0<(X:ℚ)^2) mr
  have ca : (H:ℚ)≤U.card*R.card:=by exact_mod_cast cap
  have c2 : 6*(U.card:ℚ)≤(g:ℚ)^2+42*(X:ℚ):=by exact_mod_cast ucount
  have obs : rate separableOnly z=(H:ℚ)/(L.card*R.card):=by
    simp only [rate,dif_pos (show z.1.Prime ∧ z.2.Prime ∧ z.1≠z.2 from ⟨pp,qp,lt.ne⟩),H,S,sample_card,Nat.cast_mul,L,R]
  rw [obs,←mul_div_assoc,div_le_iff₀ (mul_pos lp rp)]
  change 6*(X:ℚ)^2*(H:ℚ)≤((g:ℚ)^2+42*(X:ℚ))*(L.card*R.card)
  calc _ ≤ 6*(X:ℚ)^2*(U.card*R.card) := by gcongr
       _ = (6*(U.card:ℚ))*((X:ℚ)^2)*(R.card:ℚ) := by ring
       _ ≤ ((g:ℚ)^2+42*(X:ℚ))*L.card*R.card := by gcongr
       _ = _ := by ring

/-- Uniform eligible product first, then uniform coefficients conditional
on that product. Both the unrestricted draw (including all singular hits)
and the draw conditioned on squarefreeness at both primes obey this bound. -/
theorem mean_lt (separableOnly : Bool) :
    CubicCoefficientMeanBudget.mean (rate separableOnly)<1/(2:ℚ)^999 :=
  CubicCoefficientMeanBudget.budget _ (scale separableOnly)

end PrimeFactors.CubicCoefficientPopulation
