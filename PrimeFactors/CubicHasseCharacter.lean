import PrimeFactors.CubicHasseCoefficient
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! The own-prime central coefficient is the negative of the complete
quadratic-character sum, reduced in that field. -/
namespace PrimeFactors.CubicHasseCharacter

open Polynomial Finset CubicHasseCoefficient
open scoped Polynomial

private theorem powers {p : ℕ} [Fact p.Prime] {i : ℕ} (bound : i<2*(p-1)) :
    (∑x : ZMod p,x^i)=if i=p-1 then -1 else 0 := by
  have P:=(Fact.out : p.Prime).one_lt
  by_cases small : i<p-1
  · rw [if_neg (by omega)]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card];exact small)
  by_cases eq : i=p-1
  · subst i;rw [if_pos rfl]
    have e:=sum_erase_add (univ : Finset (ZMod p)) (fun x=>x^(p-1)) (mem_univ 0)
    dsimp only at e
    rw [zero_pow (by omega : p-1≠0),add_zero] at e
    rw [←e,sum_congr rfl (fun x hx=>ZMod.pow_card_sub_one_eq_one (mem_erase.mp hx).1),
      sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      Nat.cast_sub (by omega : 1≤p),ZMod.natCast_self,zero_sub,Nat.cast_one]
  rw [if_neg eq]
  have shifts (x : ZMod p) : x^i=x^(i-(p-1)):=by
    by_cases zero : x=0
    · simp [zero,show i≠0 by omega,show i-(p-1)≠0 by omega]
    · conv_lhs=>rw [show i=i-(p-1)+(p-1) by omega,pow_add,ZMod.pow_card_sub_one_eq_one zero,mul_one]
  simp_rw [shifts]
  exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card];omega)

theorem character {p h : ℕ} [Fact p.Prime] (odd : p≠2) (hp : p=2*h+1)
    {F : (ZMod p)[X]} (deg : F.natDegree≤3) :
    ((∑x : ZMod p,quadraticChar (ZMod p) (F.eval x) : ℤ):ZMod p) = -((F^h).coeff (2*h)) := by
  classical
  let G:=F^h
  have P:=(Fact.out : p.Prime).one_lt
  have D : G.natDegree≤3*h:=natDegree_pow_le.trans (by simpa only [Nat.mul_comm h] using Nat.mul_le_mul_left h deg)
  have evaluate (x : ZMod p) : (quadraticChar (ZMod p) (F.eval x):ZMod p)=G.eval x:=by
    rw [quadraticChar_eq_pow_of_char_ne_two' (by rwa [ZMod.ringChar_zmod_n]),ZMod.card]
    simp only [G,eval_pow,show p/2=h by omega]
  rw [Int.cast_sum];simp_rw [evaluate]
  calc
    _=∑i∈G.support,G.coeff i*(∑x : ZMod p,x^i):=by
      simp_rw [Polynomial.eval_eq_sum,Polynomial.sum_def];rw [sum_comm]
      simp_rw [mul_sum]
    _=∑i∈G.support,if i=2*h then -G.coeff i else 0:=by
      apply sum_congr rfl;intro i hi
      have low:=le_natDegree_of_mem_supp i hi
      rw [powers (by omega : i<2*(p-1)),show p-1=2*h by omega]
      split <;> simp
    _= -((F^h).coeff (2*h)):=by
      rw [sum_ite_eq']
      split
      · rfl
      · rename_i hn;rw [Polynomial.not_mem_support_iff.mp hn];simp [G]

end PrimeFactors.CubicHasseCharacter
