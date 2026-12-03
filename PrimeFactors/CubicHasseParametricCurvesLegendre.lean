import PrimeFactors.CubicHasseParametricCurvesPopulation
import PrimeFactors.CubicHasseParametricCurvesSplit

/-! The degree-six Legendre j-map in integral short form. Its three rational
roots force the entire Hasse grid to miss when both primes are 1 modulo 4. -/
noncomputable section
namespace PrimeFactors.CubicHasseParametricCurvesLegendre
open Polynomial Finset CubicHasseRandomCurves CubicHasseParametricCurves
open CubicHasseParametricCurvesPopulation CubicHasseParametricCurvesSplit
open scoped Classical Polynomial
open private four_twenty from PrimeFactors.CubicHasseRandomCurvesPopulation
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def model (t : ZMod p) : Row (ZMod p) := (-3*(t^2-t+1),-(2*t-1)*(t+1)*(t-2))
noncomputable def f (p : ℕ) : (ZMod p)[X] := 4*(X^2-X+1)^3
noncomputable def g (p : ℕ) : (ZMod p)[X] := 27*X^2*(X-1)^2

private theorem eg (t : ZMod p) : (g p).eval t=27*t^2*(t-1)^2:=by simp [g]
private theorem disc (t : ZMod p) : delta (model t)= -27*(g p).eval t:=by rw [eg];dsimp [delta,model];ring

noncomputable def family (lp : 3<p) : Family p where
  domain := (univ.erase 0).erase 1
  model := model
  num := f p
  den := g p
  smooth t ht := by
    have ts : t≠1 ∧ t≠0:=by simpa using ht
    rw [disc,eg]
    exact mul_ne_zero (neg_ne_zero.mpr (four_twenty lp).2)
      (mul_ne_zero (mul_ne_zero (four_twenty lp).2 (pow_ne_zero _ ts.2)) (pow_ne_zero _ (sub_ne_zero.mpr ts.1)))
  regular t ht := by
    have ts : t≠1 ∧ t≠0:=by simpa using ht
    rw [eg]
    exact mul_ne_zero (mul_ne_zero (four_twenty lp).2 (pow_ne_zero _ ts.2)) (pow_ne_zero _ (sub_ne_zero.mpr ts.1))
  presents t ht := by
    have ts : t≠1 ∧ t≠0:=by simpa using ht
    rw [label,disc,eg]
    simp only [f,eval_mul,eval_ofNat,eval_pow,eval_add,eval_sub,eval_X,eval_one,model]
    field_simp [(four_twenty lp).2,ts.2,sub_ne_zero.mpr ts.1]
    ring

theorem domain_card (lp : 3<p) : (family lp).domain.card=p-2 := by
  change ((univ.erase (0:ZMod p)).erase 1).card=p-2
  rw [card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

theorem degree (lp : 3<p) : max (family lp).num.natDegree (family lp).den.natDegree≤6 := by
  apply max_le <;> change Polynomial.natDegree _ ≤ 6
  · dsimp [family,f];compute_degree
  · dsimp [family,g];compute_degree;decide

theorem varies (lp : 3<p) : nonconstant (family lp).num (family lp).den := by
  intro j eq
  have check:=congrArg (fun P : (ZMod p)[X]=>P.eval 0) eq
  exact (four_twenty lp).1 (by simpa [family,f,g] using check)

private theorem eq_split (t : ZMod p) :
    poly (model t)=splitPoly (-1-t) (2-t) (2*t-1) := by
  simp [poly,model,splitPoly,map_sub,map_mul,map_add,map_neg,map_pow,
    show C (2:ZMod p)=(2:(ZMod p)[X]) from C_eq_natCast 2,
    show C (3:ZMod p)=(3:(ZMod p)[X]) from C_eq_natCast 3];ring

theorem empty (lp : 3<p) (res : p%4=1) : hits (family lp)=∅ := by
  apply eq_empty_of_forall_not_mem
  intro t hh
  have hd:=(hits_sub _ hh)
  have ts : t≠1 ∧ t≠0:=by simpa [family] using hd
  have val:= (mem_filter.mp hh).2
  have th : (3:ZMod p)≠0:=by
    intro z;apply (four_twenty lp).2;rw [show (27:ZMod p)=3^3 by norm_num,z];simp
  have a : -1-t≠2-t:=by intro e;apply th;linear_combination -e
  have b : -1-t≠2*t-1:=by intro e;apply (mul_ne_zero th ts.2);linear_combination -e
  have c : 2-t≠2*t-1:=by intro e;apply (mul_ne_zero th (sub_ne_zero.mpr ts.1));linear_combination -e
  have neq:=nonzero res _ _ _ a b c
  obtain ⟨k,e⟩:=(Fact.out : p.Prime).odd_of_ne_two (by omega)
  change ((poly (model t))^((p-1)/2)).coeff (2*((p-1)/2))=0 at val
  rw [eq_split,show 2*((p-1)/2)=p-1 by omega] at val
  exact neq val

theorem none_both (co : p.Coprime q) (lp : 3<p) (lq : 3<q) (pr : p%4=1) (qr : q%4=1) :
    separated co (family lp) (family lq)=∅ := by
  simp [separated,empty lp pr,empty lq qr,lift]

end PrimeFactors.CubicHasseParametricCurvesLegendre
