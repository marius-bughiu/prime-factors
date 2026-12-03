import PrimeFactors.CubicHasseRandomCurvesContent
import PrimeFactors.CubicHasseCharacter

/-! A short curve distinguishes the two primes of the existing CM-menu
collision, using only two finite-field power sums in the certificate. -/
namespace PrimeFactors.CubicHasseRandomCurvesControl
open Polynomial Finset CubicHasseRandomCurves CubicHasseRandomCurvesContent
open CubicHasseContent CubicHasseSeparation
open scoped Polynomial

private def sumTo (p h : ℕ) : ℕ→ℕ
  | 0=>0
  | i+1=>(sumTo p h i+((i^3+i+5)%p)^h)%p

private theorem sumTo_spec {p : ℕ} [Fact p.Prime] (h t : ℕ) :
    (sumTo p h t:ZMod p)=∑i∈range t,((i:ZMod p)^3+i+5)^h := by
  induction t with
  | zero=>simp [sumTo]
  | succ k ih=>rw [sumTo,ZMod.natCast_mod,Nat.cast_add,ih,Nat.cast_pow,ZMod.natCast_mod]
               simp [sum_range_succ]

private theorem trace {p h : ℕ} [Fact p.Prime] (hp : p=2*h+1) (odd : p≠2) :
    own h (1,(5:ZMod p))= -(sumTo p h p:ZMod p) := by
  let f:=poly (1,(5:ZMod p))
  have deg : f.natDegree≤3:=by dsimp [f,poly];compute_degree
  have eq:=CubicHasseCharacter.character odd hp deg
  rw [Int.cast_sum] at eq
  have term (x : ZMod p) : (quadraticChar (ZMod p) (f.eval x):ZMod p)=(x^3+x+5)^h:=by
    rw [quadraticChar_eq_pow_of_char_ne_two' (by rwa [ZMod.ringChar_zmod_n]),ZMod.card]
    simp [f,poly,show p/2=h by omega]
  simp_rw [term] at eq
  have rep (i : Fin p) : ZMod.finEquiv p i=(i.val:ZMod p):=by
    rw [←map_natCast (ZMod.finEquiv p) i.val];simp
  have sub : ∑x : ZMod p,(x^3+x+5)^h=∑i∈range p,((i:ZMod p)^3+i+5)^h:=by
    calc _=∑i : Fin p,((ZMod.finEquiv p i)^3+ZMod.finEquiv p i+5)^h:=
              (Equiv.sum_comp (ZMod.finEquiv p).toEquiv _).symm
         _=_:=by simp_rw [rep];exact Fin.sum_univ_eq_sum_range (fun i : ℕ=>((i:ZMod p)^3+i+5)^h) p
  rw [sub,←sumTo_spec] at eq
  rw [eq,neg_neg]
  rfl

private instance prime269 : Fact (Nat.Prime 269):=⟨by norm_num1⟩
private instance prime509 : Fact (Nat.Prime 509):=⟨by norm_num1⟩

set_option maxRecDepth 8192 in
theorem coefficients : own 134 (1,(5:ZMod 269))=0 ∧ own 254 (1,(5:ZMod 509))=10 := by
  rw [trace (by decide : 269=2*134+1) (by decide),trace (by decide : 509=2*254+1) (by decide)]
  decide +kernel

theorem cutoff_control : cutoff (269*509)=213 := by
  have sq : 2563=(48*(269*509)+1).sqrt:=Nat.eq_sqrt.mpr (by decide)
  rw [cutoff,←sq]

/-- On precisely the same 269×509 product, every qualifying translation
window for this model returns the prime 269. -/
theorem content (s : ℤ) :
    let F : ℤ[X]:=X^3+X+5
    window F (269*509) s (cutoff (269*509))=269 := by
  dsimp only
  let F : ℤ[X]:=X^3+X+5
  have red (l : ℕ) [Fact l.Prime] : reduction F l=poly (1,(5:ZMod l)):=by
    simp [F,poly,reduction,show C (5:ZMod l)=(5:(ZMod l)[X]) from C_eq_natCast 5]
  have ok (l : ℕ) [Fact l.Prime] (non : delta (1,(5:ZMod l))≠0) : SmoothAt F l:=by
    rw [SmoothAt,red];refine ⟨?_,separable non⟩;unfold poly;compute_degree <;> norm_num
  have smp : delta (1,(5:ZMod 269))≠0:=by decide +kernel
  have smq : delta (1,(5:ZMod 509))≠0:=by decide +kernel
  have e:=(spectrum (by decide : Odd 269) (by decide : Odd 509) (by decide) (by decide) (by decide)
    (F:=F) (by dsimp [F];compute_degree) (ok _ smp) (ok _ smq) s (last:=cutoff _) le_rfl).1
  change window F _ _ _=_
  rw [e,localPart,localPart,red,red]
  change (if own 134 (1,(5:ZMod 269))=0 then 269 else 1)*(if own 254 (1,(5:ZMod 509))=0 then 509 else 1)=269
  rw [coefficients.1,coefficients.2,if_pos rfl,if_neg (by decide)]

end PrimeFactors.CubicHasseRandomCurvesControl
