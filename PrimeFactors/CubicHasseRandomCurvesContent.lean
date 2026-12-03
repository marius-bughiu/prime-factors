import PrimeFactors.CubicHasseRandomCurvesPopulation
import PrimeFactors.CubicHasseContent

/-! The two-prime sample event is exactly proper bounded content on the
existing balanced translation window. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurvesContent
open Polynomial CubicHasseRandomCurves CubicHasseRandomCurvesPopulation
open CubicHasseContent CubicHasseSeparation CubicCoefficientSampling
open scoped Classical Polynomial
open private left_cast from PrimeFactors.CubicCoefficientSampling
variable {K : Type*} [Field K]

theorem separable {r : Row K} (good : delta r≠0) : (poly r).Separable := by
  let a:=C r.1
  let b:=C r.2
  have c3 : C (3:K)=(3:K[X]):=C_eq_natCast 3
  have c4 : C (4:K)=(4:K[X]):=C_eq_natCast 4
  have c27 : C (27:K)=(27:K[X]):=C_eq_natCast 27
  have der : derivative (poly r)=3*X^2+a:=by simp [poly,a,derivative_pow,c3]
  have bez : (27*b-18*a*X)*poly r + (6*a*X^2-9*b*X+4*a^2)*derivative (poly r)=C (delta r):=by
    rw [der];simp [a,b,delta,poly,c4,c27];ring
  refine ⟨C (delta r)⁻¹*(27*b-18*a*X),C (delta r)⁻¹*(6*a*X^2-9*b*X+4*a^2),?_⟩
  calc _ = C (delta r)⁻¹*((27*b-18*a*X)*poly r + (6*a*X^2-9*b*X+4*a^2)*derivative (poly r)):=by ring
       _ = 1:=by rw [bez,←map_mul,inv_mul_cancel₀ good,map_one]

private theorem smooth (u : Row K) (z : delta u≠0) :
    (poly u).natDegree=3 ∧ (poly u).Separable:=by
  refine ⟨?_,separable z⟩
  unfold poly;compute_degree <;> norm_num

def integerModel {n : ℕ} [NeZero n] (r : Row (ZMod n)) : ℤ[X] :=
  X^3+C (r.1.val:ℤ)*X+C (r.2.val:ℤ)

private theorem right_cast {p q : ℕ} [NeZero (p*q)] (co : p.Coprime q) (u : Row (ZMod (p*q))) :
    (rowCRT co u).2=((u.1.val:ZMod q),(u.2.val:ZMod q)) := by
  let e:=ZMod.chineseRemainder co
  have red (z : ZMod (p*q)) : (e z).2=(z.val:ZMod q):=by
    have a:=congrArg Prod.snd (map_natCast e z.val)
    rwa [ZMod.natCast_zmod_val] at a
  exact Prod.ext (red _) (red _)

theorem proper_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lp : 3<p) (lq : 3<q) (diff : p≠q)
    (pq : p<2*q) (qp : q<2*p) (r : Row (ZMod (p*q))) (s : ℤ) {last : ℕ}
    (long : cutoff (p*q)≤last) :
    let co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr diff
    r∈population co → (r∈separates co ↔
      window (integerModel r) (p*q) s last=p ∨ window (integerModel r) (p*q) s last=q) := by
  dsimp only
  let co:=(Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr diff
  intro sm
  obtain ⟨left,right⟩:=(mem_population co lp lq r).mp sm
  have l : reduction (integerModel r) p=poly (rowCRT co r).1:=by simp only [integerModel,reduction,poly,left_cast,map_C,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
  have t : reduction (integerModel r) q=poly (rowCRT co r).2:=by simp only [integerModel,reduction,poly,right_cast,map_C,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,map_X,Int.coe_castRingHom,Int.cast_natCast]
  have deg : (integerModel r).natDegree≤3:=by unfold integerModel;compute_degree
  have op:=(Fact.out : p.Prime).odd_of_ne_two (by omega)
  have oq:=(Fact.out : q.Prime).odd_of_ne_two (by omega)
  have w:=(spectrum op oq diff pq qp deg
    (show SmoothAt (integerModel r) p by rw [SmoothAt,l];exact smooth _ left)
    (show SmoothAt (integerModel r) q by rw [SmoothAt,t];exact smooth _ right) s long).1
  rw [mem_separates co lp lq sm,w]
  obtain ⟨i,ei⟩:=op;obtain ⟨j,ej⟩:=oq
  have P : p-1=2*i:=by omega
  have Q : q-1=2*j:=by omega
  have neither : p*q≠p ∧ p*q≠q:=by constructor <;> nlinarith
  simp only [localPart,l,t,P,Q,show 2*i/2=i by omega,show 2*j/2=j by omega,own]
  split_ifs <;> simp_all

end PrimeFactors.CubicHasseRandomCurvesContent
