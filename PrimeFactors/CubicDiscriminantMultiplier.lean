import PrimeFactors.CubicDiscriminantGate
import PrimeFactors.CubicPowerPermutationProduct

/-! The integral change of discriminant under cubic powering. The signed
Vandermonde multiplier is computable from one companion-matrix power,
including at singular inputs. -/
namespace PrimeFactors.CubicDiscriminantMultiplier

open CubicDiscriminantGate CubicPartnerReadings
open private pairs from PrimeFactors.CubicRootPermutation

/-- Coordinates of X^j in the basis 1, X, X² of the cubic quotient. -/
def coords {R : Type*} [CommRing R] (r s : R) : ℕ→R×R×R
  | 0 => (1,0,0)
  | j+1 => let (a,b,c):=coords r s j
           (c,a-s*c,b+r*c)

theorem matrix_coords (r s : ℤ) (j : ℕ) :
    coords r s j=(((companion r s)^j) 0 0,((companion r s)^j) 1 0,((companion r s)^j) 2 0) := by
  induction j with
  | zero=>simp [coords,Matrix.one_apply]
  | succ j ih=>
    rw [coords,ih,pow_succ']
    simp [companion,Matrix.mul_apply,Fin.sum_univ_succ,sub_eq_add_neg,add_comm]

def weight {R : Type*} [CommRing R] (r s : R) (j : ℕ) : R :=
  let v:=coords r s j
  let c:=v.2.2
  let d:=v.2.1+r*c
  d^3-r*c*d^2+s*c^2*d-c^3

private theorem map_coords {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (r s : R) (j : ℕ) :
    coords (f r) (f s) j=(f (coords r s j).1,f (coords r s j).2.1,f (coords r s j).2.2) := by
  induction j with
  | zero=>simp [coords]
  | succ j ih=>simp only [coords,ih,map_mul,map_add,map_sub]

theorem map_weight {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S) (r s : R) (j : ℕ) :
    f (weight r s j)=weight (f r) (f s) j := by
  simp only [weight,map_coords,map_add,map_sub,map_mul,map_pow]

private theorem eval_root {R : Type*} [CommRing R] {r s x : R}
    (root : x^3=r*x^2-s*x+1) (j : ℕ) :
    x^j=(coords r s j).1+(coords r s j).2.1*x+(coords r s j).2.2*x^2 := by
  induction j with
  | zero=>simp [coords]
  | succ j ih=>
    rw [pow_succ,ih,coords]
    dsimp only
    linear_combination (coords r s j).2.2*root

/-- This identity retains the sign of the alternating product. -/
theorem alternant {R : Type*} [CommRing R] {x y z : R} (norm : x*y*z=1) (j : ℕ) :
    (x^j-y^j)*(x^j-z^j)*(y^j-z^j)=
      (x-y)*(x-z)*(y-z)*weight (x+y+z) (x*y+x*z+y*z) j := by
  let r:=x+y+z
  let s:=x*y+x*z+y*z
  let v:=coords r s j
  let b:=v.2.1
  let c:=v.2.2
  let d:=b+r*c
  have root (a : R) (h : a=x ∨ a=y ∨ a=z) : a^3=r*a^2-s*a+1:=by
    rcases h with e|e|e <;> rw [e,←norm] <;> dsimp only [r,s] <;> ring
  have dif (a t : R) (aR : a^3=r*a^2-s*a+1) (tR : t^3=r*t^2-s*t+1) :
      a^j-t^j=(a-t)*(b+c*(a+t)):=by
    rw [eval_root aR j,eval_root tR j]
    dsimp only [b,c,v];ring
  have mult : (b+c*(x+y))*(b+c*(x+z))*(b+c*(y+z))=weight r s j := by
    change _=d^3-r*c*d^2+s*c^2*d-c^3
    calc _=d^3-r*c*d^2+s*c^2*d-(x*y*z)*c^3:=by dsimp only [r,s,d];ring
         _=_:=by rw [norm,one_mul]
  have hx:=root x (Or.inl rfl)
  have hy:=root y (Or.inr (Or.inl rfl))
  have hz:=root z (Or.inr (Or.inr rfl))
  change _=(x-y)*(x-z)*(y-z)*weight r s j
  rw [dif x y hx hy,dif x z hx hz,dif y z hy hz,←mult]
  ring

private theorem root_disc {R : Type*} [CommRing R] {x y z : R} (norm : x*y*z=1) :
    disc (x+y+z) (x*y+x*z+y*z)=((x-y)*(x-z)*(y-z))^2 := by
  let a:=x+y+z
  let b:=x*y+x*z+y*z
  let c:=x*y*z
  have h : a^2*b^2-4*b^3-4*a^3*c-27*c^2+18*a*b*c=((x-y)*(x-z)*(y-z))^2:=by
    dsimp only [a,b,c];ring
  change c=1 at norm
  simpa only [disc,norm,mul_one,one_pow,a,b] using h

/-- Universal integer identity, hence also valid modulo every composite. -/
theorem discriminant (r s : ℤ) (j : ℕ) :
    disc (moment r s j) (moment s r j)=disc r s*(weight r s j)^2 := by
  let K:=AlgebraicClosure ℚ
  let f:=algebraMap ℚ K
  let P : Cubic ℚ:=⟨1,-(r:ℚ),s,-1⟩
  have nz : P.a≠0:=one_ne_zero
  obtain ⟨x,y,z,eq⟩:=(Cubic.splits_iff_roots_eq_three (P:=P) (φ:=f) nz).mp (IsAlgClosed.splits_codomain _)
  have A:=(Cubic.b_eq_three_roots nz eq).symm
  have B:=(Cubic.c_eq_three_roots nz eq).symm
  have C:=(Cubic.d_eq_three_roots nz eq).symm
  simp only [P,map_intCast,map_neg,map_one,one_mul,neg_inj] at A B C
  have n : x*y*z=1:=neg_inj.mp C
  have tr : (r:K)=x+y+z:=neg_inj.mp A.symm
  have pair : (s:K)=x*y+x*z+y*z:=B.symm
  have tr1:=from_roots x y z r s tr pair n j
  have tr2:=CubicPartnerExamples.inverse_moment x y z r s tr pair n j
  have norm : x^j*y^j*z^j=1:=by rw [←mul_pow,←mul_pow,n,one_pow]
  have cv:=pairs norm
  simp only [inv_pow] at tr2
  have trPair:=tr2.trans cv
  apply (Int.cast_injective (α:=K))
  change (Int.castRingHom K) _=(Int.castRingHom K) _
  simp only [disc,map_add,map_sub,map_mul,map_pow,map_ofNat,map_weight,Int.coe_castRingHom]
  change disc _ _=disc _ _ * _
  rw [tr1,trPair,tr,pair,root_disc n,root_disc norm,alternant n]
  ring

end PrimeFactors.CubicDiscriminantMultiplier
