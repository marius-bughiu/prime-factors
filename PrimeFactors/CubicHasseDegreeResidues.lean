import PrimeFactors.CubicHasseDegreeDecoder

/-! A supplied residue of the last nonzero difference places the inert
prime in a set of at most five classes at each prime modulus. -/
noncomputable section
namespace PrimeFactors.CubicHasseDegreeResidues
open Polynomial CubicHasseDegreeDecoder Finset
open scoped Polynomial Classical
variable {K : Type*} [Field K]

def selector (n d : K) : K[X] :=
  (X-C (2*d+1))*(X^2+C d*X-C n)*(X^2+C (d+1)*X-C (2*n))

private theorem degree (n d : K) : (selector n d).natDegree=5 := by
  have deg (a b : K) : (X^2+C a*X-C b).natDegree=2 := by compute_degree <;> norm_num
  have nz (a b : K) : X^2+C a*X-C b≠0 := by intro z;have e:=deg a b;rw [z,natDegree_zero] at e;omega
  have lin := X_sub_C_ne_zero (2*d+1)
  rw [selector,natDegree_mul (mul_ne_zero lin (nz _ _)) (nz _ _),natDegree_mul lin (nz _ _),natDegree_X_sub_C,deg,deg]

def possible (l : ℕ) [Fact l.Prime] (n d : ZMod l) := univ.filter (fun x=>(selector n d).eval x=0)

theorem cap {l : ℕ} [Fact l.Prime] (n d : ZMod l) : (possible l n d).card≤5 := by
  have nz : selector n d≠0:=by intro z;have e:=degree n d;rw [z,natDegree_zero] at e;omega
  apply (card_le_degree_of_subset_roots (p:=selector n d) ?_).trans (degree n d).le
  intro x hx;exact (mem_roots nz).mpr (mem_filter.mp hx).2

theorem contains {l p q a : ℕ} [Fact l.Prime] (hp : p=6*a+5) (split : q%6=1) (band : p<2*q) :
    (p:ZMod l)∈possible l (p*q:ℕ) (order p q) := by
  let d:=order p q
  have form:=alternatives hp split band
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [selector,eval_mul,eval_sub,eval_X,eval_C,eval_add,eval_pow,Nat.cast_mul]
  change ((p:ZMod l)-(2*(d:ZMod l)+1))*(_-(_ : ZMod l))*(_-(_ : ZMod l))=0
  rcases form with eq|eq|eq
  · have e : (p:ZMod l)=2*(d:ZMod l)+1:=by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ=>(z:ZMod l)) eq
    rw [e,sub_self,zero_mul,zero_mul]
  · have e : (q:ZMod l)=(p:ZMod l)+d:=by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ=>(z:ZMod l)) eq
    dsimp only [d] at e ⊢;rw [e];ring
  · have e : 2*(q:ZMod l)=(p:ZMod l)+(d+1):=by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun z : ℕ=>(z:ZMod l)) eq
    have z : ((p:ZMod l)^2+((d:ZMod l)+1)*p-2*(p*q))=0:=by linear_combination -(p:ZMod l)*e
    exact mul_eq_zero_of_right _ z

end PrimeFactors.CubicHasseDegreeResidues
