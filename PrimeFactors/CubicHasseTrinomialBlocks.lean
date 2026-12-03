import PrimeFactors.CubicHasseTrinomial

/-! Exact solution space of the central trinomial differential recurrence
in a prime field. A singular division loses an entire scalar initial value. -/
noncomputable section
namespace PrimeFactors.CubicHasseTrinomialBlocks
open CubicHasseTrinomial
variable {p : ℕ} [Fact p.Prime]

def Follows (u : ℕ→ZMod p) :=
  ∀n : ℕ,((n:ZMod p)+1)*u (n+1)=3*(2*n+1)*u n+3*n*u (n-1)

def seeded (c : ℕ→ZMod p) (n : ℕ) := c (n/p)*T (ZMod p) (n%p)

theorem at_site (c : ℕ→ZMod p) (m j : ℕ) (small : j<p) :
    seeded c (j+p*m)=c m*T (ZMod p) j := by
  simp [seeded,Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos,Nat.div_eq_of_lt small,
    Nat.mod_eq_of_lt small]

private theorem cast_site (m j : ℕ) : ((j+p*m : ℕ):ZMod p)=j:=by
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]

/-- Every independent choice of the block multipliers satisfies the recurrence,
including its equations immediately on either side of each multiple of p. -/
theorem freely (c : ℕ→ZMod p) : Follows (seeded c) := by
  have two:=(Fact.out : p.Prime).two_le
  intro n
  let j:=n%p;let m:=n/p
  have jl:j<p:=Nat.mod_lt _ (Fact.out : p.Prime).pos
  have N:n=j+p*m:=(Nat.mod_add_div ..).symm
  have right : n+1=j+1+p*m:=by omega
  have raw:=recurrence (R:=ZMod p) j
  rw [N,cast_site,at_site c m j jl]
  by_cases first:j=0
  · have one:j+1<p:=by omega
    rw [←N,right,at_site c m (j+1) one,first]
    simp [initial.1,initial.2,mul_comm]
  have back : j+p*m-1=j-1+p*m:=by omega
  rw [back,at_site c m _ (by omega)]
  by_cases last:j+1=p
  · have z : (j:ZMod p)+1=0:=by
      rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,last,ZMod.natCast_self]
    rw [z,zero_mul] at raw ⊢
    linear_combination c m*raw
  · rw [←N,right,at_site c m (j+1) (by omega)]
    linear_combination c m*raw

/-- All solutions have this form. At a nonzero step inside a block the
coefficient of the next unknown is invertible. -/
theorem determined {u : ℕ→ZMod p} (rec : Follows u) (m j : ℕ) (small : j<p) :
    u (j+p*m)=u (p*m)*T (ZMod p) j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero=>simp [initial.1]
    | succ k=>
      have raw:=rec (k+p*m)
      rw [cast_site] at raw
      have newIndex : k+p*m+1=k+1+p*m:=by omega
      rw [newIndex,ih k (by omega) (by omega)] at raw
      have nz : ((k:ZMod p)+1)≠0:=by
        rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add,ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
        exact fun d=>Nat.not_le_of_lt small (Nat.le_of_dvd (by omega) d)
      apply mul_left_cancel₀ nz
      change ((k:ZMod p)+1)*u (k+1+p*m)=_
      by_cases zero:k=0
      · subst k;simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,mul_one,one_mul,
          Nat.zero_add,initial.1,initial.2] at raw ⊢
        linear_combination raw
      have back : k+p*m-1=k-1+p*m:=by omega
      rw [back,ih (k-1) (by omega) (by omega)] at raw
      linear_combination raw - u (p*m)*recurrence (R:=ZMod p) k

/-- This is an exact parametrization, with no restriction on the seeds. -/
theorem classification (u : ℕ→ZMod p) :
    Follows u ↔ u=seeded (fun m=>u (p*m)) := by
  constructor
  · intro rec;funext n
    obtain ⟨j,m,jl,eq⟩ : ∃j m,j<p ∧ n=j+p*m:=
      ⟨n%p,n/p,Nat.mod_lt _ (Fact.out : p.Prime).pos,(Nat.mod_add_div ..).symm⟩
    rw [eq,at_site _ m j jl,determined rec m j jl]
  · intro eq
    simpa only [←eq] using freely (fun m=>u (p*m))

/-- The entire earlier prefix, including all complete previous blocks, leaves
each field element possible at any site with a nonzero block template. -/
theorem ambiguity (m j : ℕ) (small : j<p) (visible : T (ZMod p) j≠0) (target : ZMod p) :
    ∃u : ℕ→ZMod p,Follows u ∧ (∀i<p*m,u i=T (ZMod p) i) ∧ u (j+p*m)=target := by
  let c (a : ℕ) := if a=m then target/T (ZMod p) j else T (ZMod p) (p*a)
  refine ⟨seeded c,freely c,?_,?_⟩
  · intro i lt
    have mp:i/p<m:=(Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr (by simpa [Nat.mul_comm] using lt)
    have old:=congrFun ((classification (T (ZMod p))).mp (recurrence (R:=ZMod p))) i
    simpa only [seeded,c,if_neg mp.ne] using old.symm
  · rw [at_site _ m j small];simp [c,visible]

end PrimeFactors.CubicHasseTrinomialBlocks
