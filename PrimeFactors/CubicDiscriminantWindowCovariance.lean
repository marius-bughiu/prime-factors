import PrimeFactors.CubicDiscriminantWindow
import Mathlib.Algebra.BigOperators.Expect

/-! Exact two-site correlations at arbitrary translations, including the
exceptional lags where the translated affine branches overlap. -/
namespace PrimeFactors.CubicDiscriminantWindowCovariance

open Finset CubicDiscriminantGate CubicDiscriminantWindow CubicDiscriminantWindowCounts
open scoped Classical BigOperators
open private local_zero axis coordinates castCRT from PrimeFactors.CubicDiscriminantWindow
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def classes (p j : ℕ) : Finset (ZMod p) := {((4*j:ℕ):ZMod p),((4*j+27:ℕ):ZMod p)}

noncomputable def avoid (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (S : Finset ℕ) :=
  univ.filter fun t : ZMod (p*q)=>∀j∈S,jacobiSym (disc 3 ((t.val:ℤ)+j)) (p*q)≠0

private theorem as_classes (op : p≠2) (t : ZMod p) (j : ℕ) :
    disc 3 (t+j)=0 ↔ axis op t∈classes p j := by
  let i:Fin (j+1):=⟨j,Nat.lt_succ_self _⟩
  rw [show (j:ZMod p)=(i.val:ZMod p) from rfl,local_zero op t i]
  simp only [classes,mem_insert,mem_singleton,Bool.exists_bool,localCode,offset,
    Bool.false_eq_true,if_false,if_true,Nat.add_zero,i]
  exact or_congr eq_comm eq_comm

/-- Applicable to an arbitrary finite set of actual coefficient positions.
After fixing that set, no randomness assumption beyond a uniform shift is used. -/
theorem arbitrary (co : p.Coprime q) (op : p≠2) (oq : q≠2) (S : Finset ℕ) :
    (avoid p q S).card=(p-(S.biUnion (classes p)).card)*(q-(S.biUnion (classes q)).card) := by
  let e:=coordinates co op oq
  have E : (avoid p q S).map e.toEmbedding=(S.biUnion (classes p))ᶜ×ˢ(S.biUnion (classes q))ᶜ := by
    ext z
    obtain ⟨t,rfl⟩:=e.surjective z
    rw [mem_map_equiv,e.symm_apply_apply]
    have norm : e t=(axis op (t.val:ZMod p),axis oq (t.val:ZMod q)):=by
      change (axis op (ZMod.chineseRemainder co t).1,axis oq (ZMod.chineseRemainder co t).2)=_
      rw [castCRT]
    rw [norm]
    have test (j : ℕ) : jacobiSym (disc 3 ((t.val:ℤ)+j)) (p*q)≠0 ↔
        axis op (t.val:ZMod p)∉classes p j ∧ axis oq (t.val:ZMod q)∉classes q j := by
      change ¬(_=0) ↔ _
      rw [CubicDiscriminantPopulation.symbol_zero]
      simp only [regular_iff,not_not,Int.cast_ofNat,Int.cast_add,Int.cast_natCast,as_classes op,
        as_classes oq,not_or]
    simp only [avoid,mem_filter,mem_univ,true_and,mem_product,mem_compl,mem_biUnion,not_exists,not_and,test]
    exact ⟨fun h=>⟨fun j hj=>(h j hj).1,fun j hj=>(h j hj).2⟩,fun h j hj=>⟨h.1 j hj,h.2 j hj⟩⟩
  simpa only [card_map,card_product,card_compl,ZMod.card] using congrArg card E

def localSize (p d : ℕ) := if (4*d)%p=0 then 2 else
  if (4*d)%p=27%p ∨ (4*d+27)%p=0 then 3 else 4

private theorem twentySeven {p : ℕ} [Fact p.Prime] (two : p≠2) (three : p≠3) :
    (27:ZMod p)≠0 ∧ (27:ZMod p)≠ -27 := by
  have a : (3:ZMod p)≠0:=by
    intro h;exact three ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
      ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp h))
  have b : (27:ZMod p)≠0:=by rw [show (27:ZMod p)=3^3 by norm_num];exact pow_ne_zero _ a
  exact ⟨b,fun h=>mul_ne_zero (two_ne two) b (by linear_combination h)⟩

private theorem four_card {K : Type*} [Field K] [DecidableEq K] (a b : K) (an : a≠0) (opp : a≠ -a) :
    ({0,a,b,b+a}:Finset K).card=if b=0 then 2 else if b=a ∨ b+a=0 then 3 else 4 := by
  by_cases zero:b=0
  · subst b;simp [an,an.symm]
  by_cases same:b=a
  · subst b;have ne : a+a≠0:=fun h=>opp (eq_neg_of_add_eq_zero_left h)
    have n : a≠a+a:=by intro h;exact an (by linear_combination -h)
    simp [an,an.symm,ne,ne.symm,n]
  by_cases neg:b+a=0
  · simp [zero,Ne.symm zero,same,Ne.symm same,neg,an,an.symm,insert_comm (b:=b) (a:=0)]
  have first : a≠b+a:=fun h=>zero (by linear_combination -h)
  have last : b≠b+a:=fun h=>an (by linear_combination -h)
  simp [zero,Ne.symm zero,same,Ne.symm same,neg,Ne.symm neg,an,an.symm,first,last]

theorem lag_size (op : p≠2) (np : p≠3) (d : ℕ) :
    (({0,d}:Finset ℕ).biUnion (classes p)).card=localSize p d := by
  let z:ZMod p:=(4*d:ℕ)
  have shape : ({0,d}:Finset ℕ).biUnion (classes p)={0,27,z,z+27}:=by ext a;simp [classes,z,or_assoc];tauto
  obtain ⟨nz,opp⟩:=twentySeven op np
  have zero : z=0 ↔ (4*d)%p=0:=by
    simpa only [Nat.zero_mod,Nat.cast_zero] using ZMod.natCast_eq_natCast_iff' (4*d) 0 p
  have same : z=27 ↔ (4*d)%p=27%p:=by simpa only [Nat.cast_ofNat] using ZMod.natCast_eq_natCast_iff' (4*d) 27 p
  have minus : z+27=0 ↔ (4*d+27)%p=0:=by
    simpa only [Nat.zero_mod,Nat.cast_add,Nat.cast_ofNat,Nat.cast_zero,z] using
      ZMod.natCast_eq_natCast_iff' (4*d+27) 0 p
  rw [shape,four_card _ _ nz opp]
  simp only [zero,same,minus,localSize]

/-- Joint probability that both sites miss, before division by pq. The
covariance of zero marks equals this probability minus the squared single-site
miss probability, since complementing both binary variables preserves covariance. -/
theorem lag (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (d : ℕ) :
    (avoid p q {0,d}).card=(p-localSize p d)*(q-localSize q d) := by
  rw [arbitrary co op oq,lag_size op np,lag_size oq nq]

private theorem single (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (j : ℕ) :
    (avoid p q {j}).card=(p-2)*(q-2) := by
  have two {v:ℕ} [Fact v.Prime] (o:v≠2) (n:v≠3) : (classes v j).card=2:=by
    obtain ⟨nz,_⟩:=twentySeven o n
    have ne : ((4*j:ℕ):ZMod v)≠((4*j+27:ℕ):ZMod v):=by
      rw [Nat.cast_add];intro h;exact nz (by linear_combination -h)
    exact Finset.card_pair ne
  rw [arbitrary co op oq]
  simp only [singleton_biUnion,two op np,two oq nq]

/-- Indicator for an entirely regular pattern. A singleton is the complement of
the mark for a Jacobi zero. -/
noncomputable def regularFlag (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (S : Finset ℕ)
    (t : ZMod (p*q)) : ℚ := if t∈avoid p q S then 1 else 0

private theorem expected (S : Finset ℕ) :
    (𝔼 t : ZMod (p*q),regularFlag p q S t)=((avoid p q S).card:ℚ)/((p:ℚ)*q) := by
  rw [Fintype.expect_eq_sum_div_card,ZMod.card,Nat.cast_mul]
  simp [regularFlag]

/-- Exact centered covariance for the actual zero marks at any lag. The first
factor in each product is the zero indicator minus its single-site mean. -/
private theorem centeredPair (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (i j : ℕ) :
    let M:=((p-2)*(q-2):ℕ)/((p:ℚ)*q)
    (𝔼 t : ZMod (p*q),(1-regularFlag p q {i} t-(1-M))*(1-regularFlag p q {j} t-(1-M)))=
      ((avoid p q {i,j}).card:ℚ)/((p:ℚ)*q)-M^2 := by
  dsimp only
  let M:ℚ:=((p-2)*(q-2):ℕ)/((p:ℚ)*q)
  have both (t : ZMod (p*q)) : regularFlag p q {i} t * regularFlag p q {j} t =
      regularFlag p q {i,j} t := by
    simp only [regularFlag,avoid,mem_filter,mem_univ,true_and,forall_mem_insert,mem_singleton,forall_eq]
    split_ifs <;> simp_all
  have expand (t : ZMod (p*q)) :
      (1-regularFlag p q {i} t-(1-M))*(1-regularFlag p q {j} t-(1-M))=
      regularFlag p q {i,j} t-M*regularFlag p q {i} t-M*regularFlag p q {j} t+M^2:=by
    rw [←both];ring
  change (𝔼 t : ZMod (p*q), (1-_- (1-M))*(1-_- (1-M)))= _-M^2
  simp only [expand,Finset.expect_add_distrib,Finset.expect_sub_distrib,←Finset.mul_expect,
    Fintype.expect_const,expected,single co op np oq nq]
  dsimp only [M];ring

theorem centered (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (d : ℕ) :
    let M:=((p-2)*(q-2):ℕ)/((p:ℚ)*q)
    (𝔼 t : ZMod (p*q),(1-regularFlag p q {0} t-(1-M))*(1-regularFlag p q {d} t-(1-M)))=
      ((p-localSize p d)*(q-localSize q d):ℕ)/((p:ℚ)*q)-M^2 := by
  simpa only [lag co op np oq nq] using centeredPair co op np oq nq 0 d

private theorem shifted_size (op : p≠2) (np : p≠3) (i j : ℕ) (order : i≤j) :
    (({i,j}:Finset ℕ).biUnion (classes p)).card=localSize p (j-i) := by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le order
  let e:=Equiv.addLeft ((4*i:ℕ):ZMod p)
  have E : (({0,d}:Finset ℕ).biUnion (classes p)).map e.toEmbedding=
      ({i,i+d}:Finset ℕ).biUnion (classes p) := by
    simp [classes,e,map_union,mul_add,add_assoc,add_comm,add_left_comm]
  rw [←E,card_map,lag_size op np]
  simp

/-- Single-site mean and all-width centered second moment, using an ordered
sum over the H² pairs of positions (repeated lags have the same term). -/
theorem all_widths (co : p.Coprime q) (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (H : ℕ) :
    let M:=((p-2)*(q-2):ℕ)/((p:ℚ)*q)
    (𝔼 t : ZMod (p*q),((window p q H t).card:ℚ))=H*(1-M) ∧
    (𝔼 t : ZMod (p*q),(((window p q H t).card:ℚ)-H*(1-M))^2)=
      ∑i : Fin H,∑j : Fin H, (((p-localSize p (Nat.dist i.val j.val))*
        (q-localSize q (Nat.dist i.val j.val)):ℕ)/((p:ℚ)*q)-M^2) := by
  dsimp only
  let M:ℚ:=((p-2)*(q-2):ℕ)/((p:ℚ)*q)
  let A (i : Fin H) (t : ZMod (p*q)) := 1-regularFlag p q {i.val} t
  have count (t : ZMod (p*q)) : ((window p q H t).card:ℚ)=∑i,A i t := by
    rw [window,card_filter,Nat.cast_sum]
    apply sum_congr rfl;intro i _
    simp only [A,regularFlag,avoid,mem_filter,mem_univ,true_and,mem_singleton,forall_eq]
    split_ifs <;> simp_all
  have C (t : ZMod (p*q)) : ((window p q H t).card:ℚ)-H*(1-M)=∑i,(A i t-(1-M)):= by
    conv_rhs => rw [sum_sub_distrib]
    simp only [count,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have delta (i j : ℕ) (p : ℕ) [Fact p.Prime] (op:p≠2) (np:p≠3) :
      (({i,j}:Finset ℕ).biUnion (classes p)).card=localSize p (Nat.dist i j):=by
    rcases le_total i j with le|le
    · rw [shifted_size op np i j le,Nat.dist_eq_sub_of_le le]
    · rw [Finset.pair_comm i j,shifted_size op np j i le,Nat.dist_eq_sub_of_le_right le]
  constructor
  · simp_rw [count,Finset.expect_sum_comm]
    simp [A,Finset.expect_sub_distrib,Fintype.expect_const,expected,single co op np oq nq,M];ring
  · change (𝔼 t : ZMod (p*q),(((window p q H t).card:ℚ)-H*(1-M))^2)=_
    simp_rw [C,pow_two,Finset.sum_mul_sum,Finset.expect_sum_comm]
    apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
    simpa only [A,arbitrary co op oq,delta _ _ p op np,delta _ _ q oq nq,M,pow_two] using
      centeredPair co op np oq nq i.val j.val

end PrimeFactors.CubicDiscriminantWindowCovariance
