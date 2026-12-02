import PrimeFactors.JacobiChordSampleCost
import PrimeFactors.DivisorAliasGcdMean

/-! # Exact and optimal single-residue estimates of missing chord mass

The admissible class comprises unbiased estimates that return zero on units.
A public gcd computes the nonunit indicator and the equality-case weight.
For arbitrary statistics that use other information the lower bound does not
apply. -/

namespace PrimeFactors.JacobiChordSingleDraw

open Finset JacobiChordQuadrature CircleMarkStoppingPrecision
open scoped BigOperators
open private PrimeFactors.DivisorAliasGcdMean.local_gcd from PrimeFactors.DivisorAliasGcdMean

abbrev Draw (N : ℕ) := ↥(Ioc 0 (N-1))

private theorem inhabited {p q : ℕ} (pp : p.Prime) (qp : q.Prime) : Nonempty (Draw (p*q)) := by
  have big:=pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos)
  exact ⟨⟨1,mem_Ioc.mpr ⟨by decide,by omega⟩⟩⟩

private theorem multiples {p q : ℕ} (pp : 0<p) (qp : 0<q) :
    ((Ioc 0 (p*q-1)).filter (p∣·)).card=q-1 := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have low : (q-1)*p≤p*q-1:=by
    obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero qp.ne'
    rw [Nat.mul_succ,Nat.succ_sub_one,Nat.mul_comm a p]; omega
  have high : p*q-1<p*(q-1+1):=by
    rw [Nat.sub_add_cancel qp]
    exact Nat.sub_one_lt (Nat.mul_pos pp qp).ne'
  exact (Nat.le_div_iff_mul_le pp).mpr low |>.antisymm' (by rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pp]; simpa [Nat.mul_comm] using high)

private theorem local_values {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (F : ℕ→ℚ) (zero : F 1=0) {x : ℕ} (hx : x∈Ioc 0 (p*q-1)) :
    F (x.gcd (p*q))=(if p∣x then F p else 0)+(if q∣x then F q else 0) := by
  have co:=(Nat.coprime_primes pp qp).mpr ne
  have size:=mem_Ioc.mp hx
  have np:=Nat.mul_pos pp.pos qp.pos
  have no (a : p∣x) (b : q∣x) : False:=by
    have :=Nat.le_of_dvd size.1 (co.mul_dvd_of_dvd_of_dvd a b); omega
  rw [co.gcd_mul,PrimeFactors.DivisorAliasGcdMean.local_gcd pp,PrimeFactors.DivisorAliasGcdMean.local_gcd qp]
  by_cases a : p∣x <;> by_cases b : q∣x <;> simp [a,b,zero]
  exact (no a b).elim

theorem gcd_quadrature {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (F : ℕ→ℚ) (zero : F 1=0) :
    (𝔼 x : Draw (p*q),F (x.val.gcd (p*q)))=
      (((q:ℚ)-1)*F p+((p:ℚ)-1)*F q)/((p:ℚ)*q-1) := by
  have np:=Nat.mul_pos pp.pos qp.pos
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,Nat.card_Ioc,Nat.sub_zero,
    Nat.cast_sub np,Nat.cast_one,Nat.cast_mul]
  congr 1
  change (∑i∈(Ioc 0 (p*q-1)).attach,F (i.val.gcd (p*q)))=_
  rw [sum_attach _ (fun x : ℕ=>F (x.gcd (p*q)))]
  rw [sum_congr rfl (fun x hx=>local_values pp qp ne F zero hx),sum_add_distrib,←sum_filter,←sum_filter]
  rw [sum_const,sum_const,multiples pp.pos qp.pos,show ((Ioc 0 (p*q-1)).filter (q∣·)).card=p-1 by
    rw [Nat.mul_comm]; exact multiples qp.pos pp.pos]
  simp [nsmul_eq_mul,Nat.cast_sub pp.pos,Nat.cast_sub qp.pos]

noncomputable def rate (p q : ℕ) : ℚ := ((p:ℚ)+q-2)/((p:ℚ)*q-1)

noncomputable def upperWeight (N r : ℕ) : ℚ := ((r:ℚ)+1)/((N:ℚ)+1)

noncomputable def folded (N g : ℕ) : ℚ := if g=1 then 0 else upperWeight N (N/g)

noncomputable def optimalWeight (N g : ℕ) : ℚ := if g=1 then 0 else defect g (N/g)/rate g (N/g)

private theorem symmetric (p q : ℕ) : defect p q=defect q p ∧ rate p q=rate q p := by
  simp only [defect,rate,mul_comm (p:ℚ),add_comm ((p:ℚ)^2),add_comm (p:ℚ),and_self]

private theorem positions {p q : ℕ} (pp : p.Prime) (qp : q.Prime) :
    0<rate p q ∧ 0<defect p q ∧ 0<((p:ℚ)*q-1) := by
  have a : (1:ℚ)<p:=by exact_mod_cast pp.one_lt
  have b : (1:ℚ)<q:=by exact_mod_cast qp.one_lt
  have e:=one_lt_mul_of_lt_of_le a b.le
  exact ⟨div_pos (by linarith) (sub_pos.mpr e),
    div_pos (by linarith only [one_lt_pow₀ a (by decide : 2≠0),one_lt_pow₀ b (by decide : 2≠0)])
      (sub_pos.mpr (one_lt_pow₀ e (by decide : 2≠0))),sub_pos.mpr e⟩

theorem folded_mean {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (𝔼 x : Draw (p*q),folded (p*q) (x.val.gcd (p*q)))=defect p q := by
  rw [gcd_quadrature pp qp ne _ (by simp [folded])]
  simp only [folded,if_neg pp.ne_one,if_neg qp.ne_one,Nat.mul_div_cancel_left _ pp.pos,
    Nat.mul_div_cancel _ qp.pos,upperWeight,Nat.cast_mul,defect]
  have den:=(positions pp qp).2.2
  have mid : (p:ℚ)*q+1≠0:=by positivity
  have fact : ((p:ℚ)*q)^2-1=((p:ℚ)*q-1)*((p:ℚ)*q+1):=by ring
  rw [fact]
  field_simp [den.ne',mid]; ring

private noncomputable def binary (g : ℕ) : ℚ := if g=1 then 0 else 1

private theorem indicator_mean {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (𝔼 x : Draw (p*q),binary (x.val.gcd (p*q)))=rate p q := by
  rw [gcd_quadrature pp qp ne _ (by simp [binary]),rate]
  simp [binary,pp.ne_one,qp.ne_one]; ring

private theorem best_loc {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (x : Draw (p*q)) :
    optimalWeight (p*q) (x.val.gcd (p*q))=(defect p q/rate p q)*binary (x.val.gcd (p*q)) := by
  have v:=local_values pp qp ne (optimalWeight (p*q)) (by simp [optimalWeight]) x.property
  have flag:=local_values pp qp ne binary (by simp [binary]) x.property
  rw [v,flag]
  simp only [optimalWeight,if_neg pp.ne_one,if_neg qp.ne_one,Nat.mul_div_cancel_left _ pp.pos,
    Nat.mul_div_cancel _ qp.pos,binary,(symmetric q p).1,(symmetric q p).2]
  split_ifs <;> ring

private theorem centered {α : Type*} [Fintype α] [Nonempty α] (F : α→ℚ)
    {d : ℚ} (m : (𝔼 x,F x)=d) {t : ℕ} (tp : 0<t) :
    meanSquare F d t=((𝔼 x,F x^2)-d^2)/t := by
  rw [sample_variance _ m tp]
  congr 1
  have point (x) : (F x-d)^2=F x^2-(2*d)*F x+d^2:=by ring
  simp_rw [point]
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←mul_expect,m]; ring

/-- Among all unbiased one-residue statistics vanishing on units, the displayed
variance lower bound is attained by the public optimalWeight rule. -/
theorem optimal_risk {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (tp : 0<t) :
    let N:=p*q
    let d:=defect p q
    let u:=rate p q
    let best:=fun x : Draw N=>optimalWeight N (x.val.gcd N)
    (𝔼 x,best x)=d ∧ meanSquare best d t=d^2*(1-u)/(u*t) ∧
    ∀F : Draw N→ℚ, (𝔼 x,F x)=d → (∀x,x.val.gcd N=1 → F x=0) →
      d^2*(1-u)/(u*t)≤meanSquare F d t := by
  letI:=inhabited pp qp
  let d:=defect p q
  let u:=rate p q
  let B:=fun x : Draw (p*q)=>binary (x.val.gcd (p*q))
  let C:=d/u
  let best:=fun x : Draw (p*q)=>optimalWeight (p*q) (x.val.gcd (p*q))
  have pos : 0<u:=(positions pp qp).1
  have mass : (𝔼 x,B x)=u:=indicator_mean pp qp ne
  have eq (x) : best x=C*B x:=best_loc pp qp ne x
  have binary_square (x) : B x^2=B x:=by dsimp [B,binary]; split_ifs <;> norm_num
  have mu : (𝔼 x,best x)=d:=by simp_rw [eq]; rw [←mul_expect,mass]; exact div_mul_cancel₀ _ pos.ne'
  have b2 : (𝔼 x,best x^2)=C^2*u:=by simp_rw [eq,mul_pow,binary_square]; rw [←mul_expect,mass]
  have risk : meanSquare best d t=d^2*(1-u)/(u*t):=by
    rw [centered _ mu tp,b2]; dsimp [C]; field_simp [pos.ne',(by exact_mod_cast tp.ne' : (t:ℚ)≠0)]; ring
  refine ⟨mu,risk,?_⟩
  intro F mean vanishes
  change _≤meanSquare F d t
  change (𝔼 x,F x)=d at mean
  have FB (x) : F x*B x=F x:=by
    by_cases one : x.val.gcd (p*q)=1
    · simp [vanishes x one]
    · simp [B,binary,one]
  have point (x) : (F x-best x)^2=F x^2-2*C*F x+best x^2:=by
    rw [eq]; linear_combination -2*C*(FB x)
  have non : 0≤(𝔼 x,(F x-best x)^2):=expect_nonneg (fun _ _=>sq_nonneg _)
  simp_rw [point] at non
  rw [expect_add_distrib,expect_sub_distrib,←mul_expect,mean,b2] at non
  rw [←risk,centered _ mu tp,centered _ mean tp,b2]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have cd : C*u=d:=div_mul_cancel₀ _ pos.ne'
  have comp : C*(C*u)=C*d:=congrArg (C*·) cd
  nlinarith only [non,comp]

open JacobiChordSampleCost (tolerance)

/-- Exact error for the rule that integrates the second coordinate. -/
theorem folded_error {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (tp : 0<t) :
    meanSquare (fun x : Draw (p*q)=>folded (p*q) (x.val.gcd (p*q))) (defect p q) t=
      (((((q:ℚ)-1)*(upperWeight (p*q) q)^2+((p:ℚ)-1)*(upperWeight (p*q) p)^2)/((p:ℚ)*q-1))-
        (defect p q)^2)/t := by
  letI:=inhabited pp qp
  rw [centered _ (folded_mean pp qp ne) tp]
  have sub:=gcd_quadrature pp qp ne (fun g=>(folded (p*q) g)^2) (by simp [folded])
  simp only [folded,if_neg pp.ne_one,if_neg qp.ne_one,Nat.mul_div_cancel_left _ pp.pos,
    Nat.mul_div_cancel _ qp.pos] at sub
  congr 2

/-- Integrating one coordinate improves the pair-flag variance by at least
the factor (N+1)/(q+1) for p<q. This compares the two genuine sample means. -/
theorem folded_saving {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q) (tp : 0<t) :
    meanSquare (fun x : Draw (p*q)=>folded (p*q) (x.val.gcd (p*q))) (defect p q) t ≤
      upperWeight (p*q) q*meanSquare (JacobiChordSampleCost.flag (p*q)) (defect p q) t := by
  let N:=p*q
  let F:=fun x : Draw N=>folded N (x.val.gcd N)
  let A:=upperWeight N q
  let d:=defect p q
  have pos : (0:ℚ)<(N:ℚ)+1:=by positivity
  have maxval : upperWeight N p≤A:=by
    apply div_le_div_of_nonneg_right _ pos.le; exact_mod_cast Nat.add_le_add_right ord.le 1
  have cap : A≤1 := (div_le_one pos).mpr (by exact_mod_cast Nat.add_le_add_right (Nat.le_mul_of_pos_left q pp.pos) 1)
  have non (x : Draw N) : 0≤F x:=by dsimp [F,folded,upperWeight]; split_ifs <;> positivity
  have upper (x : Draw N) : F x≤A:=by
    rw [show F x=folded N (x.val.gcd N) by rfl,local_values pp qp ord.ne (folded (p*q)) (by simp [folded]) x.property]
    simp only [folded,if_neg pp.ne_one,if_neg qp.ne_one,Nat.mul_div_cancel_left _ pp.pos,
      Nat.mul_div_cancel _ qp.pos]
    by_cases a : p∣x.val <;> by_cases b : q∣x.val <;> simp only [a,b,if_true,if_false,zero_add,add_zero]
    · have h:=Nat.le_of_dvd (mem_Ioc.mp x.property).1 (((Nat.coprime_primes pp qp).mpr ord.ne).mul_dvd_of_dvd_of_dvd a b)
      have r:= (mem_Ioc.mp x.property).2
      have npos:=Nat.mul_pos pp.pos qp.pos
      change p*q≤x.val at h; change x.val≤p*q-1 at r; omega
    · exact le_rfl
    · exact maxval
    · dsimp [A,upperWeight]; positivity
  letI:=inhabited pp qp
  have mean : (𝔼 x,F x)=d:=folded_mean pp qp ord.ne
  have sec : (𝔼 x,F x^2)≤A*d:=by
    rw [←mean,mul_expect]
    exact expect_le_expect (fun x _=>by rw [pow_two]; exact mul_le_mul_of_nonneg_right (upper x) (non x))
  rw [centered _ mean tp,JacobiChordSampleCost.iid_error pp qp ord.ne tp,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change (𝔼 x,F x^2)-d^2≤A*(d*(1-d))
  nlinarith only [sec,mul_nonneg (sub_nonneg.mpr cap) (sq_nonneg d)]

/-- With the optimal one-coordinate rule, the numerator/algebraic threshold
for a half-step accuracy target involves only integers. -/
theorem best_criterion {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (tp : 0<t) :
    meanSquare (fun x : Draw (p*q)=>optimalWeight (p*q) (x.val.gcd (p*q))) (defect p q) t<
      (tolerance (p*q) (p+q))^2 ↔
    ((p:ℚ)^2+q^2-2)^2*((p:ℚ)-1)*(q-1)<t*((p:ℚ)+q-2)*(4*((p:ℚ)+q)+8)^2 := by
  rw [(optimal_risk pp qp ne tp).2.1,defect,rate,tolerance]
  push_cast
  let D:=((p:ℚ)*q)^2-1
  let M:=(p:ℚ)^2+q^2-2
  let V:=(p:ℚ)*q-1
  let S:=(p:ℚ)+q
  let W:=4*S+8
  change (M/D)^2*(1-(S-2)/V)/((S-2)/V*t)<(W/D)^2 ↔ _
  have vp : 0<V:=(positions pp qp).2.2
  have dp : 0<D:=by
    dsimp [D]; exact sub_pos.mpr (one_lt_pow₀ (one_lt_mul_of_lt_of_le
      (by exact_mod_cast pp.one_lt) (by exact_mod_cast qp.one_lt.le)) (by decide : 2≠0))
  have sp : 0<S-2:=by
    dsimp [S]; linarith only [show (1:ℚ)<p by exact_mod_cast pp.one_lt,show (1:ℚ)<q by exact_mod_cast qp.one_lt]
  have tr : (0:ℚ)<t:=by exact_mod_cast tp
  have ratio : (M/D)^2*(1-(S-2)/V)/((S-2)/V*t)=
      (M^2*((p:ℚ)-1)*(q-1)/(t*(S-2)))/D^2:=by
    field_simp [dp.ne',vp.ne',sp.ne',tr.ne']; dsimp [V,S]; ring
  rw [ratio,div_pow,div_lt_div_iff_of_pos_right (sq_pos_of_pos dp),div_lt_iff₀ (mul_pos tr sp)]
  rw [mul_comm (W^2)]

/-- All unbiased zero-on-unit sample means inherit the constant-factor
N²/p budget, for the four-unit reading tolerance on p<q≤2p. -/
theorem zero_on_units_budget {p q t : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (lo : 3≤p) (bal : q≤2*p) (tp : 0<t) (F : Draw (p*q)→ℚ)
    (mean : (𝔼 x,F x)=defect p q) (zeros : ∀x,x.val.gcd (p*q)=1 → F x=0)
    (small : meanSquare F (defect p q) t<(tolerance (p*q) (p+q))^2) :
    (p*q-1)^2<216*p*t := by
  have best:=optimal_risk pp qp ord.ne tp
  have chosen:=(best_criterion pp qp ord.ne tp).mp
    (best.2.1.trans_lt ((best.2.2 F mean zeros).trans_lt small))
  let N:ℚ:=(p:ℚ)*q
  have P : (3:ℚ)≤p:=by exact_mod_cast lo
  have Q : (p:ℚ)≤q:=by exact_mod_cast ord.le
  have B : (q:ℚ)≤2*p:=by exact_mod_cast bal
  have pos : 0<N:=by dsimp [N]; exact_mod_cast Nat.mul_pos pp.pos qp.pos
  have a : (2:ℚ)≤p:=by linarith only [P]
  have b : (2:ℚ)≤q:=a.trans Q
  have one : 1≤N:=by dsimp [N]; nlinarith only [mul_le_mul a b (by norm_num) (by positivity)]
  have mark : 2*(N-1)≤(p:ℚ)^2+q^2-2:=by dsimp [N]; nlinarith only [sq_nonneg ((p:ℚ)-q)]
  have lower1:=pow_le_pow_left₀ (by linarith only [one] : 0≤2*(N-1)) mark 2
  have lower2 : 4*N≤9*(((p:ℚ)-1)*(q-1)):=by
    dsimp [N]
    have x : 2*(p:ℚ)≤3*(p-1):=by linarith only [P]
    have y : 2*(q:ℚ)≤3*(q-1):=by linarith only [Q,P]
    nlinarith only [mul_le_mul x y (by positivity) (by linarith only [P])]
  have lower:=mul_le_mul lower1 lower2 (by positivity) (sq_nonneg _)
  have ss : 2*((p:ℚ)+q)^2≤9*N:=by
    dsimp [N]; nlinarith only [mul_nonneg (sub_nonneg.mpr B) (show (0:ℚ)≤2*q-p by linarith)]
  have hi : 3*((p:ℚ)+q+2)≤4*((p:ℚ)+q):=by linarith only [P,Q]
  have cap : (4*((p:ℚ)+q)+8)^2≤128*N:=by
    nlinarith only [ss,pow_le_pow_left₀ (by positivity : 0≤3*((p:ℚ)+q+2)) hi 2]
  have size : (p:ℚ)+q-2≤3*p:=by linarith only [B]
  have upper:=mul_le_mul size cap (sq_nonneg _) (by positivity)
  have scaled:=mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℚ) t)
  have comp : N*(N-1)^2<N*(216*p*t):=by nlinarith only [lower,chosen,scaled]
  have out := lt_of_mul_lt_mul_left comp pos.le
  have hn : 1≤p*q:=Nat.succ_le_of_lt (Nat.mul_pos pp.pos qp.pos)
  dsimp [N] at out
  exact_mod_cast (show (((p*q-1:ℕ):ℚ))^2<216*p*t by rwa [Nat.cast_sub hn,Nat.cast_one,Nat.cast_mul])

end PrimeFactors.JacobiChordSingleDraw
