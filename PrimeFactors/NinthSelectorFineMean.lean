import PrimeFactors.NinthSelectorFineBands
import PrimeFactors.NinthSelectorTails
import PrimeFactors.NinthSelectorLower
import PrimeFactors.SeparatedProthExample

/-! # Mean number of readings with one finer right-prime estimate -/

namespace PrimeFactors.NinthSelectorFineMean

open Finset LastGridPrimeFrequency JointDyadicPrimeFrequency NinthSelectorMean
  NinthSelectorFineBands NinthSelectorTails NinthPrefixRefinement
open private PrimeFactors.LastGridPrimeFrequency.sizes PrimeFactors.LastGridPrimeFrequency.center_pos
  from PrimeFactors.LastGridPrimeFrequency

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

noncomputable def rights (p : ℕ) :=
  (Ioc (start true) (start true+W)).filter (fun q=>q.Prime ∧ (p*q)%8=1)

attribute [local irreducible] rights primes population

private theorem target {p : ℕ} (po : Odd p) : ∃ a : ℕ, Odd a ∧ p*a≡9 [MOD 8192] := by
  obtain ⟨v,h⟩:=Nat.exists_mul_emod_eq_one_of_coprime (po.coprime_two_right.pow_right 13) (by decide)
  have he : p*v≡1 [MOD 8192] := h
  have eq : p*(v*9)≡9 [MOD 8192] := by simpa only [one_mul,Nat.mul_assoc] using he.mul_right 9
  have eq2 : p*(v*9)%2=1 := eq.of_dvd (by decide : 2∣8192)
  exact ⟨v*9,(Nat.odd_mul.mp (Nat.odd_iff.mpr eq2)).2,eq⟩

private theorem eq_right {p a : ℕ} (po : Odd p) (e : p*a≡9 [MOD 8192]) :
    rights p=primes 8 (a%8) := by
  ext q
  have low : p*a≡1 [MOD 8] := (e.of_dvd (by decide : 8∣8192)).trans (by decide : 9≡1 [MOD 8])
  have iff : p*q%8=1 ↔ q%8=a%8 :=
    ⟨fun h=>Nat.ModEq.cancel_left_of_coprime (po.coprime_two_left.pow_left 3)
       ((show p*q≡1 [MOD 8] from h).trans low.symm),
     fun h=>(Nat.ModEq.mul_left p (show q≡a [MOD 8] from h)).trans low⟩
  simp only [rights,mem_filter,mem_Ioc,primes,WideResiduePrimeSupply.mem_band,iff]
  tauto

private theorem flag_eq {p a t : ℕ} (po : Odd p) (e : p*a≡9 [MOD 8192]) (low : 6≤t) (high : t≤13) :
    (∑q∈rights p,flag t (p*q))=(primes (2^t) (a%2^t)).card := by
  rw [eq_right po e]
  simp only [flag,←card_filter]
  apply congrArg Finset.card
  ext q
  have nine : 9<2^t := (by decide : 9<2^6).trans_le (Nat.pow_le_pow_right (by decide) low)
  have mod : p*a≡9 [MOD 2^t] := e.of_dvd (Nat.pow_dvd_pow 2 high)
  have iff : p*q%2^t=9 ↔ q≡a [MOD 2^t] := by
    constructor
    · intro h
      have hh : p*q≡9 [MOD 2^t] := h.trans (Nat.mod_eq_of_lt nine).symm
      exact Nat.ModEq.cancel_left_of_coprime (po.coprime_two_left.pow_left t) (hh.trans mod.symm)
    · intro h
      exact Eq.trans (show p*q%2^t=9%2^t from (h.mul_left p).trans mod) (Nat.mod_eq_of_lt nine)
  simp only [mem_filter,primes,WideResiduePrimeSupply.mem_band,iff]
  constructor
  · rintro ⟨⟨qp,_,l,u⟩,cong⟩
    exact ⟨qp,cong,l,u⟩
  · rintro ⟨qp,cong,l,u⟩
    exact ⟨⟨qp,(show q≡a [MOD 2^t] from cong).of_dvd (Nat.pow_dvd_pow 2 (show 3≤t by omega)),l,u⟩,cong⟩

private theorem odd_reduced {a : ℕ} (ao : Odd a) {m : ℕ} (even : 2∣m) : Odd (a%m) :=
  Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd a even).trans (Nat.odd_iff.mp ao))

private theorem middle_bounds {c : ℝ} (f : FineEndpoints c) {p a : ℕ} (po : Odd p) (ao : Odd a)
    (e : p*a≡9 [MOD 8192]) :
    let C:=center true
    let M:=∑q∈rights p,middle (p*q)
    63*(0.93152*(C/64))≤(M:ℝ) ∧ (M:ℝ)≤63*(1.06848*(C/64)) := by
  let g (i : ℕ):=2^(13-(8+i))
  have one (i : ℕ) (hi : i∈range 6) := by
    have top : 8+i≤13 := by have v:=mem_range.mp hi; omega
    have even : 2∣2^(8+i) := dvd_pow_self 2 (by omega)
    have eq : 2^(8+i)*g i=8192 := by dsimp only [g]; rw [←pow_add,show 8+i+(13-(8+i))=13 by omega]; decide
    have bd:=fine f (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.mod_lt a (Nat.two_pow_pos _))
      even (odd_reduced ao even) eq
    rw [←flag_eq po e (by omega) top] at bd
    exact bd
  have lo:=sum_le_sum (s:=range 6) (fun i hi=>(one i hi).1)
  have up:=sum_le_sum (s:=range 6) (fun i hi=>(one i hi).2)
  have weight : (∑i∈range 6,g i)=63 := by decide
  have reindex : (∑q∈rights p,middle (p*q))=∑i∈range 6,∑q∈rights p,flag (8+i) (p*q) :=
    sum_comm
  dsimp only
  rw [reindex]
  dsimp only [g] at weight
  simp only [←sum_mul,←Nat.cast_sum,weight,Nat.cast_ofNat] at lo up
  exact ⟨lo,up⟩

private theorem integer_budget :
    ((W/2^22:ℕ):ℝ)+4096≤0.011*center true := by
  have inc:=WideResiduePrimeSupply.increment_lower (PrimeFactors.LastGridPrimeFrequency.sizes true).1
    (PrimeFactors.LastGridPrimeFrequency.sizes true).2
  have fraction : ((W/2^22:ℕ):ℝ)≤(W:ℝ)/2^22 := by
    have bd:=Nat.cast_div_le (α:=ℝ) (m:=W) (n:=2^22)
    norm_num1 at bd ⊢
  have budget : (W:ℝ)/2^22+4096 ≤ 0.011*((W:ℝ)/710/64) := by norm_num [W,X]
  exact (add_le_add_right fraction _).trans (budget.trans (by dsimp only [center]; linarith only [inc]))

/-- For each fixed first prime, only the right interval needs an analytic
estimate. Every admissible right prime occurs in its denominator. -/
theorem row {r c : ℝ} (right : Endpoints true r) (f : FineEndpoints c) {p : ℕ} (po : Odd p)
    (sizes : ∀q∈rights p, 9<p*q ∧ p*q<2^2048) :
    0.244*((rights p).card:ℝ)<(∑q∈rights p,level (p*q):ℕ) ∧
    ((∑q∈rights p,level (p*q):ℕ):ℝ)<0.264*(rights p).card := by
  obtain ⟨a,ao,e⟩:=target po
  have denom:=coarse right (m:=8) (h:=16) (by decide) (by decide) (Nat.mod_lt a (by decide)) (by decide)
    (odd_reduced ao (by decide)) (by decide)
  rw [←eq_right po e] at denom
  have small (t h : ℕ) (lo : 6≤t) (hi : t≤13) (hp : 0<h) (eq : 2^t*h=128) := by
    have even : 2∣2^t := dvd_pow_self 2 (by omega)
    have b:=coarse right (Nat.two_pow_pos _) hp (Nat.mod_lt a (Nat.two_pow_pos _)) even (odd_reduced ao even) eq
    rw [←flag_eq po e lo hi] at b
    exact b
  have six:=small 6 2 (by decide) (by decide) (by decide) (by decide)
  have seven:=small 7 1 (by decide) (by decide) (by decide) (by decide)
  have mid:=middle_bounds f po ao e
  have last:=fine f (m:=8192) (h:=1) (by decide) (by decide) (Nat.mod_lt a (by decide)) (by decide)
    (odd_reduced ao (by decide)) (by decide)
  have last_eq:=flag_eq po e (show 6≤13 by decide) (le_refl 13)
  change _=(primes 8192 (a%8192)).card at last_eq
  rw [←last_eq] at last
  have raw:=all_row_bounds p po (rights p) (by
    intro q hq
    have ok:=sizes q hq
    rw [rights] at hq
    obtain ⟨l,u⟩:=mem_Ioc.mp (mem_filter.mp hq).1
    exact ⟨l,u,ok⟩)
  simp only [sum_add_distrib] at raw
  have lower:=Nat.cast_le (α:=ℝ).mpr raw.1
  have upper:=Nat.cast_le (α:=ℝ).mpr raw.2
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at lower upper
  have pos:=PrimeFactors.LastGridPrimeFrequency.center_pos true
  norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul] at denom six seven last
  dsimp only at mid
  exact ⟨by linarith only [lower,denom.2,six.1,seven.1,mid.1,pos],
    by linarith only [upper,denom.1,six.2,seven.2,mid.2,last.2,integer_budget,pos]⟩

private noncomputable def lefts := (Ioc (start false) (start false+W)).filter Nat.Prime

private noncomputable def pairsFor (p : ℕ) := {p} ×ˢ rights p

attribute [local irreducible] lefts pairsFor

private theorem partition : population eligible=lefts.biUnion pairsFor := by
  ext ⟨p,q⟩
  simp only [JointDyadicPrimeFrequency.mem_sample,mem_biUnion,pairsFor,mem_product,mem_singleton,lefts,rights,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨pp,qp,l,u,v,w,e⟩
    exact ⟨p,⟨⟨l,u⟩,pp⟩,rfl,⟨v,w⟩,qp,e⟩
  · rintro ⟨a,⟨⟨l,u⟩,pp⟩,rfl,⟨v,w⟩,qp,e⟩
    exact ⟨pp,qp,l,u,v,w,e⟩

private theorem disjoint {p q : ℕ} (different : p≠q) : Disjoint (pairsFor p) (pairsFor q) := by
  apply disjoint_left.mpr
  rintro ⟨a,b⟩ h₁ h₂
  simp only [pairsFor,mem_product,mem_singleton] at h₁ h₂
  exact different (h₁.1.symm.trans h₂.1)

private theorem row_eligible {p : ℕ} (hp : p∈lefts) :
    Odd p ∧ ∀q∈rights p, 9<p*q ∧ p*q<2^2048 := by
  obtain ⟨l,pr⟩:=mem_filter.mp (show p∈(Ioc (start false) (start false+W)).filter Nat.Prime from by simpa only [lefts] using hp)
  have pl:=(mem_Ioc.mp l).1
  have large : 2<start false := by norm_num [start,X]
  refine ⟨pr.odd_of_ne_two (large.trans pl).ne',?_⟩
  intro q hq
  have ins : (p,q)∈population eligible := by
    rw [partition]
    apply mem_biUnion.mpr
    exact ⟨p,hp,by simp only [pairsFor,mem_product,mem_singleton,true_and]; exact hq⟩
  obtain ⟨_,_,_,lo,hi⟩:=JointDyadicPrimeFrequency.full_size ins
  exact ⟨(by decide : 9<2^2047).trans_le lo,hi⟩

/-- On the exact eligible population, assuming it is nonempty, no left-prime
distribution estimates are needed. Both endpoints and both moduli concern
only the interval for the second prime. -/
theorem mean_of_nonempty {r c : ℝ} (right : Endpoints true r) (f : FineEndpoints c)
    (pop : 0<(population eligible).card) :
    let S:=population eligible
    let D:=∑z∈S,level (z.1*z.2)
    let Q:=∑z∈S,(lowMenu (level (z.1*z.2))).card
    0.244<(D:ℝ)/S.card ∧ (D:ℝ)/S.card<0.264 ∧
    5.488<(Q:ℝ)/S.card ∧ (Q:ℝ)/S.card<5.528 := by
  let S:=population eligible
  let D:=∑z∈S,level (z.1*z.2)
  let Q:=∑z∈S,(lowMenu (level (z.1*z.2))).card
  change 0.244<(D:ℝ)/S.card ∧ (D:ℝ)/S.card<0.264 ∧ 5.488<(Q:ℝ)/S.card ∧ (Q:ℝ)/S.card<5.528
  have pc : 0<(S.card:ℝ) := by exact_mod_cast pop
  have count : S.card=∑ p∈lefts,(rights p).card := by
    dsimp only [S]
    rw [partition,card_biUnion (fun _ _ _ _ ne=>disjoint ne)]
    simp only [pairsFor,card_product,card_singleton,one_mul]
  have work : D=∑ p∈lefts, ∑q∈rights p, level (p*q) := by
    dsimp only [D,S]
    rw [partition,sum_biUnion (fun _ _ _ _ ne=>disjoint ne)]
    simp only [pairsFor,sum_product,sum_singleton]
  have nonempty : lefts.Nonempty := by
    obtain ⟨z,hz⟩:=card_pos.mp pop
    rw [partition] at hz
    obtain ⟨p,hp,_⟩:=mem_biUnion.mp hz
    exact ⟨p,hp⟩
  have bd (p : ℕ) (hp : p∈lefts) := row right f (row_eligible hp).1 (row_eligible hp).2
  have lo:=sum_lt_sum_of_nonempty nonempty (fun p hp=>(bd p hp).1)
  have up:=sum_lt_sum_of_nonempty nonempty (fun p hp=>(bd p hp).2)
  simp only [←mul_sum,←Nat.cast_sum,←count,←work] at lo up
  have total : Q=5*S.card+2*D := by
    simp [Q,D,NinthSelectorLower.reading_count_exact,sum_add_distrib,←mul_sum,Nat.mul_comm S.card]
  have totalR : (Q:ℝ)=5*S.card+2*D := by exact_mod_cast total
  refine ⟨(lt_div_iff₀ pc).mpr lo,(div_lt_iff₀ pc).mpr up,(lt_div_iff₀ pc).mpr ?_,(div_lt_iff₀ pc).mpr ?_⟩ <;>
    linarith only [lo,up,totalR]

/-- A fixed pair of certified primes belongs to the actual product population. -/
theorem witness :
    (SeparatedProthExample.p, SeparatedProthExample.q) ∈ population eligible := by
  obtain ⟨pl,pu,ql,qu,pr,qr⟩ := SeparatedProthExample.intervals
  have pm : SeparatedProthExample.p ≡ 1 [MOD 8] :=
    (show SeparatedProthExample.p ≡ 1 [MOD 256] from pr).of_dvd (by decide : 8∣256)
  have qm : SeparatedProthExample.q ≡ 1 [MOD 8] :=
    (show SeparatedProthExample.q ≡ 1 [MOD 256] from qr).of_dvd (by decide : 8∣256)
  apply (JointDyadicPrimeFrequency.mem_sample (p:=SeparatedProthExample.p) (q:=SeparatedProthExample.q)).mpr
  refine ⟨SeparatedProthExample.p_prime, SeparatedProthExample.q_prime, pl, ?_, ?_, ?_, ?_⟩
  · change SeparatedProthExample.p ≤ 10*2^1020+3*2^1020
    rw [←Nat.add_mul]
    exact pu.trans (Nat.mul_le_mul_right _ (by decide : 11≤10+3))
  · exact (Nat.mul_le_mul_right _ (by decide : 13≤15)).trans_lt ql
  · change SeparatedProthExample.q ≤ 13*2^1020+3*2^1020
    rw [←Nat.add_mul]
    exact qu.le
  · exact pm.mul qm

/-- Positivity requires no prime-distribution assumption. -/
theorem positive : 0 < (population eligible).card :=
  card_pos.mpr ⟨_, witness⟩

/-- The two endpoint estimates for right primes, at moduli 128 and 8192,
suffice for both mean bounds over the complete finite population. -/
theorem mean {r c : ℝ} (right : Endpoints true r) (fine : FineEndpoints c) :
    let S := population eligible
    let D := ∑ z ∈ S, level (z.1*z.2)
    let Q := ∑ z ∈ S, (lowMenu (level (z.1*z.2))).card
    0 < S.card ∧ 0.244 < (D:ℝ)/S.card ∧ (D:ℝ)/S.card < 0.264 ∧
      5.488 < (Q:ℝ)/S.card ∧ (Q:ℝ)/S.card < 5.528 :=
  ⟨positive, mean_of_nonempty right fine positive⟩

end PrimeFactors.NinthSelectorFineMean
