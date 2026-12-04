import PrimeFactors.JacobiPeriodCount
import PrimeFactors.FermatPowerBirthday

/-! Proper gcds from a single multiplier applied to the public predecessor.
The optimal value allows the multiplier to depend on the unknown factors. -/
namespace PrimeFactors.OptimalShiftedPowerMultiplier

open Finset FermatPowerBirthday
open scoped Classical
open private PrimeFactors.JacobiPeriodCount.local_gcd from PrimeFactors.JacobiPeriodCount

noncomputable def readout {N : ℕ} (k : ℕ) (u : (ZMod N)ˣ) : ℕ :=
  (((u : ZMod N)^((N-1)*k)-1).val).gcd N

noncomputable def properSeeds (N k : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  univ.filter (fun u => 1<readout k u ∧ readout k u<N)

noncomputable def localRate (k r : ℕ) : ℚ := (k.gcd r : ℚ)/r

noncomputable def rate (k r s : ℕ) : ℚ := localRate k r + localRate k s - 2*localRate k r*localRate k s

private theorem proper_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q) (x : ℕ) :
    1<x.gcd (p*q) ∧ x.gcd (p*q)<p*q ↔ (p ∣ x ↔ ¬ q ∣ x) := by
  have atPrime {t : ℕ} (prime : t.Prime) : x.gcd t = if t∣x then t else 1 := by
    split_ifs with h
    · exact Nat.gcd_eq_right h
    · exact (prime.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one
  have pp := (Fact.out : p.Prime).one_lt
  have qp := (Fact.out : q.Prime).one_lt
  have pl := lt_mul_of_one_lt_right (Fact.out : p.Prime).pos qp
  have ql := lt_mul_of_one_lt_left (Fact.out : q.Prime).pos pp
  rw [cop.gcd_mul,atPrime (Fact.out : p.Prime),atPrime (Fact.out : q.Prime)]
  by_cases pd : p∣x <;> by_cases qd : q∣x <;> simp [pd,qd,pp,qp,pl,ql]

/-- The measured gcd is proper exactly when one local unit passes the power test. -/
theorem separates {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) (k : ℕ)
    (u : (ZMod (p*q))ˣ) :
    u∈properSeeds (p*q) k ↔
      ((crt (Fact.out : p.Prime) (Fact.out : q.Prime) lt.ne u).1 ^ ((p*q-1)*k)=1 ↔
       (crt (Fact.out : p.Prime) (Fact.out : q.Prime) lt.ne u).2 ^ ((p*q-1)*k)≠1) := by
  let E := (p*q-1)*k
  let w := (u : ZMod (p*q))^E-1
  let cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr lt.ne
  have test {s : ℕ} (f : ZMod (p*q) →+* ZMod s) : s ∣ w.val ↔ (Units.map f.toMonoidHom u)^E=1 := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    have cast : (w.val : ZMod s)=f w := by rw [←map_natCast f,ZMod.natCast_zmod_val]
    rw [cast,Units.ext_iff]
    change f ((u : ZMod (p*q))^E-1)=0 ↔ (f u)^E=1
    rw [map_sub,map_pow,map_one,sub_eq_zero]
  simp only [properSeeds,mem_filter,mem_univ,true_and]
  change 1<w.val.gcd (p*q) ∧ w.val.gcd (p*q)<p*q ↔ _
  rw [proper_iff cop,test ((RingHom.fst _ _).comp (ZMod.chineseRemainder cop).toRingHom),
    test ((RingHom.snd _ _).comp (ZMod.chineseRemainder cop).toRingHom)]
  rfl

private theorem local_count {p q : ℕ} [Fact p.Prime] (qp : 0<q) (k : ℕ) :
    (univ.filter (fun u : (ZMod p)ˣ => u^((p*q-1)*k)=1)).card = common p q * k.gcd (side p q) := by
  rw [FrobeniusFixedCounts.cyclic_count,ZMod.card_units,PrimeFactors.JacobiPeriodCount.local_gcd _ _ _
    (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt),gcd_predecessor_product (Fact.out : p.Prime).pos qp]
  rfl

/-- Exact successes among all original product units, with the overlap
removed. Multiplicity from the first power is included in the count. -/
theorem count {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) (k : ℕ) :
    (properSeeds (p*q) k).card =
      let g := common p q
      let a := g*k.gcd (side p q)
      let b := g*k.gcd (side q p)
      a*((q-1)-b)+((p-1)-a)*b := by
  classical
  let E := (p*q-1)*k
  let pPass := fun u : (ZMod p)ˣ => u^E=1
  let qPass := fun u : (ZMod q)ˣ => u^E=1
  let e := crt (Fact.out : p.Prime) (Fact.out : q.Prime) lt.ne
  have eq : (properSeeds (p*q) k).card =
      ((univ ×ˢ univ).filter (fun z : (ZMod p)ˣ × (ZMod q)ˣ => pPass z.1 = (¬ qPass z.2))).card := by
    apply card_bijective e e.bijective
    intro u
    simp only [mem_filter,mem_product,mem_univ,true_and,eq_iff_iff]
    exact separates lt k u
  have A : (univ.filter pPass).card = common p q*k.gcd (side p q) := local_count (Fact.out : q.Prime).pos k
  have B : (univ.filter qPass).card = common p q*k.gcd (side q p) := by
    have B := local_count (p:=q) (Fact.out : p.Prime).pos k
    simpa only [qPass,E,Nat.mul_comm q p,common,Nat.gcd_comm (q-1) (p-1)] using B
  have negCard {α : Type} [Fintype α] (c : α → Prop) [DecidablePred c] [DecidablePred (fun u => ¬c u)] : (univ.filter (fun x => ¬c x)).card = Fintype.card α-(univ.filter c).card := by
    have sum := filter_card_add_filter_neg_card_eq_card (s:=univ) c
    rw [card_univ] at sum
    omega
  rw [eq,filter_product_card univ univ pPass (fun u => ¬qPass u)]
  simp only [not_not,A,B]
  congr 1
  · congr 1
    convert (negCard qPass).trans (by rw [ZMod.card_units,B]) using 1
  · congr 1
    convert (negCard pPass).trans (by rw [ZMod.card_units,A]) using 1

private theorem normalize {g r s a b : ℕ} (gp : 0<g) (rp : 0<r) (sp : 0<s) (ar : a≤r) (bs : b≤s) :
    (((g*a)*(g*s-g*b)+(g*r-g*a)*(g*b) : ℕ) : ℚ) / ((g*r*(g*s) : ℕ) : ℚ) =
      (a:ℚ)/r+(b:ℚ)/s-2*((a:ℚ)/r)*((b:ℚ)/s) := by
  rw [←Nat.mul_sub,←Nat.mul_sub]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub bs,Nat.cast_sub ar]
  field_simp
  ring

/-- The probability for a uniform unit, with one public multiplier fixed
before sampling. Every unit giving a proper gcd is counted exactly once. -/
theorem fraction {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) (k : ℕ) :
    ((properSeeds (p*q) k).card : ℚ) / Fintype.card (ZMod (p*q))ˣ = rate k (side p q) (side q p) := by
  let g := common p q
  let r := side p q
  let s := side q p
  have pEq : g*r=p-1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have qEq : g*s=q-1 := by
    change common p q * side q p=q-1
    rw [show common p q=common q p from Nat.gcd_comm ..,mul_comm,side_mul]
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have rp : 0<r := side_pos (Fact.out : p.Prime).one_lt
  have sp : 0<s := side_pos (Fact.out : q.Prime).one_lt
  rw [count lt k,SingleBaseRepeat.unit_count Fact.out Fact.out lt.ne]
  change (((g*k.gcd r)*((q-1)-g*k.gcd s)+((p-1)-g*k.gcd r)*(g*k.gcd s) : ℕ) : ℚ) /
    (((p-1)*(q-1) : ℕ) : ℚ) = _
  rw [←pEq,←qEq]
  exact normalize gp rp sp (Nat.le_of_dvd rp (Nat.gcd_dvd_right ..)) (Nat.le_of_dvd sp (Nat.gcd_dvd_right ..))

/-- A proper kernel in a cyclic group occupies at most half the group. -/
theorem half {r k : ℕ} (rp : 0<r) (miss : ¬r∣k) : localRate k r ≤ 1/2 := by
  have dp := Nat.gcd_pos_of_pos_right k rp
  obtain ⟨v,hv⟩ := Nat.gcd_dvd_right k r
  have v2 : 2≤v := by
    by_contra! h
    interval_cases v
    · simp at hv; omega
    · exact miss ((congrArg (· ∣ k) (by simpa using hv : r=k.gcd r)).mpr (Nat.gcd_dvd_left k r))
  have small : 2*k.gcd r ≤ r := (Nat.mul_le_mul_right (k.gcd r) v2).trans_eq ((Nat.mul_comm ..).trans hv.symm)
  change (k.gcd r : ℚ)/r ≤ 1/2
  apply (div_le_iff₀ (by exact_mod_cast rp : 0<(r:ℚ))).mpr
  have h : 2*(k.gcd r:ℚ)≤r := by exact_mod_cast small
  linarith

/-- If neither reduced period divides the multiplier, the proper-gcd
probability is at most one half, including when both kernels have size half. -/
theorem both_proper {r s k : ℕ} (rp : 0<r) (sp : 0<s) (a : ¬r∣k) (b : ¬s∣k) :
    rate k r s ≤ 1/2 := by
  have left := half rp a
  have right := half sp b
  unfold rate
  nlinarith only [mul_nonneg (show 0≤1-2*localRate k r by linarith) (show 0≤1-2*localRate k s by linarith)]

private theorem at_least {r k : ℕ} (rp : 0<r) : (1:ℚ)/r ≤ localRate k r := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Nat.gcd_pos_of_pos_right k rp

/-- Sharp upper bound across all single multipliers, including multipliers
chosen with knowledge of the factors. -/
theorem ceiling {r s : ℕ} (rp : 0<r) (rs : r<s) (k : ℕ) : rate k r s ≤ 1-1/(s:ℚ) := by
  have sp := rp.trans rs
  have rsQ : (r:ℚ)≤s := by exact_mod_cast rs.le
  have rpQ : (0:ℚ)<r := by exact_mod_cast rp
  have spQ : (0:ℚ)<s := by exact_mod_cast sp
  by_cases a : r∣k
  · have full : localRate k r=1 := by rw [localRate,Nat.gcd_eq_right a]; exact div_self rpQ.ne'
    rw [rate,full]
    linarith [at_least (k:=k) sp]
  by_cases b : s∣k
  · have full : localRate k s=1 := by rw [localRate,Nat.gcd_eq_right b]; exact div_self spQ.ne'
    rw [rate,full]
    have h := (one_div_le_one_div_of_le rpQ rsQ).trans (at_least (k:=k) rp)
    linarith
  have two : (2:ℚ)≤s := by exact_mod_cast (show 2≤s by omega)
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) two
  linarith [both_proper rp sp a b]

theorem attained {r s : ℕ} (rp : 0<r) (cop : r.Coprime s) : rate r r s=1-1/(s:ℚ) := by
  rw [rate,localRate,localRate,Nat.gcd_self,cop.gcd_eq_one,Nat.cast_one,div_self (by exact_mod_cast rp.ne' : (r:ℚ)≠0)]
  ring

/-- The ceiling is attained exactly at multiples of the smaller reduced
period that remain coprime to the larger one. -/
theorem optimal_iff {k r s : ℕ} (rp : 0<r) (rs : r<s) :
    rate k r s=1-1/(s:ℚ) ↔ r∣k ∧ k.Coprime s := by
  have rq : (0:ℚ)<r := by exact_mod_cast rp
  have sq : (0:ℚ)<s := by exact_mod_cast rp.trans rs
  have full {d : ℕ} (dp : 0<d) (dv : d∣k) : localRate k d=1 := by
    rw [localRate,Nat.gcd_eq_right dv,div_self (by exact_mod_cast dp.ne' : (d:ℚ)≠0)]
  by_cases a : r∣k
  · rw [rate,full rp a,and_iff_right a]
    constructor
    · intro equal
      have frac : (k.gcd s : ℚ)/s=1/(s:ℚ) := by change localRate k s = _; linarith
      exact_mod_cast (div_left_inj' sq.ne').mp frac
    · intro cop
      rw [localRate,cop.gcd_eq_one,Nat.cast_one]
      ring
  refine ⟨fun equal => False.elim ?_,fun h => False.elim (a h.1)⟩
  by_cases b : s∣k
  · rw [rate,full (rp.trans rs) b] at equal
    have drop := (one_div_lt_one_div_of_lt rq (by exact_mod_cast rs : (r:ℚ)<s)).trans_le (at_least (k:=k) rp)
    linarith
  · have nr : r≠1 := fun one => a (one ▸ one_dvd k)
    have big : (2:ℚ)<s := by exact_mod_cast (show 2<s by omega)
    have drop := one_div_lt_one_div_of_lt (by norm_num : (0:ℚ)<2) big
    linarith [both_proper rp (rp.trans rs) a b]

/-- The maximum is over all positive multipliers. The attaining witness is
the concealed reduced period `(p-1)/g`, so the existence claim supplies no public choice rule. -/
theorem maximum {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q) :
    IsGreatest ((fun k : ℕ => ((properSeeds (p*q) k).card : ℚ) / Fintype.card (ZMod (p*q))ˣ) '' Set.Ioi 0)
      (1-1/(side q p : ℚ)) := by
  let r := side p q
  let s := side q p
  have rp : 0<r := side_pos (Fact.out : p.Prime).one_lt
  have gEq : common p q = common q p := Nat.gcd_comm ..
  have gp : 0<common p q := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)
  have cop : r.Coprime s := by
    change ((p-1)/common p q).Coprime ((q-1)/common q p)
    rw [←gEq]
    exact Nat.coprime_div_gcd_div_gcd gp
  have rs : r<s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=common p q)
    change side p q*common p q < side q p*common p q
    rw [side_mul,gEq,side_mul]
    have := (Fact.out : p.Prime).one_lt
    omega
  refine ⟨⟨r,rp,(fraction lt r).trans (attained rp cop)⟩,?_⟩
  rintro _ ⟨k,_,rfl⟩
  exact (fraction lt k).le.trans (ceiling rp rs k)

/-- The three-to-five family gains from two fifths at multiplier one to
four fifths at multiplier three. -/
theorem three_five_rates : rate 1 3 5=2/5 ∧ rate 3 3 5=4/5 ∧ rate 5 3 5=2/3 := by
  norm_num [rate,localRate]

/-- In the controlled family, these rates apply to the actual proper gcd
on the product, for every positive common parameter compatible with primality. -/
theorem family_fraction {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) (k : ℕ) :
    ((properSeeds (p*q) k).card : ℚ) / Fintype.card (ZMod (p*q))ˣ = rate k 3 5 := by
  have pp := (Fact.out : p.Prime).one_lt
  have gp : 0<G := by omega
  have pG : p-1 = 3*G := by omega
  have qG : q-1 = 5*G := by omega
  have g : common p q=G := by rw [common,pG,qG,Nat.gcd_mul_right]; simp
  have g' : common q p=G := (Nat.gcd_comm ..).trans g
  rw [fraction (show p<q by omega),side,side,g,g',pG,qG,Nat.mul_div_cancel _ gp,Nat.mul_div_cancel _ gp]

end PrimeFactors.OptimalShiftedPowerMultiplier
