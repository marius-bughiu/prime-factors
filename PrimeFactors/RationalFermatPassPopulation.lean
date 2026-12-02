import PrimeFactors.CommonPredecessorTail
import PrimeFactors.OrderDivisorSumBits

/-! Rarity of a Fermat pass for any positive rational number of bounded height.
Both primes must divide a^g − b^g, where g is the common predecessor divisor.
All ratios in a menu share the same exceptional large-gcd subset. -/
namespace PrimeFactors.RationalFermatPassPopulation

open Finset MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation

set_option exponentiation.threshold 8192

/-- Eligible sorted prime pairs passing the public two-power congruence. -/
noncomputable def passes (a b : ℕ) := eligible.filter fun z =>
  a^(z.1*z.2-1) ≡ b^(z.1*z.2-1) [MOD z.1*z.2]

private noncomputable def largeDivisors (m : ℕ) :=
  m.primeFactors.filter fun p => X≤p

/-- An elementary packing bound, counting distinct prime divisors with at least
1024 bits. -/
private theorem divisor_budget {a b B e : ℕ} (bp : 0<b) (ba : b<a) (aHi : a≤2^B) (ep : 0<e) :
    (largeDivisors (a^e-b^e)).card ≤ B*e/1023 := by
  let m := a^e-b^e
  let S := largeDivisors m
  have pos : 0<m := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ba ep.ne')
  have sub : S⊆m.primeFactors := filter_subset ..
  have dvd := (Finset.prod_dvd_prod_of_subset S m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have lower : (2^1023)^S.card ≤ ∏ p∈S,p := by
    calc
      _ = ∏ _p∈S, (2^1023:ℕ) := (prod_const ..).symm
      _ ≤ _ := prod_le_prod' fun p hp => (mem_filter.mp hp).2
  have upper : m<2^(B*e) := by
    have := Nat.pow_le_pow_left aHi e
    rw [←pow_mul] at this
    exact (Nat.sub_lt (pow_pos (by omega : 0<a) e) (pow_pos bp e)).trans_le this
  rw [←pow_mul] at lower
  have size := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
    ((lower.trans (Nat.le_of_dvd pos dvd)).trans_lt upper)
  change S.card ≤ B*e/1023
  exact (Nat.le_div_iff_mul_le (by decide : 0<1023)).mpr ((Nat.mul_comm S.card 1023) ▸ size.le)

/-- A passing ratio is a unit of order dividing the common predecessor gcd.
Consequently the product divides the indicated difference of natural powers. -/
theorem local_divides {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (ua : a.Coprime (p*q)) (ub : b.Coprime (p*q)) (le : b≤a)
    (pass : a^(p*q-1) ≡ b^(p*q-1) [MOD p*q]) :
    p*q ∣ a^((p-1).gcd (q-1))-b^((p-1).gcd (q-1)) := by
  let u := ZMod.unitOfCoprime a ua / ZMod.unitOfCoprime b ub
  have criterion (j : ℕ) : u^j=1 ↔ a^j ≡ b^j [MOD p*q] := by
    simp only [u,div_pow,div_eq_one,Units.ext_iff,Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime,←ZMod.eq_iff_modEq_nat,Nat.cast_pow]
  have ord := orderOf_dvd_of_pow_eq_one ((criterion _).mpr pass)
  have d : orderOf u∣(p-1).gcd (q-1) := by
    rw [←OrderDivisorSumBits.gcd_exponent hp.one_lt hq.one_lt]
    exact Nat.dvd_gcd (OrderDivisorSumBits.unit_order_dvd hp hq ne u) ord
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le _)).mp
    ((criterion _).mp (orderOf_dvd_iff_pow_eq_one.mp d)).symm

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes

private theorem small_count {a b B T : ℕ} (bp : 0<b) (ba : b<a) (bits : a≤2^B) (small : a≤X) :
    (passes a b \ CommonPredecessorTail.exceptional T).card ≤ T*(B*T/1023)^2 := by
  let box (d : ℕ) := (largeDivisors (a^d-b^d)) ×ˢ (largeDivisors (a^d-b^d))
  have sub : passes a b ⊆ (Icc 1 T).biUnion box ∪ CommonPredecessorTail.exceptional T := by
    intro z hz
    obtain ⟨eligiblePair,test⟩ := mem_filter.mp hz
    obtain ⟨p,q,lt⟩ := eligible_props eligiblePair
    obtain ⟨pl,_,pp⟩ := prime_props p
    obtain ⟨ql,_,qp⟩ := prime_props q
    let d := (z.1-1).gcd (z.2-1)
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt pp.one_lt)
    by_cases cap : d≤T
    · have cop {v p : ℕ} (vp : 0<v) (bound : v≤X) (h : p.Prime) (large : X≤p-1) : v.Coprime p := by
        exact (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      have unit {v : ℕ} (vp : 0<v) (bound : v≤X) :=
        Nat.Coprime.mul_right (cop vp bound pp pl) (cop vp bound qp ql)
      have div := local_divides pp qp lt.ne (unit (by omega) small) (unit bp (ba.le.trans small)) ba.le test
      have pos : 0<a^d-b^d := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ba dp.ne')
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨d,mem_Icc.mpr ⟨dp,cap⟩,mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_mul_right ..).trans div,pos.ne'⟩,by omega⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_mul_left ..).trans div,pos.ne'⟩,by omega⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨eligiblePair,lt_of_not_ge cap⟩)
  have estimate : ((Icc 1 T).biUnion box).card ≤ T*(B*T/1023)^2 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _d∈Icc 1 T,(B*T/1023)^2 := by
        apply sum_le_sum
        intro d hd
        rw [show (box d).card=(largeDivisors (a^d-b^d)).card^2 by simp [box,sq]]
        apply Nat.pow_le_pow_left
        exact (divisor_budget bp ba bits (mem_Icc.mp hd).1).trans
          (Nat.div_le_div_right (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2))
      _ = _ := by simp [Nat.card_Icc]
  apply (card_le_card (t:=(Icc 1 T).biUnion box) ?_).trans estimate
  intro z hz
  obtain ⟨hit,ok⟩ := mem_sdiff.mp hz
  exact (mem_union.mp (sub hit)).resolve_right ok

/-- A common exceptional set is charged only once for a whole menu. -/
theorem menu_with_common_tail {ι α : Type*} [DecidableEq α] (A : Finset ι)
    (hits : ι → Finset α) (L : Finset α) (C : ℕ)
    (bound : ∀ i∈A, (hits i \ L).card ≤ C) :
    (A.biUnion hits).card ≤ A.card*C + L.card := by
  let F (i : ι) := hits i \ L
  have sub : A.biUnion hits ⊆ A.biUnion F ∪ L := by
    intro z hz
    obtain ⟨i,hi,hit⟩ := mem_biUnion.mp hz
    by_cases h : z∈L
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hit,h⟩⟩)
  have fine : (A.biUnion F).card ≤ A.card*C :=
    card_biUnion_le.trans ((sum_le_sum bound).trans_eq (by simp))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right fine _))

/-- All the specified bases share the same large-gcd tail. The small-gcd
part contributes at most one copy of the Mersenne-type bound per base. -/
theorem menu_count {ι : Type*} (A : Finset ι) (num den : ι → ℕ) {B T : ℕ}
    (bounds : ∀ i∈A, 0<den i ∧ den i<num i ∧ num i≤2^B ∧ num i≤X) :
    (A.biUnion (fun i => passes (num i) (den i))).card ≤ A.card*(T*(B*T/1023)^2) + (CommonPredecessorTail.exceptional T).card := by
  apply menu_with_common_tail
  intro i hi
  obtain ⟨bp,ba,bits,small⟩ := bounds i hi
  exact small_count bp ba bits small

/-- All positive, strictly ordered rational representatives of height at most 2^B.
Reducing the fraction is unnecessary for the upper bound. -/
noncomputable def ratioMenu (B : ℕ) := ((Icc 1 (2^B)) ×ˢ (Icc 1 (2^B))).filter
  (fun z : ℕ×ℕ => z.2<z.1)

/-- The selected base and denominator can depend on the input. -/
noncomputable def witnessed (B : ℕ) := (ratioMenu B).biUnion fun z => passes z.1 z.2

theorem mem_witnessed (B : ℕ) (z : ℕ×ℕ) : z∈witnessed B ↔
    z∈eligible ∧ ∃ a b : ℕ, 0<b ∧ b<a ∧ a≤2^B ∧
      a^(z.1*z.2-1) ≡ b^(z.1*z.2-1) [MOD z.1*z.2] := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hm,hp⟩ := mem_biUnion.mp h
    obtain ⟨both,lt⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_product.mp both
    exact ⟨(mem_filter.mp hp).1,a,b,(mem_Icc.mp hb).1,lt,(mem_Icc.mp ha).2,(mem_filter.mp hp).2⟩
  · rintro ⟨inSample,a,b,bp,lt,cap,hit⟩
    refine mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,lt⟩,mem_filter.mpr ⟨inSample,hit⟩⟩
    · exact mem_Icc.mpr ⟨by omega,cap⟩
    · exact mem_Icc.mpr ⟨bp,lt.le.trans cap⟩

private theorem cells (B : ℕ) : (ratioMenu B).card ≤ (2^B)^2 := by
  apply card_filter_le .. |>.trans
  simp [card_product,Nat.card_Icc,sq]

theorem height_count (B T : ℕ) (small : 2^B≤X) :
    (witnessed B).card ≤ (2^B)^2*(T*(B*T/1023)^2) + (CommonPredecessorTail.exceptional T).card := by
  have h := menu_count (ratioMenu B) Prod.fst Prod.snd (B:=B) (T:=T) (by
    intro z hz
    obtain ⟨both,lt⟩ := mem_filter.mp hz
    obtain ⟨a,b⟩ := mem_product.mp both
    exact ⟨(mem_Icc.mp b).1,lt,(mem_Icc.mp a).2,(mem_Icc.mp a).2.trans small⟩)
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cells B)) _)

private theorem normalize {s t n B K J V R : ℕ}
    (bound : s≤(2^B)^2*(2^K*(B*2^K/1023)^2)+t) (tail : 2^K*t ≤ (2^1023)^2)
    (tailBudget : (2^1023)^2 ≤ 2^K*2^J)
    (budget : (21000000*2^V)*((2^B)^2*(2^K*(B*2^K/1023)^2)+2^J)≤R)
    (den : R<21000000*n) : 2^V*s<n := by
  have tc : t≤2^J := Nat.le_of_mul_le_mul_left (tail.trans tailBudget) (pow_pos (by decide) _)
  have h := Nat.mul_le_mul_left (21000000*2^V) (bound.trans (Nat.add_le_add_left tc _))
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (h.trans budget).trans_lt den

private theorem tail_previous {k m : ℕ} (hm : k+1=m) :
    2^m*(CommonPredecessorTail.exceptional (2^m)).card ≤ (2^1023)^2 := by
  rw [←hm,pow_succ,Nat.mul_comm (2^k)]
  exact CommonPredecessorTail.tail _ (pow_pos (by decide) _)

/-- A ratio of distinct positive integers, both at most 2^256, can succeed
on fewer than one in 2^359 of the full-width products. -/
theorem height256 : 2^359*(witnessed 256).card < eligible.card :=
  normalize (s:=(witnessed 256).card) (t:=(CommonPredecessorTail.exceptional (2^384)).card)
    (n:=eligible.card) (B:=256) (K:=384) (J:=1662) (V:=359) (R:=2^2046)
    (height_count _ _ (by decide +kernel)) (tail_previous (k:=383) (by decide))
    (by decide +kernel) (by decide +kernel) ChebyshevPrimeSample.eligible_count

/-- The same finite bound at height 65,536, including all denominators. -/
theorem height16 : 2^481*(witnessed 16).card < eligible.card :=
  normalize (s:=(witnessed 16).card) (t:=(CommonPredecessorTail.exceptional (2^506)).card)
    (n:=eligible.card) (B:=16) (K:=506) (J:=1540) (V:=481) (R:=2^2046)
    (height_count _ _ (by decide +kernel)) (tail_previous (k:=505) (by decide))
    (by decide +kernel) (by decide +kernel) ChebyshevPrimeSample.eligible_count

end PrimeFactors.RationalFermatPassPopulation
