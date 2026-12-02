import PrimeFactors.CommonPredecessorTail
import PrimeFactors.OrderDivisorSumBits
import PrimeFactors.GeometricCollisionGap

/-! An upper bound for balanced products passing Fermat's congruence in one
fixed base. Small common predecessor gcds restrict both primes to divisors of
a single exponential integer, while large gcds have a separate finite tail. -/
namespace PrimeFactors.FixedBaseFermatPassPopulation

open Finset MixedPrefixSample
open private criterion from PrimeFactors.GeometricCollisionGap
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation

set_option exponentiation.threshold 8192

/-- All eligible prime pairs passing the ordinary Fermat test at this fixed base. -/
noncomputable def passes (a : ℕ) := eligible.filter fun z =>
  a^(z.1*z.2-1) ≡ 1 [MOD z.1*z.2]

private noncomputable def largeDivisors (m : ℕ) :=
  m.primeFactors.filter fun p => X≤p

/-- An elementary packing bound, counting distinct prime divisors with at least
1024 bits. -/
private theorem divisor_budget {a B e : ℕ} (aLo : 1<a) (aHi : a≤2^B) (ep : 0<e) :
    (largeDivisors (a^e-1)).card ≤ B*e/1023 := by
  let m := a^e-1
  let S := largeDivisors m
  have pos : 0<m := Nat.sub_pos_of_lt (one_lt_pow₀ aLo ep.ne')
  have sub : S⊆m.primeFactors := filter_subset ..
  have dvd := (Finset.prod_dvd_prod_of_subset S m.primeFactors id sub).trans (Nat.prod_primeFactors_dvd m)
  have lower : (2^1023)^S.card ≤ ∏ p∈S,p := by
    calc
      _ = ∏ _p∈S, (2^1023:ℕ) := (prod_const ..).symm
      _ ≤ _ := prod_le_prod' fun p hp => (mem_filter.mp hp).2
  have upper : m<2^(B*e) := by
    have := Nat.pow_le_pow_left aHi e
    rw [←pow_mul] at this
    exact (Nat.sub_lt (pow_pos (by omega : 0<a) e) (by decide : 0<1)).trans_le this
  rw [←pow_mul] at lower
  have size := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp
    ((lower.trans (Nat.le_of_dvd pos dvd)).trans_lt upper)
  change S.card ≤ B*e/1023
  exact (Nat.le_div_iff_mul_le (by decide : 0<1023)).mpr ((Nat.mul_comm S.card 1023) ▸ size.le)

private theorem local_divides {a p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (unit : a.Coprime (p*q)) (lo : 0<a) (pass : a^(p*q-1) ≡ 1 [MOD p*q]) :
    p*q ∣ a^((p-1).gcd (q-1))-1 := by
  have ord := (criterion unit).mpr pass
  have d : GeometricCollisionGap.ord (p*q) a unit∣(p-1).gcd (q-1) := by
    rw [←OrderDivisorSumBits.gcd_exponent hp.one_lt hq.one_lt]
    exact Nat.dvd_gcd (OrderDivisorSumBits.unit_order_dvd hp hq ne _) ord
  exact (Nat.modEq_iff_dvd' (pow_pos lo _)).mp ((criterion unit).mp d).symm

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes

private theorem small_count {a B T : ℕ} (lo : 1<a) (bits : a≤2^B) (small : a≤X) :
    (passes a \ CommonPredecessorTail.exceptional T).card ≤ T*(B*T/1023)^2 := by
  let box (d : ℕ) := (largeDivisors (a^d-1)) ×ˢ (largeDivisors (a^d-1))
  have sub : passes a ⊆ (Icc 1 T).biUnion box ∪ CommonPredecessorTail.exceptional T := by
    intro z hz
    obtain ⟨eligiblePair,test⟩ := mem_filter.mp hz
    obtain ⟨p,q,lt⟩ := eligible_props eligiblePair
    obtain ⟨pl,_,pp⟩ := prime_props p
    obtain ⟨ql,_,qp⟩ := prime_props q
    let d := (z.1-1).gcd (z.2-1)
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt pp.one_lt)
    by_cases cap : d≤T
    · have cop {p : ℕ} (h : p.Prime) (large : X≤p-1) : a.Coprime p := by
        exact (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
      have unit := Nat.Coprime.mul_right (cop pp pl) (cop qp ql)
      have div := local_divides pp qp lt.ne unit (by omega) test
      have pos : 0<a^d-1 := Nat.sub_pos_of_lt (one_lt_pow₀ lo dp.ne')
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
        rw [show (box d).card=(largeDivisors (a^d-1)).card^2 by simp [box,sq]]
        apply Nat.pow_le_pow_left
        exact (divisor_budget lo bits (mem_Icc.mp hd).1).trans
          (Nat.div_le_div_right (Nat.mul_le_mul_left _ (mem_Icc.mp hd).2))
      _ = _ := by simp [Nat.card_Icc]
  apply (card_le_card (t:=(Icc 1 T).biUnion box) ?_).trans estimate
  intro z hz
  obtain ⟨hit,ok⟩ := mem_sdiff.mp hz
  exact (mem_union.mp (sub hit)).resolve_right ok

/-- All the specified bases share the same large-gcd tail. The small-gcd
part contributes at most one copy of the Mersenne-type bound per base. -/
theorem menu_count (A : Finset ℕ) {B T : ℕ}
    (bounds : ∀ a∈A, 1<a ∧ a≤2^B ∧ a≤X) :
    (A.biUnion passes).card ≤ A.card*(T*(B*T/1023)^2) + (CommonPredecessorTail.exceptional T).card := by
  let L := CommonPredecessorTail.exceptional T
  let F (a : ℕ) := passes a \ L
  have sub : A.biUnion passes ⊆ A.biUnion F ∪ L := by
    intro z hz
    obtain ⟨a,ha,hit⟩ := mem_biUnion.mp hz
    by_cases h : z∈L
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hit,h⟩⟩)
  have fine : (A.biUnion F).card ≤ A.card*(T*(B*T/1023)^2) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _a∈A,T*(B*T/1023)^2 := by
        apply sum_le_sum
        intro a ha
        obtain ⟨lo,bits,small⟩ := bounds a ha
        exact small_count lo bits small
      _ = _ := by simp
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right fine _))

/-- The specialization to one supplied base. -/
theorem count {a B T : ℕ} (lo : 1<a) (bits : a≤2^B) (small : a≤X) :
    (passes a).card ≤ T*(B*T/1023)^2 + (CommonPredecessorTail.exceptional T).card := by
  have h := menu_count ({a}:Finset ℕ) (T:=T) (B:=B) (by simpa using And.intro lo (And.intro bits small))
  simpa only [singleton_biUnion,card_singleton,one_mul] using h

private theorem normalize {s t n : ℕ} (bound : s ≤ 2^516*(1*(2^516)/1023)^2+t)
    (tail : 2^516*t ≤ (2^1023)^2) (den : 2^2046<21000000*n) : 2^491*s < n := by
  have tailCap : t ≤ 2^1530 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^516) _ (by positivity)
    exact tail.trans_eq (by decide +kernel)
  have scaled := Nat.mul_le_mul_left (21000000*2^491) (bound.trans (Nat.add_le_add_left tailCap _))
  have budget : (21000000*2^491) * (2^516*(1*(2^516)/1023)^2 + 2^1530) ≤ 2^2046 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (scaled.trans budget).trans_lt den

private theorem tail_pow (k : ℕ) :
    2^(k+1)*(CommonPredecessorTail.exceptional (2^(k+1))).card ≤ (2^1023)^2 := by
  rw [pow_succ,Nat.mul_comm (2^k)]
  exact CommonPredecessorTail.tail _ (pow_pos (by decide) _)

private theorem two_le_X : 2≤X := by decide +kernel

private theorem tail_eq {k m : ℕ} (hm : k+1=m) :
    2^m*(CommonPredecessorTail.exceptional (2^m)).card ≤ (2^1023)^2 :=
  hm ▸ tail_pow k

private theorem fixed_two_count : (passes 2).card ≤
    2^516*(1*(2^516)/1023)^2 + (CommonPredecessorTail.exceptional (2^516)).card :=
  count (a:=2) (B:=1) (T:=2^516) (by decide) (by decide) two_le_X

private theorem fixed_two_tail :
    2^516*(CommonPredecessorTail.exceptional (2^516)).card ≤ (2^1023)^2 :=
  tail_eq (k:=515) (by decide)

/-- Fewer than one in 2^491 eligible products passes Fermat in the fixed base
two. There is no random-base assumption or distributional hypothesis. -/
theorem base_two : 2^491*(passes 2).card < eligible.card :=
  normalize (s:=(passes 2).card) (t:=(CommonPredecessorTail.exceptional (2^516)).card)
    (n:=eligible.card) fixed_two_count fixed_two_tail ChebyshevPrimeSample.eligible_count

private theorem normalize_menu {s t n : ℕ} (bound : s ≤ 65535*(2^510*(16*(2^510)/1023)^2)+t)
    (tail : 2^510*t ≤ (2^1023)^2) (den : 2^2046<21000000*n) : 2^485*s < n := by
  have tailCap : t ≤ 2^1536 := by
    apply Nat.le_of_mul_le_mul_left (c:=2^510) _ (by positivity)
    exact tail.trans_eq (by decide +kernel)
  have scaled := Nat.mul_le_mul_left (21000000*2^485) (bound.trans (Nat.add_le_add_left tailCap _))
  have budget : (21000000*2^485) * (65535*(2^510*(16*(2^510)/1023)^2) + 2^1536) ≤ 2^2046 :=
    by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (scaled.trans budget).trans_lt den

private theorem fixed_menu_count : ((Icc 2 65536).biUnion passes).card ≤
    65535*(2^510*(16*(2^510)/1023)^2)+(CommonPredecessorTail.exceptional (2^510)).card := by
  have bound : 65536≤X := by decide +kernel
  have h := menu_count (Icc 2 65536) (B:=16) (T:=2^510) (by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp ha
    exact ⟨lo,hi.trans (by decide),hi.trans bound⟩)
  rwa [Nat.card_Icc,show 65536+1-2=65535 by decide] at h

/-- Even allowing all bases from two through 65,536 on each input, fewer
than one in 2^485 eligible products has a passing base in the menu. -/
theorem all_small_bases :
    2^485*((Icc 2 65536).biUnion passes).card < eligible.card :=
  normalize_menu (s:=((Icc 2 65536).biUnion passes).card)
    (t:=(CommonPredecessorTail.exceptional (2^510)).card) (n:=eligible.card) fixed_menu_count
    (tail_eq (k:=509) (m:=510) (by decide)) ChebyshevPrimeSample.eligible_count

end PrimeFactors.FixedBaseFermatPassPopulation
