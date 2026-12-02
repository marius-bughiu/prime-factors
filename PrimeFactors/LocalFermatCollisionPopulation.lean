import PrimeFactors.RationalFermatPassPopulation

/-! How often bounded integer arguments have the same public Fermat power
even modulo just one of the two prime factors. -/

namespace PrimeFactors.LocalFermatCollisionPopulation

open Finset MixedPrefixSample RationalFermatPassPopulation
open private largeDivisors divisor_budget cells tail_previous from PrimeFactors.RationalFermatPassPopulation
open private lane lane_mem lane_card from PrimeFactors.CommonPredecessorTail
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation

set_option exponentiation.threshold 8192

noncomputable def hits (a b : ℕ) := eligible.filter fun z =>
  a^(z.1*z.2-1) ≡ b^(z.1*z.2-1) [MOD z.1] ∨ a^(z.1*z.2-1) ≡ b^(z.1*z.2-1) [MOD z.2]

/-- A nontrivial gcd detects precisely the union of both prime-local events. -/
theorem gcd_iff {p q a b e : ℕ} (pp : p.Prime) (qp : q.Prime) (le : b≤a) :
    (p*q).gcd (a^e-b^e) ≠ 1 ↔ a^e ≡ b^e [MOD p] ∨ a^e ≡ b^e [MOD q] := by
  have localEq (m : ℕ) : m ∣ a^e-b^e ↔ a^e ≡ b^e [MOD m] :=
    (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le e)).symm.trans ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩
  change ¬(p*q).Coprime (a^e-b^e) ↔ _
  rw [Nat.coprime_mul_iff_left,pp.coprime_iff_not_dvd,qp.coprime_iff_not_dvd]
  simp only [not_and_or,not_not,localEq]

/-- Exponent reduction at one prime for arbitrary public exponents. -/
theorem reduced_divisor {p a b e : ℕ} (pp : p.Prime) (ua : a.Coprime p)
    (ub : b.Coprime p) (le : b≤a) (hit : a^e ≡ b^e [MOD p]) :
    p ∣ a^((p-1).gcd e)-b^((p-1).gcd e) := by
  letI : NeZero p := ⟨pp.ne_zero⟩
  let u := ZMod.unitOfCoprime a ua / ZMod.unitOfCoprime b ub
  have criterion (j : ℕ) : u^j=1 ↔ a^j ≡ b^j [MOD p] := by
    simp only [u,div_pow,div_eq_one,Units.ext_iff,Units.val_pow_eq_pow_val,
      ZMod.coe_unitOfCoprime,←ZMod.eq_iff_modEq_nat,Nat.cast_pow]
  have card : orderOf u∣p-1 := (Nat.prime_iff_card_units p).mp pp ▸ orderOf_dvd_card
  have order := Nat.dvd_gcd card (orderOf_dvd_of_pow_eq_one ((criterion e).mpr hit))
  exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le _)).mp
    ((criterion _).mp (orderOf_dvd_iff_pow_eq_one.mp order)).symm

/-- Local equality already forces the prime to divide the difference at
the common predecessor gcd, even when the other prime gives different outputs. -/
theorem prime_divides {a b p q : ℕ} (hp : p.Prime) (qp : 0<q) (le : b≤a)
    (ua : a.Coprime p) (ub : b.Coprime p) (pass : a^(p*q-1) ≡ b^(p*q-1) [MOD p]) :
    p ∣ a^((p-1).gcd (q-1)) - b^((p-1).gcd (q-1)) := by
  simpa only [gcd_predecessor_product hp.pos qp] using reduced_divisor hp ua ub le pass

theorem prime_iff {a b p q : ℕ} (hp : p.Prime) (qp : 0<q) (le : b≤a)
    (ua : a.Coprime p) (ub : b.Coprime p) :
    a^(p*q-1) ≡ b^(p*q-1) [MOD p] ↔ p ∣ a^((p-1).gcd (q-1)) - b^((p-1).gcd (q-1)) := by
  refine ⟨prime_divides hp qp le ua ub, fun dvd => ?_⟩
  have eq := ((Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le _)).mpr dvd).symm
  have div : (p-1).gcd (q-1) ∣ p*q-1 := by
    rw [←gcd_predecessor_product hp.pos qp]
    exact Nat.gcd_dvd_right ..
  obtain ⟨k,hk⟩ := div
  simpa only [hk,pow_mul] using eq.pow k

attribute [local irreducible] eligible primes

private theorem small_count {a b B T : ℕ} (bp : 0<b) (ba : b<a) (bits : a≤2^B) (small : a≤X) :
    (hits a b \ CommonPredecessorTail.exceptional T).card ≤ T*(2*(2*B*X/1023)) := by
  let D (d : ℕ) := largeDivisors (a^d-b^d)
  let L (d : ℕ) := lane Nat.succ (2*X) d
  let box (d : ℕ) := (D d ×ˢ L d) ∪ (L d ×ˢ D d)
  have covered : hits a b \ CommonPredecessorTail.exceptional T ⊆ (Icc 1 T).biUnion box := by
    intro z hz
    obtain ⟨hit,notTail⟩ := mem_sdiff.mp hz
    obtain ⟨eligiblePair,test⟩ := mem_filter.mp hit
    obtain ⟨p,q,_⟩ := eligible_props eligiblePair
    obtain ⟨pl,pu,pp⟩ := prime_props p
    obtain ⟨ql,qu,qp⟩ := prime_props q
    let d := (z.1-1).gcd (z.2-1)
    have dp : 0<d := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt pp.one_lt)
    have cap : d≤T := le_of_not_gt fun h => notTail (mem_filter.mpr ⟨eligiblePair,h⟩)
    have cop {v p : ℕ} (vp : 0<v) (bound : v≤X) (h : p.Prime) (large : X≤p-1) : v.Coprime p :=
      (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt vp (by omega))).symm
    have larger {p : ℕ} (hp : p.Prime) (low : X≤p-1) (div : p∣a^d-b^d) : p∈D d :=
      mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,div,(Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ba dp.ne')).ne'⟩,by omega⟩
    have partner {r : ℕ} (rp : r.Prime) (high : r-1≤2*X) (dv : d∣r-1) : r∈L d := by
      simpa only [show (r-1).succ=r by have := rp.pos; omega] using
        lane_mem Nat.succ (Nat.sub_pos_of_lt rp.one_lt) high dp dv
    refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dp,cap⟩,?_⟩
    rcases test with left|right
    · have div := prime_divides pp qp.pos ba.le (cop (bp.trans ba) small pp pl)
        (cop bp (ba.le.trans small) pp pl) left
      exact mem_union_left _ (mem_product.mpr ⟨larger pp pl div, partner qp qu (Nat.gcd_dvd_right ..)⟩)
    · rw [Nat.mul_comm z.1 z.2] at right
      have div := prime_divides qp pp.pos ba.le (cop (bp.trans ba) small qp ql)
        (cop bp (ba.le.trans small) qp ql) right
      rw [Nat.gcd_comm] at div
      exact mem_union_right _ (mem_product.mpr ⟨partner pp pu (Nat.gcd_dvd_left ..),larger qp ql div⟩)
  have side {d : ℕ} (dp : 0<d) : (D d).card * (L d).card ≤ 2*B*X/1023 := by
    have a1 := divisor_budget bp ba bits dp
    have a2 := lane_card Nat.succ (2*X) d
    apply (Nat.le_div_iff_mul_le (by decide : 0<1023)).mpr
    calc
      _ = ((D d).card*1023)*(L d).card := by ring
      _ ≤ (B*d)*(L d).card := Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by decide : 0<1023)).mp a1)
      _ = B*((L d).card*d) := by ring
      _ ≤ B*(2*X) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le dp).mp a2)
      _ = _ := by ring
  calc
    _ ≤ _ := (card_le_card covered).trans card_biUnion_le
    _ ≤ ∑ _ ∈ Icc 1 T, 2*(2*B*X/1023) := by
      apply sum_le_sum
      intro d hd
      have h := card_union_le (D d ×ˢ L d) (L d ×ˢ D d)
      rw [card_product,card_product,mul_comm (L d).card] at h
      exact h.trans (by have := side (mem_Icc.mp hd).1; omega)
    _ = _ := by simp [Nat.card_Icc]

noncomputable def anyPair (B : ℕ) := (ratioMenu B).biUnion fun z => hits z.1 z.2

theorem count (B T : ℕ) (small : 2^B ≤ X) :
    (anyPair B).card ≤ (2^B)^2*(T*(2*(2*B*X/1023))) + (CommonPredecessorTail.exceptional T).card := by
  apply (menu_with_common_tail (ratioMenu B) (fun z => hits z.1 z.2) _ _ ?_).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (cells B)) _)
  intro z hz
  obtain ⟨both,ba⟩ := mem_filter.mp hz
  obtain ⟨a,b⟩ := mem_product.mp both
  exact small_count (mem_Icc.mp b).1 ba (mem_Icc.mp a).2 ((mem_Icc.mp a).2.trans small)

private theorem normalize {s t n C K J V : ℕ} (bound : s≤C+t) (tail : 2^K*t ≤ (2^1023)^2)
    (tailBudget : (2^1023)^2 ≤ 2^K*2^J) (budget : (21000000*2^V)*(C+2^J)≤2^2046)
    (den : 2^2046<21000000*n) : 2^V*s<n := by
  have tc : t≤2^J := Nat.le_of_mul_le_mul_left (tail.trans tailBudget) (pow_pos (by decide) _)
  have h := Nat.mul_le_mul_left (21000000*2^V) (bound.trans (Nat.add_le_add_left tc _))
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  rw [←mul_assoc]
  exact (h.trans budget).trans_lt den

/-- Includes every full collision and every partial collision in this menu. -/
theorem height256 : 2^230*(anyPair 256).card < eligible.card :=
  normalize (K:=255) (J:=1791) (count 256 (2^255) (by decide +kernel))
    (tail_previous (k:=254) (by decide)) (by decide +kernel) (by decide +kernel)
    ChebyshevPrimeSample.eligible_count

theorem height16 : 2^472*(anyPair 16).card < eligible.card :=
  normalize (K:=497) (J:=1549) (count 16 (2^497) (by decide +kernel))
    (tail_previous (k:=496) (by decide)) (by decide +kernel) (by decide +kernel)
    ChebyshevPrimeSample.eligible_count

/-- Distinct public outputs at 3 and 4 on the selected twenty-bit product
agree modulo 541 and differ modulo 991. -/
theorem selected_example : Nat.Prime 541 ∧ Nat.Prime 991 ∧ 541*991=536131 ∧
    (3:ZMod 536131)^536130=97791 ∧ (4:ZMod 536131)^536130=214106 ∧
    Nat.gcd (214106-97791) 536131=541 := by
  refine ⟨by norm_num,by norm_num,by decide,?_,?_,by decide +kernel⟩ <;> reduce_mod_char

end PrimeFactors.LocalFermatCollisionPopulation
