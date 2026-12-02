import PrimeFactors.PrimitiveQuadraticPowerMenu
import PrimeFactors.FrobeniusFixedCounts

/-! Exact equivalence classes for positive exponents when an observation
records which powers coincide at a prime or the gcd of their difference. -/
namespace PrimeFactors.PowerCollisionEquivalence

open MixedPrefixSample Finset AffinePowerLocalPopulation
open private prime_props eligible_props from PrimeFactors.SingleBasePopulation

/-- The complete partition of residues into equal-power classes. -/
def Same (p e f : ℕ) := ∀ x y : ZMod p, x^e=y^e ↔ x^f=y^f

private theorem ratio_test {p : ℕ} (pp : p.Prime) {x y : ZMod p} (xn : x≠0) (yn : y≠0)
    (e : ℕ) : letI : Fact p.Prime := ⟨pp⟩
    let r := Units.mk0 x xn / Units.mk0 y yn
    x^e=y^e ↔ orderOf r ∣ (p-1).gcd e := by
  letI : Fact p.Prime := ⟨pp⟩
  let r := Units.mk0 x xn / Units.mk0 y yn
  have ord : orderOf r ∣ p-1 := (Nat.prime_iff_card_units _).mp pp ▸ orderOf_dvd_card
  have poweq : r^e=1 ↔ x^e=y^e := by simp [r,div_pow,Units.ext_iff,div_eq_one_iff_eq (pow_ne_zero _ yn)]
  change _ ↔ orderOf r∣_
  rw [←poweq,←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]
  exact ⟨fun h => ⟨ord,h⟩,And.right⟩

/-- At a prime the gcd with its predecessor is a complete invariant. This
includes the zero residue, hence both exponents must be positive. -/
theorem same_iff {p e f : ℕ} (pp : p.Prime) (ep : 0<e) (fp : 0<f) :
    Same p e f ↔ (p-1).gcd e=(p-1).gcd f := by
  letI : Fact p.Prime := ⟨pp⟩
  let G := (ZMod p)ˣ
  constructor
  · intro equiv
    have ker : (univ.filter (fun x : G => x^e=1))=univ.filter (fun x : G => x^f=1) := by
      ext x; simp only [mem_filter,mem_univ,true_and]
      have side (n : ℕ) : (x : (ZMod p)ˣ)^n=1 ↔ x.val^n=1 := by
        rw [Units.ext_iff]; rfl
      rw [side,side]; simpa only [one_pow] using equiv x.val 1
    have h := congrArg Finset.card ker
    rw [FrobeniusFixedCounts.cyclic_count,FrobeniusFixedCounts.cyclic_count,
      show Fintype.card G=p-1 from (Nat.prime_iff_card_units _).mp pp] at h
    simpa only [Nat.gcd_comm (p-1)] using h
  · intro eq x y
    by_cases xn : x=0
    · by_cases yn : y=0
      · simp [xn,yn]
      · simp [xn,ep.ne',fp.ne',Ne.symm (pow_ne_zero e yn),Ne.symm (pow_ne_zero f yn)]
    by_cases yn : y=0
    · simp [yn,zero_pow ep.ne',zero_pow fp.ne',ep.ne',fp.ne']
    have a := ratio_test pp xn yn e
    have b := ratio_test pp xn yn f
    dsimp only at a b
    exact a.trans ((eq ▸ b).symm)

private theorem gcd_prime {p z w : ℕ} (pp : p.Prime) (same : p∣z ↔ p∣w) : z.gcd p=w.gcd p := by
  by_cases hit : p∣z
  · rw [Nat.gcd_eq_right_iff_dvd.mpr hit,Nat.gcd_eq_right_iff_dvd.mpr (same.mp hit)]
  · rw [(pp.coprime_iff_not_dvd.mpr hit).symm.gcd_eq_one,
      (pp.coprime_iff_not_dvd.mpr (fun h => hit (same.mpr h))).symm.gcd_eq_one]

/-- Matching prime-local partitions preserve the exact divisor on every gcd
observation, from coprime differences through full agreement. -/
theorem gcd_difference {p q e f a b : ℕ} (pp : p.Prime) (qp : q.Prime) (distinct : p≠q)
    (le : b≤a) (pe : Same p e f) (qe : Same q e f) :
    (a^e-b^e).gcd (p*q)=(a^f-b^f).gcd (p*q) := by
  have side {r : ℕ} (rp : r.Prime) (equiv : Same r e f) := gcd_prime (z:=a^e-b^e)
    (w:=a^f-b^f) rp (by
      rw [←Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le e),←Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le f),
        ←ZMod.eq_iff_modEq_nat,←ZMod.eq_iff_modEq_nat,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow]
      exact equiv b a)
  have cop := (Nat.coprime_primes pp qp).mpr distinct
  rw [cop.gcd_mul,cop.gcd_mul,side pp pe,side qp qe]

/-- Prime divisors of an odd prime's predecessor are at most half that
predecessor, apart from the prime two itself. -/
theorem rough_coprime {p t H : ℕ} (pp : p.Prime) (pOdd : p≠2) (cap : p<2*H) (large : 2<H)
    (rough : ∀ r, r.Prime → r∣t → H≤r) : t.Coprime (p-1) := by
  by_contra bad
  obtain ⟨r,rp,rg⟩ := Nat.exists_prime_and_dvd (show t.gcd (p-1)≠1 from bad)
  have lo := rough r rp (rg.trans (Nat.gcd_dvd_left ..))
  obtain ⟨a,ha⟩ := pp.even_sub_one pOdd
  have twice : p-1=2*a := by omega
  have rd := rg.trans (Nat.gcd_dvd_right t (p-1)); rw [twice] at rd
  rcases rp.dvd_mul.mp rd with tiny|half
  · have := Nat.le_of_dvd (by decide : 0<2) tiny; omega
  · have ap : 0<a := by have := pp.one_lt; omega
    have := Nat.le_of_dvd ap half; omega

attribute [local irreducible] eligible hitProducts

/-- The common multiplier may depend on the input. It can be discarded when
its prime divisors are all at least the lower endpoint of the prime band. -/
theorem rough_multiplier {p e t : ℕ} (pm : p∈primes) (ep : 0<e) (tp : 0<t)
    (rough : ∀ r, r.Prime → r∣t → X≤r) : Same p (t*e) e := by
  obtain ⟨range,pp⟩ := mem_filter.mp pm
  obtain ⟨lo,cap⟩ := mem_Ico.mp range
  have large : 2<X := by decide +kernel
  apply (same_iff pp (Nat.mul_pos tp ep) ep).mpr
  exact (rough_coprime pp (by omega) cap large rough).gcd_mul_left_cancel_right e

/-- Factor-width information alone certifies every product-power multiplier.
The resulting set of products is identical for every allowed base height. -/
theorem product_powers (E s : ℕ→ℕ) (B : ℕ) :
    hitProducts (fun n => n^(s n)*E n) B=hitProducts E B := by
  classical
  ext z
  have side {p q : ℕ} (pm : p∈primes) (qm : q∈primes) :
      Same p ((p*q)^s (p*q)*E (p*q)) (E (p*q)) := by
    obtain ⟨_,_,pp⟩ := prime_props pm
    obtain ⟨_,_,qp⟩ := prime_props qm
    by_cases zero : E (p*q)=0
    · rw [zero,mul_zero]; exact fun _ _ => Iff.rfl
    have npos := Nat.mul_pos pp.pos qp.pos
    apply (same_iff pp (Nat.mul_pos (pow_pos npos _) (Nat.pos_of_ne_zero zero)) (Nat.pos_of_ne_zero zero)).mpr
    have cop : (p*q).Coprime (p-1) := Nat.coprime_mul_iff_left.mpr
      ⟨PrimitiveQuadraticPowerMenu.partner_unit pm pm,PrimitiveQuadraticPowerMenu.partner_unit pm qm⟩
    exact (cop.pow_left _).gcd_mul_left_cancel_right _
  simp only [hitProducts,mem_filter]; apply and_congr_right; intro el
  obtain ⟨pm,qm,_⟩ := eligible_props el
  have localEq {r a b n t e : ℕ} (h : Same r (n^t*e) e) :
      a^(n^t*e) ≡ b^(n^t*e) [MOD r] ↔ a^e ≡ b^e [MOD r] := by
    simp only [←ZMod.eq_iff_modEq_nat,Nat.cast_pow]; exact h a b
  have left := side pm qm
  have right := side qm pm; rw [Nat.mul_comm z.2 z.1] at right
  simp only [localEq left,localEq right]

end PrimeFactors.PowerCollisionEquivalence
