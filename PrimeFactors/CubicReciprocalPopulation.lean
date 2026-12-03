import PrimeFactors.CubicRootTransport
import PrimeFactors.CubicCoefficientPopulation

/-! CRT converts the symmetric local counts into a square numerator for
the actual two central congruences, with the appropriate sampling denominator. -/
namespace PrimeFactors.CubicReciprocalPopulation

open Finset CubicFixedSpectra CubicCoefficientSampling CubicCoefficientPopulation
open CubicIrreducibleFamily CubicPartnerReadings
open private PrimeFactors.CubicCoefficientSampling.left_cast from PrimeFactors.CubicCoefficientSampling
open scoped Classical

private theorem pool_iff {p : ℕ} [Fact p.Prime] (b : Bool) (r : Row p) :
    r∈pool b p ↔ (b=true → (spectrum r).Nodup) := by
  obtain ⟨a,c,d,eq,_⟩:=CubicFixedSpectra.triple r
  have card : (spectrum r).card=3:=by rw [eq];simp [CubicRootPermutation.roots]
  cases b with
  | false=>simp [pool]
  | true=>
    simp only [pool,if_true,CubicRegularCoefficientCount.regular,mem_filter,mem_univ,true_and,
      forall_const]
    change (spectrum r).toFinset.card=3 ↔ _
    rw [←card,Multiset.toFinset_card_eq_card_iff_nodup]

private theorem observed_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (r s : ℤ) :
    Observed r s (p*q) ↔
      Fixed q (spectrum ((r:ZMod p),(s:ZMod p))) ∧ Fixed p (spectrum ((r:ZMod q),(s:ZMod q))) := by
  have one {a b : ℤ} : moment a b (p*q) ≡ a [ZMOD (p*q:ℕ)] ↔
      moment a b q ≡ a [ZMOD p] ∧ moment a b p ≡ a [ZMOD q] := by
    have A : moment a b (p*q) ≡ moment a b q [ZMOD p] := by
      simpa only [mul_one] using local_index a b (Fact.out : p.Prime) q 1
    have B : moment a b (p*q) ≡ moment a b p [ZMOD q] := by
      simpa only [mul_one,mul_comm q p] using local_index a b (Fact.out : q.Prime) p 1
    rw [Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul (by simpa only [Int.natAbs_natCast] using co :
      (p:ℤ).natAbs.Coprime (q:ℤ).natAbs)]
    exact ⟨fun h=>⟨A.symm.trans h.1,B.symm.trans h.2⟩,fun h=>⟨A.trans h.1,B.trans h.2⟩⟩
  rw [Observed,one,one,readings,readings];tauto

private theorem right_cast {p q : ℕ} [NeZero (p*q)] (co : p.Coprime q) (u : Row (p*q)) :
    (rowCRT co u).2=((u.1.val:ZMod q),(u.2.val:ZMod q)) := by
  let e:=ZMod.chineseRemainder co
  have red (z : ZMod (p*q)) : (e z).2=(z.val:ZMod q):=by
    have h:=congrArg Prod.snd (map_natCast e z.val)
    rwa [ZMod.natCast_zmod_val] at h
  exact Prod.ext (red _) (red _)

private theorem mem_sample {p q : ℕ} (co : p.Coprime q) (L : Finset (Row p)) (R : Finset (Row q))
    (u : Row (p*q)) : u∈sample co L R ↔ (rowCRT co u).1∈L ∧ (rowCRT co u).2∈R := by
  constructor
  · intro h
    obtain ⟨v,hv,eq⟩:=mem_map.mp h
    rw [←eq];simpa only [Equiv.coe_toEmbedding,Equiv.apply_symm_apply] using mem_product.mp hv
  · intro h
    exact mem_map.mpr ⟨rowCRT co u,mem_product.mpr h,(rowCRT co).symm_apply_apply u⟩

/-- Equality of the actual passing set and the CRT product of the
two local fixed-multiset sets, with the same squarefreeness conditioning. -/
theorem draws {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (b : Bool) :
    sample co (pool b p) (pool b q) ∩ tested (p*q)=sample co (localRows p q b) (localRows q p b) := by
  ext u
  have obs:=observed_iff co u.1.val u.2.val
  simp only [Int.cast_natCast] at obs
  rw [←PrimeFactors.CubicCoefficientSampling.left_cast co u,←right_cast co u] at obs
  simp only [mem_inter,mem_sample,pool_iff,tested,mem_filter,mem_univ,true_and,obs,localRows]
  tauto

/-- The measured numerator is a perfect square in both models. -/
theorem counts {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q) (b : Bool) :
    ((sample co (pool b p) (pool b q)) ∩ tested (p*q)).card=(localRows p q b).card^2 := by
  rw [draws,sample_card,←CubicRootTransport.reciprocity (p:=p) (q:=q),sq]

/-- Every distinct-prime product has a square unrestricted pass probability. -/
theorem unrestricted {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    letI : Fact p.Prime:=⟨pp⟩
    rate false (p,q)=(((localRows p q false).card:ℚ)/(p*q:ℕ))^2 := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  simp only [rate,dif_pos (show p.Prime ∧ q.Prime ∧ p≠q from ⟨pp,qp,ne⟩),counts,sample_card,
    pool_card,Bool.false_eq_true,if_false,Nat.cast_pow,Nat.cast_mul]
  ring

/-- With both cubics squarefree the denominator is the product of their
separate squarefree populations. The same square numerator rule applies. -/
theorem conditional {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    letI : Fact p.Prime:=⟨pp⟩
    rate true (p,q)=((localRows p q true).card:ℚ)^2 /
      (((p^2-p+1)*(q^2-q+1):ℕ):ℚ) := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  simp only [rate,dif_pos (show p.Prime ∧ q.Prime ∧ p≠q from ⟨pp,qp,ne⟩),counts,sample_card,
    pool_card,if_true,Nat.cast_pow,Nat.cast_mul]

end PrimeFactors.CubicReciprocalPopulation
