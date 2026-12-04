import PrimeFactors.ClippedRadixCarry
import PrimeFactors.ChebyshevPrimeSample

/-! Count successes of the negative-discriminant branch across all binary radices
on uniformly selected distinct 1024-bit primes conditioned on 2048-bit products. -/
namespace PrimeFactors.ClippedRadixPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct ClippedRadixCarry
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
open scoped Classical

/-- At least one prime divides the raw candidate at a negative discriminant and
positive high coefficient. The exponent may depend on the entire product. -/
def Admits (p q : ℕ) : Prop := ∃ k : ℕ, 0<k ∧ 0<high (2^k) (p*q) ∧
  negative (2^k) (p*q) ∧ (p∣candidate (2^k) (p*q) ∨ q∣candidate (2^k) (p*q))

noncomputable def clippedHits : Finset (ℕ×ℕ) := by
  classical exact eligible.filter fun z => Admits z.1 z.2

/-- Given the dividing prime and the quotient of the other prime, the high
coefficient is already determined. -/
theorem high_forced {p q B : ℕ} (bp : 0<B) (small : B≤p) (neg : negative B (p*q))
    (dv : p∣candidate B (p*q)) : high B (p*q)=p*(q/B)/B := by
  rw [←forced bp small neg dv,candidate_eq neg,clipped,Nat.add_comm,
    Nat.add_mul_div_right _ _ bp,Nat.div_eq_of_lt (by
      exact (Nat.div_le_self _ 2).trans_lt (Nat.mod_lt _ bp)),zero_add]

/-- The nonzero companion remainder must satisfy a strict product bound. -/
theorem remainder_bound {p q B : ℕ} (bp : 0<B) (small : B≤p) (neg : negative B (p*q))
    (dv : p∣candidate B (p*q)) : p*(q%B)<B*B := by
  have hu := (sandwich (N:=p*q) bp).2
  rw [←candidate_eq neg,forced bp small neg dv,Nat.add_mul] at hu
  have exp : p*q = p*(q/B)*B+p*(q%B) := by
    rw [Nat.mul_assoc,←Nat.mul_add,Nat.mul_comm (q/B) B,Nat.div_add_mod]
  omega

private theorem equal_companions {p B c A u v : ℕ} (small : B≤p)
    (hu : window p c A B (u%B)) (hv : window p c A B (v%B))
    (cu : u/B=c) (cv : v/B=c) (ou : u%2=1) (ov : v%2=1) : u=v := by
  have close := consecutive small hu hv
  have reverse := consecutive small hv hu
  have ueq := Nat.div_add_mod u B
  have veq := Nat.div_add_mod v B
  rw [cu] at ueq
  rw [cv] at veq
  omega

private noncomputable def companions (p B c : ℕ) : Finset ℕ := by
  classical exact (Ico X (2*X)).filter fun q => q/B=c ∧ q%2=1 ∧
    negative B (p*q) ∧ p∣candidate B (p*q)

/-- For a fixed dividing prime, radix and companion quotient, there is at most
one odd companion. Both unknown high coefficients must agree by high_forced. -/
private theorem companions_card {p B c : ℕ} (bp : 0<B) (small : B≤p) :
    (companions p B c).card≤1 := by
  apply card_le_one.mpr
  intro u hu v hv
  rw [companions,mem_filter] at hu hv
  obtain ⟨_,cu,ou,nu,du⟩ := hu
  obtain ⟨_,cv,ov,nv,dv⟩ := hv
  have U := (dvd_iff bp small nu).mp du
  have V := (dvd_iff bp small nv).mp dv
  rw [high_forced bp small nu du,cu] at U
  rw [high_forced bp small nv dv,cv] at V
  exact equal_companions small U V cu cv ou ov

private noncomputable def codes (j : ℕ) : Finset (ℕ×ℕ) := (Ico X (2*X)) ×ˢ range (2^j)

/-- j=1024−k. The full range of possible companion quotients has length 2^j. -/
private noncomputable def oneSide (j : ℕ) : Finset (ℕ×ℕ) :=
  (codes j).biUnion fun pc =>
    (companions pc.1 (2^(1024-j)) pc.2).image (fun q => (pc.1,q))

attribute [local irreducible] codes companions oneSide

private theorem oneSide_card {j : ℕ} (lo : 0<j) : (oneSide j).card≤X*2^j := by
  have size (pc : ℕ×ℕ) (h : pc∈codes j) :
      ((companions pc.1 (2^(1024-j)) pc.2).image (fun q => (pc.1,q))).card≤1 := by
    simp only [codes,mem_product,mem_Ico,mem_range] at h
    have sm : 2^(1024-j)≤X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    exact card_image_le.trans (companions_card (Nat.two_pow_pos _) (sm.trans h.1.1))
  have ct := card_biUnion_le_card_mul (codes j) _ 1 size
  have code_card : (codes j).card = X*2^j := by
    rw [codes,card_product,Nat.card_Ico,card_range,show 2*X-X=X by omega]
  rw [code_card,mul_one] at ct
  simpa only [oneSide] using ct

private noncomputable def pool : Finset (ℕ×ℕ) := (Icc 1 512).biUnion oneSide

private theorem geometric (n : ℕ) : (∑ j ∈ range n, (2:ℕ)^j) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

private theorem pool_card : pool.card ≤ X*2^513 := by
  calc
    pool.card ≤ ∑ j ∈ Icc 1 512, (oneSide j).card := card_biUnion_le
    _ ≤ ∑ j ∈ Icc 1 512, X*2^j := sum_le_sum (fun j h => oneSide_card (mem_Icc.mp h).1)
    _ ≤ ∑ j ∈ range 513, X*2^j := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j h
        exact mem_range.mpr (by have := (mem_Icc.mp h).2; omega)
      · intros; exact Nat.zero_le _
    _ = X*∑ j ∈ range 513, 2^j := (mul_sum ..).symm
    _ ≤ X*2^513 := Nat.mul_le_mul_left _ (by have := geometric 513; omega)

private theorem upper_width {p q k : ℕ} (pu : p<2*X) (qu : q<2*X)
    (hp : 0<high (2^k) (p*q)) : k≤1023 := by
  have top : 2*X=2^1024 := by decide +kernel
  rw [top] at pu qu
  have nupper := Nat.mul_lt_mul_of_lt_of_le pu qu.le (Nat.two_pow_pos 1024)
  rw [←pow_add] at nupper
  have lo : (2^k)^2≤p*q := Nat.le_of_not_gt (fun h => by
    rw [high,Nat.div_eq_of_lt h] at hp; omega)
  rw [←pow_mul] at lo
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lo.trans_lt nupper)
  omega

private theorem member {p q k : ℕ} (pp : p∈Ico X (2*X)) (qp : q∈Ico X (2*X))
    (prime : q.Prime) (kp : 0<k) (hm : k≤1023) (neg : negative (2^k) (p*q))
    (dv : p∣candidate (2^k) (p*q)) : (p,q)∈pool := by
  have bp := Nat.two_pow_pos k
  have sm : 2^k≤p := (Nat.pow_le_pow_right (by decide : 0<2) hm).trans (mem_Ico.mp pp).1
  have modpos : 0<q%2^k := by
    by_contra! h
    have two : 2∣q := (dvd_pow_self 2 kp.ne').trans (Nat.dvd_of_mod_eq_zero (by omega))
    have big := (mem_Ico.mp qp).1
    have c : 2<X := by decide +kernel
    rcases (Nat.dvd_prime prime).mp two with eq|eq <;> omega
  have lower : 512≤k := by
    have h := (mem_Ico.mp pp).1.trans_lt ((Nat.le_mul_of_pos_right p modpos).trans_lt
      (remainder_bound bp sm neg dv))
    rw [←pow_add] at h
    change 2^1023 < 2^(k+k) at h
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
    omega
  let j := 1024-k
  rw [pool,mem_biUnion]
  refine ⟨j,mem_Icc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩,?_⟩
  rw [oneSide,mem_biUnion]
  have back : 1024-j=k := by dsimp [j]; omega
  rw [back]
  have cq : q/2^k<2^j := by
    apply (Nat.div_lt_iff_lt_mul bp).mpr
    rw [←pow_add,show j+k=1024 by dsimp [j]; omega]
    exact (mem_Ico.mp qp).2.trans_eq (by decide +kernel)
  refine ⟨(p,q/2^k),?_,mem_image.mpr ⟨q,?_,rfl⟩⟩
  · rw [codes,mem_product]
    exact ⟨pp,mem_range.mpr cq⟩
  rw [companions,mem_filter]
  have gt := (mem_Ico.mp qp).1
  have two : 2<X := by decide +kernel
  have odd := prime.odd_of_ne_two (by omega)
  exact ⟨qp,rfl,Nat.odd_iff.mp odd,neg,dv⟩

attribute [local irreducible] clippedHits eligible primes pool

/-- Include successes in either orientation, allowing the two sets to overlap. -/
theorem capacity : clippedHits.card≤2^1537 := by
  classical
  have sub : clippedHits⊆pool ∪ pool.image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [clippedHits,mem_filter] at h
    obtain ⟨elig,k,kp,hp,neg,dv⟩ := h
    rw [eligible,sample,mem_filter] at elig
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp elig.1
    rw [primes,mem_filter] at P Q
    have hi := upper_width (mem_Ico.mp P.1).2 (mem_Ico.mp Q.1).2 hp
    rcases dv with pd|qd
    · exact mem_union_left _ (member P.1 Q.1 Q.2 kp hi neg pd)
    · rw [Nat.mul_comm p q] at neg qd
      exact mem_union_right _ (mem_image.mpr ⟨(q,p),member Q.1 P.1 P.2 kp hi neg qd,rfl⟩)
  calc
    clippedHits.card ≤ _ := card_le_card sub
    _ ≤ pool.card+(pool.image Prod.swap).card := card_union_le ..
    _ ≤ X*2^513+X*2^513 := Nat.add_le_add pool_card (card_image_le.trans pool_card)
    _ = 2^1537 := by decide +kernel

/-- Fraction of eligible pairs with clipping success at any dyadic radix. -/
theorem fraction : 2^484*clippedHits.card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^484) capacity)).trans_lt
    ((by decide +kernel : 21000000*(2^484*2^1537)≤2^2046).trans_lt ChebyshevPrimeSample.eligible_count)

end PrimeFactors.ClippedRadixPopulation
