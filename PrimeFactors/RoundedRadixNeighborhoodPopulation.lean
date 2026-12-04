import PrimeFactors.RadixMiddleWindow
import PrimeFactors.RadixSmallCompanion
import PrimeFactors.RawRadixAcceptance
import PrimeFactors.ClippedRadixPopulation

/-! # Varying the middle coefficient at a nonnegative discriminant

All upward changes through the observed middle digit are allowed, as are
downward changes by at most J. A dividing prime forces the companion's low
block into a short interval, simultaneously over all these labels. -/
namespace PrimeFactors.RoundedRadixNeighborhoodPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct
open private PrimeFactors.ClippedRadixPopulation.upper_width from PrimeFactors.ClippedRadixPopulation
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The width and the perturbed middle coefficient can both depend on
the product. The one-sided distance includes the symmetric J-neighborhood. -/
def Admits (J p q : ℕ) : Prop := ∃ k u : ℕ,
  let B := 2^k
  let n := p*q
  0<k ∧ 0<high B n ∧ 4*high B n*low B n≤(middle B n)^2 ∧ u≤middle B n ∧
    cross B n≤u+J ∧ (p∣high B n*B+u ∨ q∣high B n*B+u)

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z => Admits J z.1 z.2

private theorem product_bound {p q : ℕ} (pu : p<2*X) (qu : q<2*X) : p*q<2^2048 := by
  have top : 2*X=(2:ℕ)^1024 := by decide +kernel
  rw [top] at pu qu
  exact (Nat.mul_lt_mul_of_lt_of_le pu qu.le (Nat.two_pow_pos _)).trans_eq (pow_add ..).symm

private theorem end_bound {B n : ℕ} (bp : 0<B) (ap : 0<high B n) :
    high B n * low B n < n/B := by
  have sl : low B n < B := Nat.mod_lt _ bp
  rw [RadixMiddleWindow.quotient]
  exact (Nat.mul_lt_mul_of_pos_left sl ap).trans_le (Nat.le_add_right ..)

/-- For either orientation, the companion low block has fewer than
2^(k−339) choices. The first possible binary width is 512. -/
theorem low_block {p q J k u : ℕ} (budget : J≤2^682)
    (pp : p∈Ico X (2*X)) (qp : q∈Ico X (2*X)) (odd : Odd q)
    (kp : 0<k) (ap : 0<high (2^k) (p*q))
    (nonneg : 4*high (2^k) (p*q)*low (2^k) (p*q)≤(middle (2^k) (p*q))^2)
    (inside : u≤middle (2^k) (p*q)) (near : cross (2^k) (p*q)≤u+J)
    (dv : p∣high (2^k) (p*q)*2^k+u) :
    512≤k ∧ k≤1023 ∧ q%2^k<2^(k-339) := by
  let B := 2^k
  let n := p*q
  let A := high B n
  let C := low B n
  let S := middle B n
  have bp : 0<B := Nat.two_pow_pos k
  obtain ⟨pl,pu⟩ := mem_Ico.mp pp
  obtain ⟨_,qu⟩ := mem_Ico.mp qp
  have km := PrimeFactors.ClippedRadixPopulation.upper_width pu qu ap
  have pb : B≤p := (Nat.pow_le_pow_right (by decide : 0<2) km).trans pl
  have dp : 0<q%B := RawRadixAcceptance.low_positive odd kp
  have small : p*(q%B)<B^2 := RadixMiddleWindow.remainder_bound bp pb inside dv
  have low : 512≤k := by
    have below := pl.trans_lt ((Nat.le_mul_of_pos_right p dp).trans_lt small)
    change 2^1023 < ((2:ℕ)^k)^2 at below
    rw [←pow_mul] at below
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp below
    omega
  refine ⟨low,km,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=X)
  have first : X*(q%B)≤p*(q%B) := Nat.mul_le_mul_right _ pl
  by_cases narrow : k≤682
  · refine (first.trans_lt small).trans_le ?_
    change ((2:ℕ)^k)^2 ≤ 2^1023 * 2^(k-339)
    rw [←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · have hb : n/B < 2^1365 := by
      apply (Nat.div_lt_iff_lt_mul bp).mpr
      change p*q < 2^1365*2^k
      rw [←pow_add]
      exact (product_bound pu qu).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have root : (A*C).sqrt < 2^683 := Nat.sqrt_lt'.mpr
      (((end_bound bp ap).trans hb).trans_le (by decide +kernel : (2:ℕ)^1365≤(2^683)^2))
    have cap : S-u+1≤2^684 := by
      have corr : S-u≤(A*C).sqrt+J := RadixSmallCompanion.corrected_of_le nonneg near
      have ctrl : (2:ℕ)^683 + 2^682 ≤ 2^684 := by decide +kernel
      omega
    have co : C < B := Nat.mod_lt _ bp
    calc
      X*(q%B) ≤ p*(q%B) := first
      _ = (S-u)*B+C := RadixMiddleWindow.partner bp pb inside dv
      _ < (S-u)*B+B := Nat.add_lt_add_left co _
      _ = (S-u+1)*B := by ring
      _ ≤ 2^684*B := Nat.mul_le_mul_right _ cap
      _ = X*2^(k-339) := by
        change (2:ℕ)^684*2^k=2^1023*2^(k-339)
        rw [←pow_add,←pow_add]
        congr 1
        omega

private noncomputable def companions (k : ℕ) :=
  ((range (2^(1024-k))) ×ˢ (range (2^(k-339)))).image
    (fun z : ℕ×ℕ => z.1*2^k+z.2)

private theorem block_card {k : ℕ} (lo : 512≤k) (hi : k≤1023) :
    (companions k).card≤2^685 := by
  rw [companions]
  refine card_image_le.trans_eq ?_
  rw [card_product,card_range,card_range,←pow_add]
  congr 1
  omega

private noncomputable def oneSide : Finset (ℕ×ℕ) :=
  (Icc 512 1023).biUnion fun k => Ico X (2*X) ×ˢ companions k

attribute [local irreducible] companions oneSide hits eligible primes

private theorem side_card : oneSide.card≤2^1717 := by
  have each (k) (hk : k∈Icc 512 1023) : (Ico X (2*X) ×ˢ companions k).card≤X*2^685 := by
    rw [card_product,Nat.card_Ico,show 2*X-X=X by omega]
    exact Nat.mul_le_mul_left _ (block_card (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  rw [oneSide]
  exact (card_biUnion_le_card_mul _ _ _ each).trans_eq (by rw [Nat.card_Icc]; decide +kernel)

private theorem side_mem {p q k : ℕ} (pp : p∈Ico X (2*X)) (qu : q<2*X)
    (wl : 512≤k) (wh : k≤1023) (rem : q%2^k<2^(k-339)) : (p,q)∈oneSide := by
  have quot : q/2^k<2^(1024-k) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
    exact qu.trans_eq (by decide +kernel)
  rw [oneSide,mem_biUnion]
  refine ⟨k,mem_Icc.mpr ⟨wl,wh⟩,mem_product.mpr ⟨pp,?_⟩⟩
  rw [companions,mem_image]
  exact ⟨(q/2^k,q%2^k),mem_product.mpr ⟨mem_range.mpr quot,mem_range.mpr rem⟩,
    Nat.div_add_mod' q (2^k)⟩

theorem capacity {J : ℕ} (budget : J≤2^682) : (hits J).card≤2^1718 := by
  have sub : hits J ⊆ oneSide ∪ oneSide.image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨elig,k,u,kp,ap,nn,inside,near,dv⟩ := h
    rw [eligible,sample,mem_filter] at elig
    obtain ⟨pm,qm,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp elig.1
    rw [primes,mem_filter] at pm qm
    have xl : 2<X := by decide +kernel
    have po := pm.2.odd_of_ne_two (xl.trans_le (mem_Ico.mp pm.1).1).ne'
    have qo := qm.2.odd_of_ne_two (xl.trans_le (mem_Ico.mp qm.1).1).ne'
    rcases dv with pd|qd
    · obtain ⟨wl,wh,rem⟩ := low_block budget pm.1 qm.1 qo kp ap nn inside near pd
      exact mem_union_left _ (side_mem pm.1 (mem_Ico.mp qm.1).2 wl wh rem)
    · rw [Nat.mul_comm p q] at ap nn inside near qd
      obtain ⟨wl,wh,rem⟩ := low_block budget qm.1 pm.1 po kp ap nn inside near qd
      exact mem_union_right _ (mem_image.mpr
        ⟨(q,p),side_mem qm.1 (mem_Ico.mp pm.1).2 wl wh rem,rfl⟩)
  calc
    (hits J).card ≤ _ := card_le_card sub
    _ ≤ oneSide.card + (oneSide.image Prod.swap).card := card_union_le ..
    _ ≤ 2^1717+2^1717 := Nat.add_le_add side_card (card_image_le.trans side_card)
    _ = 2^1718 := by decide +kernel

/-- Uniform distinct 1024-bit primes conditioned on an actual 2048-bit
product. Even the union of all permitted widths and labels has this bound. -/
theorem fraction {J : ℕ} (budget : J≤2^682) : 2^303*(hits J).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^303) (capacity budget))).trans_lt
    ((by decide +kernel : 21000000*(2^303*2^1718)≤2^2046).trans_lt ChebyshevPrimeSample.eligible_count)

theorem radius_128 : 2^303*(hits (2^128)).card<eligible.card :=
  fraction (by decide +kernel)

end PrimeFactors.RoundedRadixNeighborhoodPopulation
