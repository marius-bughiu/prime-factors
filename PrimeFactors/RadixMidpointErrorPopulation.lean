import PrimeFactors.RadixMiddleWindow
import PrimeFactors.ClippedRadixPopulation

/-! Simultaneous sensitivity bound for all halfway-digit perturbations in a
radius J. Both the radix and the offset may depend on the full product. -/
namespace PrimeFactors.RadixMidpointErrorPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct
open scoped Classical
open private PrimeFactors.ClippedRadixPopulation.geometric PrimeFactors.ClippedRadixPopulation.upper_width
  PrimeFactors.ClippedRadixPopulation.codes from PrimeFactors.ClippedRadixPopulation
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- One oriented success, with an integer middle digit at distance at most J
from the floored midpoint, still inside the closed interval [0,S]. -/
def Separates (p q B J : ℕ) : Prop := ∃ u : ℕ, u≤middle B (p*q) ∧
  u≤middle B (p*q)/2+J ∧ middle B (p*q)/2≤u+J ∧ p∣high B (p*q)*B+u

def Admits (p q J : ℕ) : Prop := ∃ k : ℕ, 0<k ∧ 0<high (2^k) (p*q) ∧
  (Separates p q (2^k) J ∨ Separates q p (2^k) J)

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z => Admits z.1 z.2 J

private theorem unique_digit {p q B c u : ℕ} (bp : 0<B) (small : B≤p) (cq : q/B=c)
    (inside : u≤middle B (p*q)) (dv : p∣high B (p*q)*B+u) : u=(p*c)%B := by
  have t := RadixMiddleWindow.forced bp small inside dv
  have ub := inside.trans_lt (Nat.mod_lt _ bp)
  rw [←cq,←t,Nat.mul_comm (high B (p*q)) B,Nat.mul_add_mod,Nat.mod_eq_of_lt ub]

/-- The companion primes for a fixed p, quotient and radix lie in fewer than
4J+2 units of one another, even without any assumption about primality. -/
theorem span {p q v B J : ℕ} (bp : 0<B) (small : B≤p) (same : q/B=v/B)
    (hq : Separates p q B J) (hv : Separates p v B J) : v<q+(4*J+2) := by
  obtain ⟨u,iq,lq,hq,dq⟩ := hq
  obtain ⟨w,iv,lv,hv,dv⟩ := hv
  have ux := unique_digit bp small same iq dq
  have wx := unique_digit bp small rfl iv dv
  have eq : w=u := wx.trans ux.symm
  rw [eq] at iv lv hv dv
  have Q := RadixMiddleWindow.partner bp small iq dq
  have V := RadixMiddleWindow.partner bp small iv dv
  have step : middle B (p*v)-u≤middle B (p*q)-u+(4*J+1) := by omega
  have rect := Nat.mul_le_mul_right B step
  rw [Nat.add_mul] at rect
  have lowv : low B (p*v)<B := Nat.mod_lt _ bp
  have qeq := Nat.div_add_mod q B
  have veq := Nat.div_add_mod v B
  rw [same] at qeq
  by_contra! diff
  have d : q%B + (4*J+2) ≤ v%B := by omega
  have gap := Nat.mul_le_mul_left p d
  rw [Nat.mul_add] at gap
  have scale := Nat.mul_le_mul_left (4*J+2) small
  rw [show (4*J+2)*B=(4*J+1)*B+B by ring,Nat.mul_comm (4*J+2) p] at scale
  omega

private noncomputable def companions (p B J c : ℕ) : Finset ℕ :=
  (Ico X (2*X)).filter fun q => q/B=c ∧ q%2=1 ∧ Separates p q B J

private theorem companions_card {p B J c : ℕ} (bp : 0<B) (small : B≤p) :
    (companions p B J c).card≤2*J+1 := by
  let C := companions p B J c
  rcases C.eq_empty_or_nonempty with empty|ne
  · change C.card≤_
    simp [empty]
  let m := C.min' ne
  have props {q : ℕ} (h : q∈C) : q/B=c ∧ q%2=1 ∧ Separates p q B J := (mem_filter.mp h).2
  obtain ⟨cm,om,hm⟩ := props (C.min'_mem ne)
  have cap := card_le_card_of_injOn (s:=C) (t:=range (2*J+1)) (fun q => q/2-m/2)
  refine cap (fun q h => ?_) (fun x hx y hy eq => ?_) |>.trans_eq (card_range _)
  · obtain ⟨cq,oq,hq⟩ := props h
    have reach := span bp small (cm.trans cq.symm) hm hq
    apply mem_range.mpr
    omega
  · obtain ⟨_,ox,_⟩ := props hx
    obtain ⟨_,oy,_⟩ := props hy
    have lx : m≤x := C.min'_le x hx
    have ly : m≤y := C.min'_le y hy
    dsimp only at eq
    omega

private noncomputable def atWidth (J j : ℕ) : Finset (ℕ×ℕ) :=
  (PrimeFactors.ClippedRadixPopulation.codes j).biUnion fun pc =>
    (companions pc.1 (2^(1024-j)) J pc.2).image (fun q => (pc.1,q))

attribute [local irreducible] PrimeFactors.ClippedRadixPopulation.codes companions atWidth

private theorem width_card {j : ℕ} (J : ℕ) (lo : 0<j) : (atWidth J j).card≤(X*2^j)*(2*J+1) := by
  have size (pc : ℕ×ℕ) (h : pc∈PrimeFactors.ClippedRadixPopulation.codes j) :
      ((companions pc.1 (2^(1024-j)) J pc.2).image (fun q => (pc.1,q))).card≤2*J+1 := by
    simp only [PrimeFactors.ClippedRadixPopulation.codes,mem_product,mem_Ico,mem_range] at h
    have sm : 2^(1024-j)≤X := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
    exact card_image_le.trans (companions_card (Nat.two_pow_pos _) (sm.trans h.1.1))
  have ct := card_biUnion_le_card_mul (PrimeFactors.ClippedRadixPopulation.codes j) _ _ size
  have sz : (PrimeFactors.ClippedRadixPopulation.codes j).card = X*2^j := by
    rw [PrimeFactors.ClippedRadixPopulation.codes,card_product,Nat.card_Ico,card_range,show 2*X-X=X by omega]
  simpa only [atWidth,sz] using ct

private noncomputable def pool (J : ℕ) : Finset (ℕ×ℕ) := (Icc 1 512).biUnion (atWidth J)

private theorem pool_card (J : ℕ) : (pool J).card≤(X*2^513)*(2*J+1) := by
  calc
    (pool J).card ≤ ∑ j ∈ Icc 1 512, (atWidth J j).card := card_biUnion_le
    _ ≤ ∑ j ∈ Icc 1 512, (X*2^j)*(2*J+1) := sum_le_sum (fun j h => width_card J (mem_Icc.mp h).1)
    _ ≤ ∑ j ∈ range 513, (X*2^j)*(2*J+1) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro j h
        exact mem_range.mpr (by have := (mem_Icc.mp h).2; omega)
      · intros; exact Nat.zero_le _
    _ = (X*∑ j ∈ range 513, 2^j)*(2*J+1) := by rw [←sum_mul,←mul_sum]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by have := PrimeFactors.ClippedRadixPopulation.geometric 513; omega))

private theorem member {p q k J : ℕ} (pp : p∈Ico X (2*X)) (qp : q∈Ico X (2*X))
    (prime : q.Prime) (kp : 0<k) (km : k≤1023) (hit : Separates p q (2^k) J) : (p,q)∈pool J := by
  have bp := Nat.two_pow_pos k
  have sm : 2^k≤p := (Nat.pow_le_pow_right (by decide : 0<2) km).trans (mem_Ico.mp pp).1
  have large := (mem_Ico.mp qp).1
  have gt : 2<X := by decide +kernel
  have modpos : 0<q%2^k := by
    by_contra! h
    have two : 2∣q := (dvd_pow_self 2 kp.ne').trans (Nat.dvd_of_mod_eq_zero (by omega))
    rcases (Nat.dvd_prime prime).mp two with eq|eq <;> omega
  have lower : 512≤k := by
    obtain ⟨u,inside,_,_,dv⟩ := hit
    have h := (mem_Ico.mp pp).1.trans_lt ((Nat.le_mul_of_pos_right p modpos).trans_lt
      (RadixMiddleWindow.remainder_bound bp sm inside dv))
    rw [←pow_mul] at h
    change 2^1023 < 2^(k*2) at h
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h
    omega
  let j := 1024-k
  rw [pool,mem_biUnion]
  refine ⟨j,mem_Icc.mpr ⟨by dsimp [j]; omega,by dsimp [j]; omega⟩,?_⟩
  rw [atWidth,mem_biUnion,show 1024-j=k by dsimp [j]; omega]
  have cq : q/2^k<2^j := by
    apply (Nat.div_lt_iff_lt_mul bp).mpr
    rw [←pow_add,show j+k=1024 by dsimp [j]; omega]
    exact (mem_Ico.mp qp).2.trans_eq (by decide +kernel)
  refine ⟨(p,q/2^k),?_,mem_image.mpr ⟨q,?_,rfl⟩⟩
  · rw [PrimeFactors.ClippedRadixPopulation.codes,mem_product]
    exact ⟨pp,mem_range.mpr cq⟩
  · rw [companions,mem_filter]
    exact ⟨qp,rfl,Nat.odd_iff.mp (prime.odd_of_ne_two (by omega)),hit⟩

attribute [local irreducible] hits eligible primes pool

/-- The numerator grows at most linearly in the permitted midpoint error,
including every radix and either possible prime divisor on the same pair. -/
theorem capacity (J : ℕ) : (hits J).card≤2^1537*(2*J+1) := by
  classical
  have sub : hits J⊆pool J ∪ (pool J).image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨elig,k,kp,hp,dv⟩ := h
    rw [eligible,sample,mem_filter] at elig
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp elig.1
    rw [primes,mem_filter] at P Q
    have hi := PrimeFactors.ClippedRadixPopulation.upper_width (mem_Ico.mp P.1).2 (mem_Ico.mp Q.1).2 hp
    rcases dv with pd|qd
    · exact mem_union_left _ (member P.1 Q.1 Q.2 kp hi pd)
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),member Q.1 P.1 P.2 kp hi qd,rfl⟩)
  calc
    (hits J).card ≤ _ := card_le_card sub
    _ ≤ (pool J).card+((pool J).image Prod.swap).card := card_union_le ..
    _ ≤ (X*2^513)*(2*J+1)+(X*2^513)*(2*J+1) := Nat.add_le_add (pool_card _) (card_image_le.trans (pool_card _))
    _ = 2^1537*(2*J+1) := by rw [←Nat.add_mul,show X*2^513+X*2^513=2^1537 by decide +kernel]

/-- All offsets of magnitude at most 2¹²⁸, simultaneously. -/
theorem fraction : 2^355*(hits (2^128)).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^355) (capacity (2^128)))).trans_lt
    ((by decide +kernel : 21000000*(2^355*(2^1537*(2*2^128+1)))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.RadixMidpointErrorPopulation
