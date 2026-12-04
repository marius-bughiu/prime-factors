import PrimeFactors.ClippedRadixPopulation
import PrimeFactors.NearMultipleResidueCount

/-! Simultaneous negative population bound for positive candidates just below
the leading radix boundary. The prime residue class and the short interval for
its partner must be counted at the same quotient multiplier. -/
namespace PrimeFactors.BelowRadixWindowPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct
open scoped Classical
open private PrimeFactors.ClippedRadixPopulation.upper_width from PrimeFactors.ClippedRadixPopulation
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def Below (p q B J : ℕ) : Prop := ∃ t : ℕ, 0<t ∧ 0<high B (p*q)*B-t ∧
  high B (p*q)*B-t≤J ∧ p∣t

def Admits (p q J : ℕ) : Prop := ∃ k : ℕ, 0<k ∧ 0<high (2^k) (p*q) ∧
  (Below p q (2^k) J ∨ Below q p (2^k) J)

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) := eligible.filter fun z => Admits z.1 z.2 J

/-- The companion sits above mB by a positive distance d with pd<(B+J)B.
Here m is the exact multiplier in t=pm, also used in the residue constraint. -/
theorem partner {p q B J : ℕ} (bp : 0<B) (h : Below p q B J) :
    ∃ m d : ℕ, 0<d ∧ q=m*B+d ∧ p*d<(B+J)*B ∧
      1≤high B (p*q)*B-p*m ∧ high B (p*q)*B-p*m≤J := by
  obtain ⟨t,_,lo,hi,m,eq⟩ := h
  let A := high B (p*q)
  change 0<A*B-t at lo
  change A*B-t≤J at hi
  have bot : A*B*B≤p*q := by
    change ((p*q/B^2)*B)*B≤p*q
    rw [Nat.mul_assoc,←pow_two]
    exact Nat.div_mul_le_self ..
  have top : p*q < (A*B+B)*B := by
    have bound := Nat.lt_mul_div_succ (p*q) (Nat.pow_pos bp (n:=2))
    calc p*q < B^2*(A+1) := bound
         _ = _ := by ring
  have before : p*m*B<p*q := (Nat.mul_lt_mul_of_pos_right (by omega : p*m<A*B) bp).trans_le bot
  have msmall : m*B<q := Nat.lt_of_mul_lt_mul_left (by simpa only [Nat.mul_assoc] using before)
  let d := q-m*B
  have repr : q=m*B+d := by dsimp [d]; omega
  have exp : p*q=p*m*B+p*d := by rw [repr,Nat.mul_add,Nat.mul_assoc]
  have coff := Nat.mul_le_mul_right B (by omega : A*B+B≤p*m+(B+J))
  rw [Nat.add_mul (p*m)] at coff
  rw [eq] at lo hi
  exact ⟨m,d,by dsimp [d]; omega,repr,by omega,lo,hi⟩

private theorem locate {p q k J : ℕ} (pl : X≤p) (qu : q<2*X) (km : k≤1023)
    (cap : J≤2^128) (hit : Below p q (2^k) J) :
    ∃ m d : ℕ, 512≤k ∧ m<2^(1024-k) ∧ d<2^(2*k-1022) ∧ q=m*2^k+d ∧
      1≤high (2^k) (p*q)*2^k-p*m ∧ high (2^k) (p*q)*2^k-p*m≤J := by
  obtain ⟨m,d,dp,repr,area,lo,hi⟩ := partner (Nat.two_pow_pos k) hit
  have lower : 512≤k := by
    by_contra! h
    have short := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k≤511 by omega)
    have small := Nat.mul_le_mul (Nat.add_le_add short cap) short
    have below : (2^511+2^128)*2^511≤X := by decide +kernel
    exact (not_lt_of_ge pl) ((Nat.le_mul_of_pos_right _ dp).trans_lt (area.trans_le (small.trans below)))
  have jl : J≤2^k := cap.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have raw := area.trans_le (Nat.mul_le_mul_right _ (Nat.add_le_add_left jl (2^k)))
  have scale : (2^k+2^k)*2^k = X*2^(2*k-1022) := by
    calc (2^k+2^k)*2^k = ((2:ℕ)^k*2^k)*2 := by ring
         _ = 2^(k+k+1) := by rw [pow_succ,pow_add]
         _ = _ := by change (2:ℕ)^_=2^1023*2^_; rw [←pow_add]; congr 1; omega
  rw [scale] at raw
  have dc : d<2^(2*k-1022) := Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right d pl).trans_lt raw)
  have quotient : m<2^(1024-k) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=2^k)
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
    have high : 2*X=(2:ℕ)^1024 := by decide +kernel
    omega
  exact ⟨m,d,lower,quotient,dc,repr,lo,hi⟩

private noncomputable def cells (J k m : ℕ) : Finset (ℕ×ℕ) :=
  NearMultipleResidueCount.hits X (2^k) J m ×ˢ
    (range (2^(2*k-1022))).image (fun d => m*2^k+d)

private noncomputable def atWidth (J k : ℕ) : Finset (ℕ×ℕ) :=
  (range (2^(1024-k))).biUnion (cells J k)

private theorem width_card {k J : ℕ} (low : 512≤k) (km : k≤1023) (cap : J≤2^128) :
    (atWidth J k).card≤2^1025*J := by
  have small : J<2^k := cap.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega))
  have period : 2^k∣X := pow_dvd_pow 2 km
  have per (m : ℕ) : (cells J k m).card≤(2^(1023-k)*J)*2^(2*k-1022) := by
    rw [cells,card_product]
    have P := NearMultipleResidueCount.bound (m:=m) period small
    change _≤(2^1023/2^k)*J at P
    rw [Nat.pow_div km (by decide)] at P
    exact Nat.mul_le_mul P (card_image_le.trans_eq (card_range _))
  have ct := card_biUnion_le_card_mul (range (2^(1024-k))) (cells J k) _ (fun m _ => per m)
  rw [card_range] at ct
  apply ct.trans_eq
  calc
    _ = (2^(1024-k)*2^(1023-k)*2^(2*k-1022))*J := by ring
    _ = _ := by rw [←pow_add,←pow_add]; congr 2; omega

private noncomputable def pool (J : ℕ) : Finset (ℕ×ℕ) := (Icc 512 1023).biUnion (atWidth J)

private theorem pool_card {J : ℕ} (cap : J≤2^128) : (pool J).card≤2^1034*J := by
  have count := card_biUnion_le_card_mul (Icc 512 1023) (atWidth J) _ (fun k h =>
    width_card (mem_Icc.mp h).1 (mem_Icc.mp h).2 cap)
  apply count.trans_eq
  rw [Nat.card_Icc,←Nat.mul_assoc]
  congr 1

attribute [local irreducible] pool atWidth cells Below

private theorem member {p q k J : ℕ} (pp : p∈Ico X (2*X)) (qu : q<2*X)
    (km : k≤1023) (cap : J≤2^128) (hit : Below p q (2^k) J) : (p,q)∈pool J := by
  have pl : X≤p := (mem_Ico.mp pp).1
  obtain ⟨m,d,low,mc,dc,repr,lo,hi⟩ := locate (p:=p) (q:=q) (k:=k) (J:=J) pl qu km cap hit
  rw [pool,mem_biUnion]
  refine ⟨k,mem_Icc.mpr ⟨low,km⟩,?_⟩
  rw [atWidth,mem_biUnion]
  refine ⟨m,mem_range.mpr mc,?_⟩
  rw [cells,mem_product]
  refine ⟨?_,mem_image.mpr ⟨d,mem_range.mpr dc,repr.symm⟩⟩
  rw [NearMultipleResidueCount.hits,mem_filter]
  exact ⟨pp,high (2^k) (p*q),lo,hi⟩

attribute [local irreducible] hits eligible primes

/-- Numerator for either orientation and any binary radix, for J≤2¹²⁸. -/
theorem capacity {J : ℕ} (cap : J≤2^128) : (hits J).card≤2^1035*J := by
  classical
  have sub : hits J⊆pool J ∪ (pool J).image Prod.swap := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨elig,k,_,hp,dv⟩ := h
    rw [eligible,sample,mem_filter] at elig
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp elig.1
    rw [primes,mem_filter] at P Q
    have hi := PrimeFactors.ClippedRadixPopulation.upper_width (mem_Ico.mp P.1).2 (mem_Ico.mp Q.1).2 hp
    rcases dv with pd|qd
    · exact mem_union_left _ (member P.1 (mem_Ico.mp Q.1).2 hi cap pd)
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),member Q.1 (mem_Ico.mp P.1).2 hi cap qd,rfl⟩)
  calc
    (hits J).card ≤ _ := card_le_card sub
    _ ≤ (pool J).card+((pool J).image Prod.swap).card := card_union_le ..
    _ ≤ 2^1034*J+2^1034*J := Nat.add_le_add (pool_card cap) (card_image_le.trans (pool_card cap))
    _ = 2^1035*J := by rw [←Nat.add_mul,show (2:ℕ)^1034+2^1034=2^1035 by decide +kernel]

/-- Fraction across all positive offsets up to 2¹²⁸, all binary radices, and
both dividing primes simultaneously. The candidate itself must be positive. -/
theorem fraction : 2^858*(hits (2^128)).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^858) (capacity (Nat.le_refl (2^128))))).trans_lt
    ((by decide +kernel : 21000000*(2^858*(2^1035*2^128))≤2^2046).trans_lt ChebyshevPrimeSample.eligible_count)

end PrimeFactors.BelowRadixWindowPopulation
