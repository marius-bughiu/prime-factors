import PrimeFactors.ChebyshevPrimeSample
import Mathlib.Data.Nat.Log

/-! Population of the sufficient binary carry-free promise for two positive leading
blocks. The low and middle coefficient constraints hold at the same radix. -/
namespace PrimeFactors.CarryFreeRadixPopulation

open Finset MixedPrefixSample
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The nontrivial binary radices for the carry-free product formula. -/
def Admits (p q : ℕ) : Prop := ∃ k a b c d : ℕ,
  0<k ∧ 0<a ∧ 0<c ∧ p=a*2^k+b ∧ q=c*2^k+d ∧ b*d<2^k ∧ a*d+b*c<2^k

noncomputable def hits : Finset (ℕ×ℕ) := by
  classical exact eligible.filter fun z => Admits z.1 z.2

private theorem low_pos {p k a b : ℕ} (hp : p.Prime) (large : 2<p)
    (kp : 0<k) (eq : p=a*2^k+b) : 0<b := by
  by_contra! h
  have z : b=0 := by omega
  rw [z,add_zero] at eq
  have dv : 2∣p := eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 2 kp.ne') a
  rcases (Nat.dvd_prime hp).mp dv with h|h <;> omega

private theorem high_bounds {p k a b : ℕ} (lo : 2^1023≤p) (hi : p<2^1024)
    (km : k≤1023) (eq : p=a*2^k+b) (bd : b<2^k) :
    2^(1023-k)≤a ∧ a<2^(1024-k) := by
  have factor (t : ℕ) (h : k≤t) : 2^(t-k)*2^k=2^t := by rw [←pow_add,Nat.sub_add_cancel h]
  constructor
  · by_contra! low
    have := Nat.mul_le_mul_right (2^k) (show a+1≤2^(1023-k) by omega)
    rw [factor _ km,Nat.add_mul,one_mul] at this
    omega
  · by_contra! high
    have := Nat.mul_le_mul_right (2^k) high
    rw [factor _ (by omega)] at this
    omega

/-- Every rectangle holds arbitrary integers. No primality or distinctness is
used in its cardinality. A low block in the indicated initial interval suffices. -/
private noncomputable def side (k j : ℕ) : Finset ℕ :=
  ((range (2^(1024-k))) ×ˢ (range (2^j))).image (fun z => z.1*2^k+z.2)

private theorem side_card (k j : ℕ) : (side k j).card≤2^(1024-k+j) := by
  unfold side
  exact card_image_le.trans_eq (by simp only [card_product,card_range,pow_add])

private theorem side_mem {k j p a b : ℕ} (eq : p=a*2^k+b)
    (hi : a<2^(1024-k)) (lo : b<2^j) : p∈side k j := by
  exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr lo⟩,eq.symm⟩

private def widths (k i : ℕ) :=
  if k≤682 then (2*k-1023,2*k-1023) else (i+1,k-i)

private noncomputable def cell (k i : ℕ) := side k (widths k i).1 ×ˢ side k (widths k i).2

private theorem cell_card {k i : ℕ} (lo : 513≤k) (hi : k≤1023) (il : i≤k) :
    (cell k i).card≤2^1366 := by
  rw [cell,card_product]
  refine (Nat.mul_le_mul (side_card ..) (side_card ..)).trans ?_
  rw [←pow_add]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  unfold widths
  split <;> simp only <;> omega

private theorem choose_cell {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pl : 2^1023≤p) (pu : p<2^1024) (ql : 2^1023≤q) (qu : q<2^1024)
    (h : Admits p q) : ∃ k i, 513≤k ∧ k≤1023 ∧ i≤k ∧ (p,q)∈cell k i := by
  obtain ⟨k,a,b,c,d,kp,ap,cp,pe,qe,area,cross⟩ := h
  have bp := low_pos pp (by omega) kp pe
  have dp := low_pos qp (by omega) kp qe
  have bm := (Nat.le_mul_of_pos_right b dp).trans_lt area
  have dm := (Nat.le_mul_of_pos_left d bp).trans_lt area
  have kl : 2^k≤p := (Nat.le_mul_of_pos_left _ ap).trans (pe ▸ Nat.le_add_right _ _)
  have km : k≤1023 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (kl.trans_lt pu)
    omega
  obtain ⟨al,au⟩ := high_bounds pl pu km pe bm
  obtain ⟨cl,cu⟩ := high_bounds ql qu km qe dm
  have ax : a≤a*d := Nat.le_mul_of_pos_right _ dp
  have cx : c≤b*c := Nat.le_mul_of_pos_left _ bp
  have low : 513≤k := by
    have dbl : 2^(1023-k+1)<2^k := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp dbl
    omega
  by_cases small : k≤682
  · have cut : 2^(2*k-1023)*2^(1023-k)=(2:ℕ)^k := by rw [←pow_add]; congr 1; omega
    have bcut : b<2^(2*k-1023) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2^(1023-k))
      rw [cut]
      exact (Nat.mul_le_mul_left b cl).trans_lt (by omega)
    have dcut : d<2^(2*k-1023) := by
      apply Nat.lt_of_mul_lt_mul_right (a:=2^(1023-k))
      rw [cut,Nat.mul_comm d]
      exact (Nat.mul_le_mul_right d al).trans_lt (by omega)
    exact ⟨k,0,low,km,Nat.zero_le _,mem_product.mpr
      ⟨by simpa only [widths,if_pos small] using side_mem pe au bcut,
       by simpa only [widths,if_pos small] using side_mem qe cu dcut⟩⟩
  · let i := Nat.log 2 b
    have base : 2^i≤b := Nat.pow_log_le_self _ bp.ne'
    have il := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (base.trans_lt bm)
    have bcut : b<2^(i+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
    have dcut : d<2^(k-i) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      rw [←pow_add,Nat.add_sub_of_le il.le]
      exact (Nat.mul_le_mul_right d base).trans_lt area
    exact ⟨k,i,low,km,il.le,mem_product.mpr
      ⟨by simpa only [widths,if_neg small] using side_mem pe au bcut,
       by simpa only [widths,if_neg small] using side_mem qe cu dcut⟩⟩

private noncomputable def indices : Finset (ℕ×ℕ) := ((range 1024) ×ˢ (range 1024)).filter
  (fun ki : ℕ×ℕ => 513≤ki.1 ∧ ki.2≤ki.1)

attribute [local irreducible] indices hits eligible primes

/-- Union over every binary radix for which both leading blocks are positive. -/
theorem capacity : hits.card≤2^1386 := by
  classical
  have sub : hits⊆indices.biUnion (fun ki => cell ki.1 ki.2) := by
    rintro ⟨p,q⟩ h
    rw [hits,mem_filter] at h
    obtain ⟨elig,hit⟩ := h
    rw [eligible,sample,mem_filter] at elig
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp elig.1
    simp only [primes,mem_filter,mem_Ico] at P Q
    have high : 2*X=(2:ℕ)^1024 := by decide +kernel
    rw [high] at P Q
    obtain ⟨k,i,lo,hi,il,mem⟩ := choose_cell P.2 Q.2 P.1.1 P.1.2 Q.1.1 Q.1.2 hit
    apply mem_biUnion.mpr
    refine ⟨(k,i),?_,mem⟩
    simp only [indices,mem_filter,mem_product,mem_range]
    exact ⟨⟨by omega,by omega⟩,lo,il⟩
  have ic : indices.card≤1024*1024 := by
    unfold indices
    exact (card_filter_le ..).trans_eq (by simp only [card_product,card_range])
  calc
    hits.card ≤ _ := card_le_card sub
    _ ≤ ∑ ki ∈ indices, (cell ki.1 ki.2).card := card_biUnion_le
    _ ≤ ∑ _ ∈ indices, 2^1366 := by
      apply sum_le_sum
      intro ki h
      simp only [indices,mem_filter,mem_product,mem_range] at h
      obtain ⟨⟨hm,_⟩,lo,il⟩ := h
      exact cell_card lo (by omega) il
    _ = indices.card*2^1366 := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ (1024*1024)*2^1366 := Nat.mul_le_mul_right _ ic
    _ = 2^1386 := by decide +kernel

/-- For uniformly chosen distinct 1024-bit primes conditioned on an actual
2048-bit product, the sufficient promise has probability less than 2⁻⁶³⁵. -/
theorem fraction : 2^635*hits.card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^635) capacity)).trans_lt
    ((by decide +kernel : 21000000*(2^635*2^1386)≤2^2046).trans_lt ChebyshevPrimeSample.eligible_count)

end PrimeFactors.CarryFreeRadixPopulation
