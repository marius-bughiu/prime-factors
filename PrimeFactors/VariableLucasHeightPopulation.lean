import PrimeFactors.VariableLucasMenu
import PrimeFactors.VariableLucasDegeneracy
import PrimeFactors.ShortOddBilinearRelations

/-! Explicit bounds on ordinary Lucas passes when both parameters are
chosen from an entire signed box, even after seeing the product. -/
namespace PrimeFactors.VariableLucasHeightPopulation

open Finset VariableLucasRank VariableLucasMenu MixedPrefixSample
open scoped Classical
open private prime_props from PrimeFactors.SingleBasePopulation
open private cast_ne from PrimeFactors.ShortOddBilinearRelations

set_option exponentiation.threshold 16384

/-- Excludes a zero parameter, a repeated characteristic root, and the three
exact zero-term families. No coprimality between P and Q is required. -/
def Regular (s : Parameters) := s.1≠0 ∧ s.2≠0 ∧ discriminant s.1 s.2≠0 ∧
  s.1^2≠s.2 ∧ s.1^2≠2*s.2 ∧ s.1^2≠3*s.2

private noncomputable def interval (b : ℕ) := Icc (-((2:ℤ)^b)) ((2:ℤ)^b)

noncomputable def box (b : ℕ) := (interval b ×ˢ interval b).filter Regular

private theorem data {s : Parameters} {b : ℕ} (mem : s∈box b) :
    |s.1|≤(2:ℤ)^b ∧ |s.2|≤(2:ℤ)^b ∧ Regular s := by
  obtain ⟨pair,reg⟩:=mem_filter.mp mem
  obtain ⟨p,q⟩:=mem_product.mp pair
  exact ⟨abs_le.mpr (mem_Icc.mp p),abs_le.mpr (mem_Icc.mp q),reg⟩

private theorem box_size (b : ℕ) : (box b).card≤(2*2^b+1)^2 := by
  have count : (interval b).card=2*2^b+1 := by
    rw [interval,Int.card_Icc]
    have cast : (2:ℤ)^b=((2^b:ℕ):ℤ) := by norm_cast
    rw [cast]; omega
  exact (card_filter_le ..).trans_eq (by rw [card_product,count,sq])

private theorem lifted {b : ℕ} (wide : b≤511) {s : Parameters} (mem : s∈box b) {p : ℕ} (pm : p∈primes) :
    (s.2:ZMod p)≠0 ∧ (discriminant s.1 s.2:ZMod p)≠0 := by
  obtain ⟨pc,qc,r⟩ := data mem
  have high := (prime_props pm).1
  have low : (X:ℤ)≤p := by exact_mod_cast high.trans (Nat.sub_le ..)
  have size := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) wide
  have capP := pc.trans size
  have capQ := qc.trans size
  have room : (2:ℤ)^511 < X := by decide +kernel
  have discrRoom : (2:ℤ)^1022+4*(2:ℤ)^511 < X := by decide +kernel
  have ds : |discriminant s.1 s.2|≤(2:ℤ)^1022+4*(2:ℤ)^511 := by
    apply (abs_sub ..).trans
    rw [abs_pow,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤4)]
    apply add_le_add _ (mul_le_mul_of_nonneg_left capQ (by decide))
    exact (pow_le_pow_left₀ (abs_nonneg _) capP 2).trans_eq (by rw [←pow_mul])
  exact ⟨cast_ne r.2.1 (capQ.trans_lt (room.trans_le low)),
    cast_ne r.2.2.1 (ds.trans_lt (discrRoom.trans_le low))⟩

/-- For each menu, cutoff and proposed saving, this integer inequality
suffices to certify the population fraction using the unconditional prime count. -/
theorem fraction {b t k : ℕ} (wide : b≤511)
    (budget : (21000000*2^k)*(2^t*((2*2^b+1)^2*(2^t*(((b+1)*2^t)/1023)^2))+4*(2*X)^2)≤2^t*2^2046) :
    2^k*(hits (box b)).card<eligible.card := by
  have cap := VariableLucasMenu.split (M:=box b) (b:=b) (T:=2^t) (by positivity)
    (fun s hs=>⟨(data hs).1,(data hs).2.1⟩) (fun s hs j jp=>by
      obtain ⟨_,_,p,q,_,one,two,three⟩ := data hs
      exact Nat.pos_of_ne_zero (VariableLucasDegeneracy.nonzero p q one two three jp))
    (fun _ hs _ hp=>lifted wide hs hp)
  have small := Nat.mul_le_mul_right (2^t*(((b+1)*2^t)/1023)^2) (box_size b)
  have packed := cap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2^t) small) _)
  have den := Nat.mul_lt_mul_of_pos_left ChebyshevPrimeSample.eligible_count (show 0<(2:ℕ)^t by positivity)
  have final := ((Nat.mul_le_mul_left (21000000*2^k) packed).trans budget).trans_lt den
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000*2^t)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using final

/-- Both coefficients can be selected adaptively inside the stated ranges. -/
theorem height8 : 2^482*(hits (box 8)).card<eligible.card := fraction (t:=511) (by decide) (by decide +kernel)
theorem height64 : 2^452*(hits (box 64)).card<eligible.card := fraction (t:=482) (by decide) (by decide +kernel)
theorem height128 : 2^420*(hits (box 128)).card<eligible.card := fraction (t:=449) (by decide) (by decide +kernel)
theorem height256 : 2^355*(hits (box 256)).card<eligible.card := fraction (t:=385) (by decide) (by decide +kernel)
theorem height511 : 2^227*(hits (box 511)).card<eligible.card := fraction (t:=256) (by decide) (by decide +kernel)

end PrimeFactors.VariableLucasHeightPopulation
