import PrimeFactors.ProductDependentNinthPrefix
import PrimeFactors.NinthPrefixEightBits

/-! # The signed sum byte at a public-product-dependent dyadic width

The exceptional product remainder is already excluded before the final
one-ninth reading. The low schedule and one extra parity suffice for the byte. -/

namespace PrimeFactors.ProductDependentPrefixByte

open NinthPrefixRefinement JacobiEighthParity
open DyadicPrefixSignedSum (reading digit rootSum)
open private PrimeFactors.NinthPrefixEightBits.at128 from PrimeFactors.NinthPrefixEightBits
open private PrimeFactors.NinthPrefixSevenBits.sixteenth from PrimeFactors.NinthPrefixSevenBits

noncomputable def sites (k : ℕ) := insert (5*2^k) (lowMenu (k+1))

theorem cost (k : ℕ) : (sites k).card≤6+2*(k+1) ∧
    ∀ j∈sites k,32*j≤3*width (k+1) := by
  constructor
  · have old:=ProductDependentNinthPrefix.reading_count (k+1)
    have extra:=Finset.card_insert_le (5*2^k) (lowMenu (k+1)); dsimp only [sites]; omega
  · intro j hit
    rcases Finset.mem_insert.mp hit with rfl|low
    · dsimp [width]; rw [pow_succ]; omega
    · exact ProductDependentNinthPrefix.low_endpoint low

private theorem sixteenth_low (k : ℕ) : 4*2^k∈lowMenu k := by
  induction k with
  | zero => decide
  | succ k ih => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨_,ih,by rw [pow_succ]; ring⟩))

/-- Compare the actual prime products at a single public width that excludes
remainder nine. The additional site 5/128 falls within the same 3/32 scan. -/
theorem measured {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1) (escape : (p*q)%width (k+1)≠9)
    (prod : p*q≡a*b [MOD Nat.lcm 256 (width (k+1))])
    (same : ∀ j∈sites k,(characterSum (p*q) (j*(p*q)/width (k+1)):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width (k+1)):ZMod 2)) :
    TripledDyadicPrefix.oriented (p+q)=TripledDyadicPrefix.oriented (a+b) := by
  have grid:=prod.of_dvd (Nat.dvd_lcm_right ..)
  have byte:=prod.of_dvd (Nat.dvd_lcm_left ..)
  have one' : (a*b)%8=1 := Eq.trans (byte.of_dvd (by decide : 8∣256)).symm one
  have term j (hit : j∈sites k) : raw (width (k+1)) p q j=raw (width (k+1)) a b j := by
    have less:= (cost k).2 j hit
    have pos : 0<width (k+1) := by dsimp [width]; positivity
    have eq:=same j hit
    rw [TripledDyadicPrefix.actual pp qp pq (by omega : j<width (k+1)),
      TripledDyadicPrefix.actual ap bp ab (by omega : j<width (k+1))] at eq
    have mod:=(ZMod.natCast_eq_natCast_iff ..).mp eq
    change raw (width (k+1)) p q j%2=raw (width (k+1)) a b j%2 at mod
    simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using mod
  have low j (hit : j∈lowMenu (k+1)):=term j (Finset.mem_insert_of_mem hit)
  have five:=ProductDependentNinthPrefix.determines one escape grid low
  have sixteenth:=same _ (Finset.mem_insert_of_mem (sixteenth_low (k+1)))
  rw [PrimeFactors.NinthPrefixSevenBits.sixteenth,PrimeFactors.NinthPrefixSevenBits.sixteenth] at sixteenth
  have n32 : (p*q)%32=(a*b)%32 := byte.of_dvd (by decide : 32∣256)
  have n128 : (p*q)%128=(a*b)%128 := byte.of_dvd (by decide : 128∣256)
  have d4 : digit (p*q) 4=digit (a*b) 4 := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show (p*q)/16%2=(a*b)/16%2 by omega)
  have seven : DyadicPrefixSignedSum.oriented (p+q)=DyadicPrefixSignedSum.oriented (a+b) := by
    rw [NinthPrefixSevenBits.upgrade pp qp pq one,NinthPrefixSevenBits.upgrade ap bp ab one',five,sixteenth]
    simp only [NinthPrefixSevenBits.substitute,n32,d4,rootSum,n128]
  have H : width (k+1)=2^k*128 := by dsimp [width]; rw [pow_succ]; ring
  have fifth:=term (5*2^k) (Finset.mem_insert_self ..)
  rw [H,Nat.mul_comm 5 (2^k),scale 128 (2^k) p q 5 (by positivity),scale 128 (2^k) a b 5 (by positivity)] at fifth
  have small:=PrimeFactors.NinthPrefixEightBits.at128 k p q a b low
  apply NinthPrefixEightBits.from_seven one byte seven
  simp only [NinthPrefixEightBits.four,small 1 (by decide),small 2 (by decide),fifth,small 10 (by decide)]

/-- Start at the larger of 128 and the first width selected by the five-bit
rule. The finer width still excludes the exceptional remainder. -/
theorem selected {N d : ℕ} (selection : ProductDependentNinthPrefix.depth N=some d) :
    let k:=d-1
    N%width (k+1)≠9 ∧ k+1=max 1 d := by
  have escape:=(ProductDependentNinthPrefix.depth_spec.mp selection).1
  cases d with
  | zero =>
    change N%128≠9 ∧ (1:ℕ)=max 1 0
    change N%64≠9 at escape
    exact ⟨by omega,rfl⟩
  | succ d => simpa using escape

end PrimeFactors.ProductDependentPrefixByte
