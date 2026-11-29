import PrimeFactors.SixReadingsPrimeSum
import PrimeFactors.EvenMomentTranscriptPopulation

/-! # How many actual products share both quadratic sequences

Within one prescribed common prime class at most 32 patterns of the
fourteen low grid digits are possible, even as the public product
remainder varies. The other 221 coordinate bits are unchanged. -/

namespace PrimeFactors.PrimeGridActualPopulation

open Finset PrimeGridSignatureClasses PrimeGridWordPacking QuadraticEulerPrefixPopulation
open EvenMomentTranscriptPopulation QuadraticMomentPolynomial NegativeEightTamePair
open private PrimeFactors.EvenMomentTranscriptPopulation.eligible from
  PrimeFactors.EvenMomentTranscriptPopulation

noncomputable section

set_option exponentiation.threshold 4096

/-- The permissible 32-bit words for a common prime class. -/
abbrev ClassWord (a : ℕ) := {w : PairedGridEncoding.Word //
  pattern (le_refl 7) w∈(sector a).image unpack}

theorem class_bound {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    Fintype.card (ClassWord a)≤2^226 := by
  have size : (sector a).card≤32 := by
    rcases sector_sizes with ⟨_,h1,h3,h5,h7⟩
    rcases ha with rfl|rfl|rfl|rfl <;> omega
  have h := menu_bound (le_refl 7) ((sector a).image unpack)
  rw [remaining.2] at h
  have bound : ((sector a).image unpack).card≤32 := card_image_le.trans size
  exact h.trans (by omega)

theorem fixed_sites (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (sites : ∀ l∈L,l.Prime) (budget : L.card≤995) :
    ∃ S : Finset ℕ, S⊆matchingProducts L a ∧ 2^(1768-L.card)<S.card ∧
      ∀ N∈S,∀ M∈S,SameReadings N M := by
  let Fits (N : ℕ) (w : ClassWord a) :=
    PairedGridEncoding.Represents w.val (values 4 N c4) (values 8 N c8)
  have cover (N : ℕ) (h : N∈matchingProducts L a) : ∃ w, Fits N w := by
    obtain ⟨one,ns⟩ := PrimeFactors.EvenMomentTranscriptPopulation.eligible sites ha h
    obtain ⟨p,q,_,pq,_,pp,qp,_,ap,aq,rfl⟩ := (readings sites ha h).2.2.1
    have po : Odd p := Nat.odd_iff.mpr (by rcases ha with rfl|rfl|rfl|rfl <;> omega)
    have qo : Odd q := Nat.odd_iff.mpr (by rcases ha with rfl|rfl|rfl|rfl <;> omega)
    obtain ⟨w,hw⟩ := QuadraticMomentGridRecurrence.encode_235 one ns
    obtain ⟨n,i,_,hp,hq⟩ := index po one
    obtain ⟨low,_⟩ := SixReadingsPrimeSum.word_pattern pp qp pq.ne po qo one n i hp hq hw
    have in_sector := sector_mem n i
    rw [hp,Nat.mod_mod_of_dvd _ (by decide : 8∣64),ap] at in_sector
    exact ⟨⟨w,low ▸ mem_image.mpr ⟨_,in_sector,rfl⟩⟩,hw⟩
  obtain ⟨S,sub,large,w,shared⟩ := code_fiber Fits bm ha budget (by omega : 226+L.card≤1994)
    (class_bound ha) cover
  refine ⟨S,sub,large,?_⟩
  intro N hn M hm
  have en := PrimeFactors.EvenMomentTranscriptPopulation.eligible sites ha (sub hn)
  have em := PrimeFactors.EvenMomentTranscriptPopulation.eligible sites ha (sub hm)
  exact PairedGridEncoding.determines (QuadraticMomentGridRecurrence.recurs_32 en.1 en.2)
    (QuadraticMomentGridRecurrence.recurs_32 em.1 em.2) (shared N hn) (shared M hm)

theorem many_sums (bm : PrimeResidueRealization.BMOR) {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    ∃ S : Finset ℕ, S⊆matchingProducts ∅ a ∧ 2^1768<S.card ∧
      2^748<(S.image primeFactorSum).card ∧ ∀ N∈S,∀ M∈S,SameReadings N M := by
  obtain ⟨S,sub,large,common⟩ := fixed_sites (L:=∅) bm ha (by simp) (by simp)
  simp only [card_empty,Nat.sub_zero] at large
  exact ⟨S,sub,large,many_factor_sums ha (by simp) sub large,common⟩

end

end PrimeFactors.PrimeGridActualPopulation
