import PrimeFactors.CubicReciprocalRateGap
import PrimeFactors.ChebyshevPrimeSample

/-! A counting bound for the high cubic rate family among all actual
balanced full-width prime products. -/
namespace PrimeFactors.CubicReciprocalRateFrequency

open Finset MixedPrefixSample CubicReciprocalRateGap
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes mem_sample from PrimeFactors.MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 4096
attribute [local irreducible] eligible primes

noncomputable def exceptional := eligible.filter fun z=>high (z.1*z.2)

/-- A positive answer forces the two primes to equal 4h+1 and 6h+1,
where the common parameter occupies less than one twenty-first of X,
up to integer endpoint rounding. -/
private theorem data {z : ℕ×ℕ} (hit : z∈exceptional) :
    ∃ h∈Icc ((2*X)/7-1) (X/3), z=(4*h+1,6*h+1) := by
  obtain ⟨eligible,test⟩:=mem_filter.mp hit
  obtain ⟨pm,qm,lt⟩:=eligible_props eligible
  obtain ⟨_,_,pp⟩:=prime_props pm
  obtain ⟨_,_,qp⟩:=prime_props qm
  have pair : z∈sample (fun _=>True):=by simpa only [MixedPrefixSample.eligible] using eligible
  have large:=(mem_ordered.mp (mem_sample.mp pair).1).2.2.2.1
  obtain ⟨g,P,Q⟩:=(square_iff pp qp lt).mp test
  obtain ⟨u,hu⟩:=qp.odd_of_ne_two (by
    have low:=(mem_primes.mp qm).1.1
    have x : 2<X:=by decide +kernel
    omega)
  let h:=g/2
  have gh : g=2*h:=by dsimp only [h];omega
  have shape : z=(4*h+1,6*h+1):=Prod.ext (by omega) (by omega)
  have lower : 4*X≤7*(g+1):=by
    by_contra! no
    have sq:=Nat.pow_lt_pow_left no (by decide : 2≠0)
    rw [P,Q] at large
    nlinarith only [sq,large,Nat.zero_le g,Nat.zero_le (X^2)]
  have upper:=(mem_primes.mp qm).1.2
  exact ⟨h,mem_Icc.mpr ⟨by omega,by omega⟩,shape⟩

theorem rare : 2^1003*exceptional.card<eligible.card := by
  let I:=Icc ((2*X)/7-1) (X/3)
  have sub : exceptional⊆I.image (fun h=>(4*h+1,6*h+1)):=by
    intro z hz
    obtain ⟨h,mem,eq⟩:=data hz
    exact mem_image.mpr ⟨h,mem,eq.symm⟩
  have cap:= (card_le_card sub).trans card_image_le
  have room : 21000000*(2^1003*(X/3+1-(2*X/7-1)))≤2^2046:=by decide +kernel
  have size : I.card=X/3+1-(2*X/7-1):=Nat.card_Icc ..
  rw [size] at cap
  have bound:=Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^1003) cap)
  exact Nat.lt_of_mul_lt_mul_left ((bound.trans room).trans_lt ChebyshevPrimeSample.eligible_count)

end PrimeFactors.CubicReciprocalRateFrequency
