import PrimeFactors.SingleSquareSumModSixteen

/-! # One-bit changes in equal-width products for both supplementary signs -/
namespace PrimeFactors.DyadicSquareDecisionControls
open SingleSquareSumModSixteen

private theorem actual {p q : ℕ} (pr : p.Prime) (qr : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) : SquareAnswer (p*q) ↔ 16∣(p-1)*(q-1) := by
  rw [square_iff_totient pr qr ne po qo,Nat.totient_mul ((Nat.coprime_primes pr qr).mpr ne),
    Nat.totient_prime pr,Nat.totient_prime qr]

/-- Two twenty-bit products differing only in bit 18. At the first, the
displayed square is an independently verifiable positive answer. -/
theorem positive_two :
    607*937=568759 ∧ 883*941=830903 ∧
    Nat.xor 568759 830903=2^18 ∧
    radicand 568759=2 ∧ radicand 830903=2 ∧
    49580^2=4322*568759+2 ∧ SquareAnswer 568759 ∧ ¬SquareAnswer 830903 ∧
    (607+937)%16=8 ∧ (883+941)%16=0 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide,by decide,by decide,?_,?_,by decide,by decide⟩
  · exact (actual (p:=607) (q:=937) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)).mpr (by decide)
  · exact ((actual (p:=883) (q:=941) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)).not).mpr (by decide)

/-- Two twenty-bit products differing only in bit 17, for the other
supplementary sign. The first root satisfies x²+2=40017N. -/
theorem negative_two :
    547*977=534419 ∧ 677*983=665491 ∧
    Nat.xor 534419 665491=2^17 ∧
    radicand 534419= -2 ∧ radicand 665491= -2 ∧
    146239^2+2=40017*534419 ∧ SquareAnswer 534419 ∧ ¬SquareAnswer 665491 ∧
    (547+977)%16=4 ∧ (677+983)%16=12 := by
  refine ⟨by decide,by decide,by decide +kernel,by decide,by decide,by decide,?_,?_,by decide,by decide⟩
  · exact (actual (p:=547) (q:=977) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)).mpr (by decide)
  · exact ((actual (p:=677) (q:=983) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)).not).mpr (by decide)

end PrimeFactors.DyadicSquareDecisionControls
