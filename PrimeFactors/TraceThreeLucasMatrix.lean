import PrimeFactors.TraceThreeLucasPopulation
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! The ordinary scalar Lucas test and the identity test on a norm-one
integer matrix, with examples separating their answers. -/
namespace PrimeFactors.TraceThreeLucasMatrix

open Matrix TraceThreeLucasRank CyclotomicPascal
open scoped Matrix
open private mem_passes from PrimeFactors.TraceThreeLucasPopulation

set_option exponentiation.threshold 8192

/-- The symmetric integer matrix has trace three and determinant one. -/
def A (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![2,1;1,1]

theorem row (R : Type*) [CommRing R] (n : ℕ) :
    ((A R)^n) 0 0 = (lucasU 3 1 (n+1):R)-(lucasU 3 1 n:R) ∧
    ((A R)^n) 0 1 = (lucasU 3 1 n:R) := by
  induction n with
  | zero => simp [lucasU,Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply,Fin.sum_univ_two,ih.1,ih.2]
    constructor
    · change _*2+_*1=((lucasU 3 1 (n+2):ℤ):R)-_
      rw [lucasU,Int.cast_sub,Int.cast_mul,Int.cast_mul]
      push_cast
      ring
    · change _*1+_*1=_
      ring

/-- The off-diagonal entry alone is exactly the ordinary scalar Lucas pass. -/
theorem scalar_iff (N n : ℕ) : ((A (ZMod N))^n) 0 1=0 ↔ N∣term n := by
  rw [(row (ZMod N) n).2,ZMod.intCast_zmod_eq_zero_iff_dvd,←Int.natAbs_dvd_natAbs]
  rfl

theorem scalar_of_identity {N n : ℕ} (hit : (A (ZMod N))^n=1) : N∣term n := by
  apply (scalar_iff N n).mp
  rw [hit]
  simp

/-- The stronger identity-matrix event inherits the scalar test's bound on the
same population. -/
noncomputable def passes := MixedPrefixSample.eligible.filter fun z =>
  (A (ZMod (z.1*z.2)))^(TraceThreeLucasRank.index (z.1*z.2))=1

private theorem mem_matrix {z : ℕ×ℕ} : z∈passes ↔ z∈MixedPrefixSample.eligible ∧
    (A (ZMod (z.1*z.2)))^(TraceThreeLucasRank.index (z.1*z.2))=1 := Finset.mem_filter

attribute [local irreducible] passes TraceThreeLucasPopulation.passes MixedPrefixSample.eligible

theorem rare : 2^487*passes.card < MixedPrefixSample.eligible.card := by
  have sub : passes⊆TraceThreeLucasPopulation.passes := by
    intro z hz
    have h := (mem_matrix (z:=z)).mp hz
    exact (mem_passes (z:=z)).mpr ⟨h.1,scalar_of_identity h.2⟩
  exact (Nat.mul_le_mul_left _ (Finset.card_le_card sub)).trans_lt TraceThreeLucasPopulation.rare

/-- A nonidentity scalar matrix at the actual Lucas index of 7·47. -/
theorem separate_329 :
    TraceThreeLucasRank.index 329=328 ∧ 329∣term 328 ∧ (A (ZMod 329))^328≠1 := by
  have e : TraceThreeLucasRank.index 329=328 := by
    unfold TraceThreeLucasRank.index
    have j : jacobiSym 5 329=1 := by norm_num
    rw [if_pos j]
  have eight : (A (ZMod 329))^8 = !![281,0;0,281] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have sixteen : (A (ZMod 329))^16=1 := by
    rw [show 16=8+8 by decide,pow_add,eight]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have result : (A (ZMod 329))^328=!![281,0;0,281] := by
    rw [show 328=16*20+8 by decide,pow_add,pow_mul,sixteen,one_pow,one_mul,eight]
  refine ⟨e,(scalar_iff ..).mp (by rw [result]; decide +kernel),fun eq => ?_⟩
  rw [result] at eq
  have := congrFun (congrFun eq 0) 0
  exact (by decide +kernel : (281:ZMod 329)≠1) (by simpa only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.one_apply_eq] using this)

/-- A 14-bit product of two 7-bit primes passes both tests. -/
theorem balanced_11663 :
    Nat.Prime 107 ∧ Nat.Prime 109 ∧ 107*109=11663 ∧ TraceThreeLucasRank.index 11663=11664 ∧
    11663∣term 11664 ∧ (A (ZMod 11663))^11664=1 := by
  let M := A (ZMod 11663)
  have idx : TraceThreeLucasRank.index 11663=11664 := by
    have j : jacobiSym 5 11663= -1 := by norm_num
    rw [TraceThreeLucasRank.index,if_neg (by omega)]
  have three : M^3=!![13,8;8,5] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have twentySeven : M^27=!![5449,10791;10791,6321] := by
    rw [show 27=3*9 by decide,pow_mul,three]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have fiftyFour : M^54=!![11555,0;0,11555] := by
    rw [show 54=27+27 by decide,pow_add,twentySeven]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have period : M^108=1 := by
    rw [show 108=54+54 by decide,pow_add,fiftyFour]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hit : M^11664=1 := by rw [show 11664=108*108 by decide,pow_mul,period,one_pow]
  exact ⟨by norm_num,by norm_num,by decide,idx,scalar_of_identity hit,hit⟩

end PrimeFactors.TraceThreeLucasMatrix
