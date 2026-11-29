import PrimeFactors.JacobiProgressionWeights
import PrimeFactors.QuadraticMomentPolynomial

/-! # Ordered Jacobi prefixes for two native dyadic readings

The residue label for an ordered endpoint represents the negative product
of its index and the denominator. Multiplication by the denominator and
negation both permute the dyadic residue classes. -/

namespace PrimeFactors.OrderedDyadicMomentReadings

open Finset NegativeEightTamePair PeriodicMomentCongruence QuadraticEvenMomentCongruences
open QuadraticMomentPolynomial JacobiProgressionWeights
open private PrimeFactors.EvenMomentPairBounds.reflected_sum PrimeFactors.EvenMomentPairBounds.characters
  PrimeFactors.EvenMomentPairBounds.mirror_chars from PrimeFactors.EvenMomentPairBounds
open private PrimeFactors.QuadraticMomentPolynomial.native_row
  PrimeFactors.QuadraticMomentPolynomial.p4 from PrimeFactors.QuadraticMomentPolynomial

private theorem reindex {N U : ℕ} {f : ℕ → ℕ} (cop : U.Coprime N)
    (small : ∀ i < U, f i < U) (labelled : ∀ i < U, (f i : ℤ) ≡ -((i : ℤ)*N) [ZMOD (U : ℤ)])
    (g : ℕ → ℤ) : ∑ j ∈ range U, g j = ∑ i ∈ range U, g (f i) := by
  have injective : Set.InjOn f (range U) := by
    intro i hi j hj equal
    have ni := (labelled i (mem_range.mp hi)).symm
    rw [equal] at ni
    have same := (ni.trans (labelled j (mem_range.mp hj))).neg
    have modn : i*N ≡ j*N [MOD U] := Int.natCast_modEq_iff.mp (by simpa using same)
    exact (Nat.ModEq.cancel_right_of_coprime cop modn).eq_of_lt_of_lt
      (mem_range.mp hi) (mem_range.mp hj)
  have cover : (range U).image f = range U := by
    apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn injective])
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (small x (mem_range.mp hx))
  have perm := sum_image (f:=g) injective
  rwa [cover] at perm

private theorem char_sign {i j N U : ℕ} (one : N%8=1) (eight : 8∣U)
    (h : (j : ℤ) ≡ -((i : ℤ)*N) [ZMOD (U : ℤ)]) : c4 j = -c4 i ∧ c8 j = -c8 i := by
  have n8 : (N : ℤ) ≡ 1 [ZMOD 8] := by
    exact Int.natCast_modEq_iff.mpr (show N ≡ 1 [MOD 8] from one)
  have j8 : (j : ℤ) ≡ -(i : ℤ) [ZMOD 8] := by
    exact (h.of_dvd (by exact_mod_cast eight)).trans (by simpa using (n8.mul_left (i:ℤ)).neg)
  have j4 := j8.of_dvd (by decide : (4:ℤ) ∣ 8)
  have z8 : (j : ZMod 8) = -(i : ZMod 8) := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 8).mpr j8
  have z4 : (j : ZMod 4) = -(i : ZMod 4) := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr j4
  have h4 : ∀ x : ZMod 4, ZMod.χ₄ (-x) = -ZMod.χ₄ x := by decide
  have h8 : ∀ x : ZMod 8, ZMod.χ₈' (-x) = -ZMod.χ₈' x := by decide
  exact ⟨by simp only [c4,z4,h4], by simp only [c8,z8,h8]⟩

private theorem correction {N U v : ℕ} {f : ℕ → ℕ} {c w partialSum : ℕ → ℤ}
    (cop : U.Coprime N) (small : ∀ i < U, f i < U)
    (labelled : ∀ i < U, (f i : ℤ) ≡ -((i : ℤ)*N) [ZMOD (U : ℤ)])
    (sign : ∀ i < U, c (f i) = -c i) (weights : ∀ i < U, w (f i) = (N : ℤ)*partialSum i) :
    (U : ℤ) ∣ (∑ j ∈ range U, c j*w j*(j:ℤ)^(2*v)) +
      (N:ℤ)*((N:ℤ)^(2*v)*(∑ i ∈ range U, c i*(i:ℤ)^(2*v)*partialSum i)) := by
  rw [reindex cop small labelled (fun j => c j*w j*(j:ℤ)^(2*v)), mul_sum, mul_sum, ←sum_add_distrib]
  apply dvd_sum
  intro i hi
  have lt := mem_range.mp hi
  have power := (labelled i lt).pow (2*v)
  rw [(even_two_mul v).neg_pow, mul_pow] at power
  rw [sign i lt, weights i lt]
  convert dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp power) (c i*N*partialSum i) using 1
  ring

private theorem transfer {N k v : ℕ} {f : ℕ → ℕ} {c partialSum : ℕ → ℤ} {V : ℚ} (odd : Odd N)
    (small : ∀ i < 2^k, f i < 2^k)
    (labelled : ∀ i < 2^k, (f i : ℤ) ≡ -((i : ℤ)*N) [ZMOD (2:ℤ)^k])
    (sign : ∀ i < 2^k, c (f i) = -c i)
    (weights : ∀ i < 2^k, weightAt (2^k) N (f i) = (N:ℤ)*partialSum i)
    (row : (N:ℚ)*V + ((∑ j∈range (2^k), c j*weightAt (2^k) N j*(j:ℤ)^(2*v) : ℤ):ℚ) ∈ multiples k) :
    V - (N:ℚ)^(2*v)*((∑ i ∈ range (2^k), c i*(i:ℤ)^(2*v)*partialSum i : ℤ):ℚ) ∈ multiples k := by
  have cop := ((Nat.coprime_two_right.mpr odd).pow_right k).symm
  have corr := correction (v:=v) cop small (by simpa using labelled) sign weights
  have zero := of_dvd (k:=k) (by exact_mod_cast corr)
  apply cancel_odd (by exact_mod_cast odd : Odd (N:ℤ))
  convert (multiples k).sub_mem row zero using 1
  push_cast
  ring

/-- Each displacement label represents the negative product of its index and N. -/
theorem label_mod (N U i : ℕ) (positive : 0 < U) :
    (label N U i : ℤ) ≡ -((i:ℤ)*N) [ZMOD (U:ℤ)] := by
  have identity : (U:ℤ)*endpoint N U i = (i:ℤ)*N + label N U i := by
    exact_mod_cast label_identity N U i positive
  rw [Int.modEq_iff_dvd]
  exact ⟨-(endpoint N U i : ℤ), by linear_combination -identity.symm⟩

/-- Reindex an arbitrary integer sum on a full row of consecutive residues. -/
theorem label_permutation {N U : ℕ} (positive : 0 < U) (cop : U.Coprime N) (g : ℕ → ℤ) :
    ∑ j ∈ range U, g j = ∑ i ∈ range U, g (label N U i) :=
  reindex cop (fun i _ => label_lt N U i positive) (fun i _ => label_mod N U i positive) g

/-- A Jacobi prefix at the i-th ordered endpoint. -/
noncomputable abbrev orderedPrefix (N U i : ℕ) : ℤ := prefixSum N (endpoint N U i)

/-- The integer expression uses prefix samples at nondecreasing endpoints. -/
noncomputable def orderedSum (N U v : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range U, c i * (i:ℤ)^(2*v) * orderedPrefix N U i

/-- For each native period, one ordered list gives the reading modulo 2^k. -/
theorem native {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (prec : 3≤k) (v : ℕ) :
    values 4 N c4 v - (N:ℚ)^(2*v)*(orderedSum N (2^k) v c4:ℚ) ∈ multiples k ∧
    values 8 N c8 v - (N:ℚ)^(2*v)*(orderedSum N (2^k) v c8:ℚ) ∈ multiples k := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have eight : 8 ∣ 2^k := (show 2^3 ∣ 2^k from pow_dvd_pow 2 prec)
  have four : 4 ∣ 2^k := dvd_trans (by decide : 4∣8) eight
  have up : 0 < 2^k := by positivity
  have modl (i : ℕ) (_ : i < 2^k) : (label N (2^k) i : ℤ) ≡ -((i:ℤ)*N) [ZMOD (2:ℤ)^k] := by
    simpa using label_mod N (2^k) i up
  have sign (i : ℕ) := char_sign one eight (label_mod N (2^k) i up)
  have small (i : ℕ) (_ : i < 2^k) := label_lt N (2^k) i up
  exact ⟨transfer odd small modl (fun i _ => (sign i).1) (fun _ hi => ordered_weight one ns hi)
      (PrimeFactors.QuadraticMomentPolynomial.native_row (by decide) odd ns
        PrimeFactors.QuadraticMomentPolynomial.p4 four (2*v)),
    transfer odd small modl (fun i _ => (sign i).2) (fun _ hi => ordered_weight one ns hi)
      (PrimeFactors.QuadraticMomentPolynomial.native_row (by decide) odd ns
        (dyadic_period (U:=8) (dvd_refl _)).2 eight (2*v))⟩

private theorem label_mirror {N U i : ℕ} (cop : U.Coprime N) (pos : 0 < i) (small : i < U) :
    label N U (U-i) = U - label N U i := by
  have up : 0 < U := pos.trans small
  have lab := label_mod N U i up
  have lablt := label_lt N U i up
  have nonzero : label N U i ≠ 0 := by
    intro z
    have zero : i*N ≡ 0*N [MOD U] := Int.natCast_modEq_iff.mp (by simpa [z] using lab.neg.symm)
    exact pos.ne' ((Nat.ModEq.cancel_right_of_coprime cop zero).eq_of_lt_of_lt small up)
  have rear : (label N U (U-i) : ℤ) ≡ -(label N U i : ℤ) [ZMOD (U:ℤ)] := by
    calc
      _ ≡ -(((U-i:ℕ):ℤ)*N) [ZMOD (U:ℤ)] := label_mod N U _ up
      _ ≡ (i:ℤ)*N [ZMOD (U:ℤ)] := by
        rw [Nat.cast_sub small.le, Int.modEq_iff_dvd]
        exact ⟨N,by ring⟩
      _ ≡ -(label N U i : ℤ) [ZMOD (U:ℤ)] := by simpa using lab.neg.symm
  have other : ((U-label N U i:ℕ):ℤ) ≡ -(label N U i:ℤ) [ZMOD (U:ℤ)] := by
    rw [Nat.cast_sub lablt.le,Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  exact (Int.natCast_modEq_iff.mp (rear.trans other.symm)).eq_of_lt_of_lt
    (label_lt N U _ up) (by omega)

/-- Opposite interior endpoints have opposite integer Jacobi prefixes. -/
theorem prefix_reflection {N k i : ℕ} (one : N%8=1) (ns : ¬IsSquare N)
    (pos : 0 < i) (small : i < 2^k) :
    orderedPrefix N (2^k) (2^k-i) = -orderedPrefix N (2^k) i := by
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have cop := (Nat.coprime_two_right.mpr odd).pow_right k
  have up : 0 < 2^k := by positivity
  have h := ordered_weight (k:=k) one ns (show 2^k-i<2^k by omega)
  rw [label_mirror cop.symm pos small,weightAt_neg cop one ns (label_lt N (2^k) _ up).le,
    ordered_weight one ns small] at h
  apply mul_left_cancel₀ (by exact_mod_cast odd.pos.ne' : (N:ℤ) ≠ 0)
  simpa only [mul_neg] using h.symm

private theorem sum_odd (g : ℕ → ℤ) (zero : ∀ i, Even i → g i = 0) (n : ℕ) :
    (∑ i ∈ range (2*n), g i) = ∑ i ∈ range n, g (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, sum_range_succ, sum_range_succ, sum_range_succ, ih,
      zero (2*n) (even_two_mul n),add_zero]

private theorem fold {U s : ℕ} (size : U=2*(2*s)) (g : ℕ → ℤ)
    (zero : ∀ i, Even i → g i = 0)
    (mirror : ∀ (i : ℕ), (0 < i) → (i ≤ 2*s) → (U:ℤ) ∣ g (U-i) - g i) :
    (U:ℤ) ∣ (∑ i ∈ range U, g i) - 2*(∑ i ∈ range s, g (2*i+1)) := by
  subst U
  have orig := zero 0 (by decide)
  have mid := zero (2*s) (even_two_mul s)
  have slide : (∑ i ∈ range (2*s), g (i+1)) = ∑ i ∈ range (2*s), g i := by
    have h := sum_range_succ' g (2*s)
    rw [sum_range_succ,orig,mid] at h
    omega
  rw [PrimeFactors.EvenMomentPairBounds.reflected_sum _ _ orig mid, ←sum_odd g zero s,
    ←slide, mul_sum, ←sum_sub_distrib]
  apply dvd_sum
  intro i hi
  convert mirror (i+1) (by omega) (mem_range.mp hi) using 1
  ring

/-- The smaller list consists of exactly 2^(k-2) odd indices below 2^(k-1). -/
noncomputable def halfSum (N k v : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range (2^(k-2)), c (2*i+1) * ((2*i+1:ℕ):ℤ)^(2*v) *
    orderedPrefix N (2^k) (2*i+1)

private theorem reflected_difference {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N)
    (prec : 3≤k) (v : ℕ) (c : ℕ → ℤ) (zero : ∀ i, Even i → c i=0)
    (sign : ∀ i≤2^k, c (2^k-i) = -c i) :
    (2:ℤ)^k ∣ orderedSum N (2^k) v c - 2*halfSum N k v c := by
  let s := 2^(k-2)
  have size : 2^k = 2*(2*s) := by
    have eq : k=(k-2)+2 := by omega
    conv_lhs => rw [eq,pow_add]
    dsimp [s]
    ring
  let g (i : ℕ) := c i*(i:ℤ)^(2*v)*orderedPrefix N (2^k) i
  have empty (i : ℕ) (hi : Even i) : g i=0 := by simp [g,zero i hi]
  suffices h : ((2^k:ℕ):ℤ) ∣ (∑ i∈range (2^k),g i) - 2*∑ i∈range s,g (2*i+1) by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  apply fold size g empty
  intro i pos small
  have interior : i<2^k := by omega
  have relation : ((2^k-i:ℕ):ℤ) ≡ -(i:ℤ) [ZMOD ((2^k:ℕ):ℤ)] := by
    rw [Nat.cast_sub interior.le,Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  have powers := (relation.pow (2*v)).symm.dvd
  rw [(even_two_mul v).neg_pow] at powers
  unfold g
  rw [sign _ interior.le,prefix_reflection one ns pos interior]
  convert dvd_mul_of_dvd_left powers (c i * orderedPrefix N (2^k) i) using 1
  ring

/-- Half of the rows are redundant by reflection and the even characters
vanish. Both native readings use the same 2^(k-2) ordered Jacobi prefixes. -/
theorem half_native {N k : ℕ} (one : N%8=1) (ns : ¬IsSquare N) (prec : 3≤k) (v : ℕ) :
    values 4 N c4 v - 2*(N:ℚ)^(2*v)*(halfSum N k v c4:ℚ) ∈ multiples k ∧
    values 8 N c8 v - 2*(N:ℚ)^(2*v)*(halfSum N k v c8:ℚ) ∈ multiples k := by
  have eight : 8∣2^k := (show 2^3∣2^k from pow_dvd_pow 2 prec)
  obtain ⟨r4,r8⟩ := native one ns prec v
  have apply_fold (V : ℚ) (c : ℕ → ℤ)
      (row : V-(N:ℚ)^(2*v)*(orderedSum N (2^k) v c:ℚ) ∈ multiples k)
      (div : (2:ℤ)^k ∣ orderedSum N (2^k) v c - 2*halfSum N k v c) :
      V-2*(N:ℚ)^(2*v)*(halfSum N k v c:ℚ) ∈ multiples k := by
    have member := (multiples k).zsmul_mem (of_dvd div) ((N:ℤ)^(2*v))
    simp only [zsmul_eq_mul] at member
    convert (multiples k).add_mem row member using 1
    push_cast
    ring
  exact ⟨apply_fold _ _ r4 (reflected_difference one ns prec v _
      (fun i hi => ((PrimeFactors.EvenMomentPairBounds.characters i).1 hi).1)
      (fun _ hi => (PrimeFactors.EvenMomentPairBounds.mirror_chars eight hi).1)),
    apply_fold _ _ r8 (reflected_difference one ns prec v _
      (fun i hi => ((PrimeFactors.EvenMomentPairBounds.characters i).1 hi).2)
      (fun _ hi => (PrimeFactors.EvenMomentPairBounds.mirror_chars eight hi).2))⟩

end PrimeFactors.OrderedDyadicMomentReadings
