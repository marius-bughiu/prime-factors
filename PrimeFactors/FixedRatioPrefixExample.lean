import PrimeFactors.FixedRatioBandRanks

/-!
# Two 32-bit products with the same prefix and different true-sum ranks

The smaller prime 40009 was chosen as the first prime at least 40000.
Starting just below 3p/2, the first prime was 60013. Continuing downward,
58511 was the first prime whose one-based 3:2 rank reached 20. This is a
selected example in the classroom band [23/16,25/16], of radius 1/16.
The ranks count all consecutive integer labels before any screening.
-/
namespace PrimeFactors.FixedRatioPrefixExample
open QuotientStripFixedRationalPrimeBand (radius labels)
open QuotientStripTraceWidth (lowerTrace)
open FixedRatioBandRanks (bottom position)
open private PrimeFactors.FixedRatioBandRanks.first_integer from PrimeFactors.FixedRatioBandRanks
set_option exponentiation.threshold 2048

/-- The published radius parameter is an integer multiple of 2⁻⁵⁰⁵. -/
abbrev widthCode : ℕ := 2^501

theorem classroom_radius : radius widthCode=(1:ℝ)/16 := by norm_num [radius,widthCode]

theorem prime_pairs :
    Nat.Prime 40009 ∧ Nat.Prime 60013 ∧ Nat.Prime 58511 ∧
    2^15≤40009 ∧ 40009<58511 ∧ 58511<60013 ∧ 60013<2^16 ∧
    40009*60013=2401060117 ∧ 40009*58511=2340966599 ∧
    2^31≤2340966599 ∧ 2340966599<2401060117 ∧ 2401060117<2^32 := by
  norm_num

/-- Both products begin with the five bits 10001. The sixth bit differs. -/
theorem common_prefix :
    (2401060117:ℕ)/2^27=17 ∧ (2340966599:ℕ)/2^27=17 ∧
    (2401060117:ℕ)/2^26=35 ∧ (2340966599:ℕ)/2^26=34 := by decide +kernel

theorem ratios :
    (60013:ℝ)/40009∈Set.Icc (23/16) (3/2) ∧
    (58511:ℝ)/40009∈Set.Icc (23/16) (3/2) := by norm_num [Set.mem_Icc]

private theorem certify {p q v k : ℕ} (pp : 0<p) (size : 9216≤p*q)
    (lo : 23*p≤16*q) (hi : 16*q≤25*p) (vp : 0<v)
    (before : (v-1)^2<24*(p*q)) (after : 24*(p*q)≤v^2) (atRank : 3*p+2*q+1=v+k) :
    lowerTrace (Real.sqrt (p*q:ℕ)) (23/16) (25/16) 3 2=(v:ℤ) ∧
    position p q widthCode=k ∧ ((3*p+2*q:ℕ):ℤ)∈labels (p*q) widthCode := by
  have np : 0<p*q := by omega
  have scale : (96:ℝ)≤Real.sqrt (p*q:ℕ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr (by
      norm_num
      exact_mod_cast size)
  have room : 6≤Real.sqrt (p*q:ℕ)*(1/16:ℝ) := by linarith only [scale]
  have first := (bottom np (by norm_num : 0≤(1:ℝ)/16) (by norm_num) room).trans
    (PrimeFactors.FixedRatioBandRanks.first_integer vp before after)
  have lr : 3/2-(1/16:ℝ)=23/16 := by norm_num
  have hr : 3/2+(1/16:ℝ)=25/16 := by norm_num
  refine ⟨by simpa only [lr,hr] using first,?_,?_⟩
  · rw [position,classroom_radius,first]
    have total : ((3*p+2*q:ℕ):ℤ)+1=v+k := by exact_mod_cast atRank
    omega
  · rw [labels,classroom_radius,lr,hr]
    have l : 23*(p:ℝ)≤16*q := by exact_mod_cast lo
    have h : 16*(q:ℝ)≤25*p := by exact_mod_cast hi
    apply QuotientStripAdaptiveTrace.factor_mem 3 2
      (Real.sqrt_pos.mpr (by exact_mod_cast np)) (by norm_num) (by norm_num) pp
      ((Real.sq_sqrt (Nat.cast_nonneg _)).trans (Nat.cast_mul ..)) <;> linarith only [l,h]

/-- The true sum is 240053 and the first label is also 240053. -/
theorem early :
    lowerTrace (Real.sqrt 2401060117) (23/16) (25/16) 3 2=240053 ∧
    position 40009 60013 widthCode=1 ∧ (240053:ℤ)∈labels 2401060117 widthCode := by
  exact certify (p:=40009) (q:=60013) (v:=240053) (k:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The true sum is 237049. Counting inclusively from 237030 gives rank 20. -/
theorem late :
    lowerTrace (Real.sqrt 2340966599) (23/16) (25/16) 3 2=237030 ∧
    position 40009 58511 widthCode=20 ∧ (237049:ℤ)∈labels 2340966599 widthCode := by
  exact certify (p:=40009) (q:=58511) (v:=237030) (k:=20)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every rule that uses just those five leading bits misses at least one
of these two exact ranks. -/
theorem prefix_only_miss (predict : ℕ→ℤ) :
    predict (2401060117/2^27)≠position 40009 60013 widthCode ∨
    predict (2340966599/2^27)≠position 40009 58511 widthCode := by
  rw [common_prefix.1,common_prefix.2.1,early.2.1,late.2.1]
  omega

end PrimeFactors.FixedRatioPrefixExample
