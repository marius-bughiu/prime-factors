import PrimeFactors.FixedRatioRankGeometry
import PrimeFactors.FixedRatioShiftedPrimeSlabs

/-! Read each translated prime window as a part of the fixed 3:2 band.
Ranks count consecutive integer sums beginning at the public lower endpoint. -/
namespace PrimeFactors.FixedRatioShiftedMembership
open Finset
open InteriorBatchPopulation (U)
open MeanSquarePrimePartners (H)
open QuotientStripFixedRationalPrimeBand (radius mem_hits hits hit_spec)
open FixedRatioBandRanks (position)
open FixedRatioShiftedPrimeSlabs (partners)
open MixedPrefixSample (primes eligible X)
open private interior_bounds from PrimeFactors.MeanSquarePrimePartners

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] InteriorBatchPopulation.interior eligible primes hits partners

/-- The positive cells m,...,n−1 and their negative reflections. -/
def side (m n : ℕ) (i : ℤ) : Prop :=
  ((m:ℤ)≤ i ∧ i<(n:ℤ)) ∨ (-(n:ℤ)≤ i ∧ i< -(m:ℤ))

/-- Read either half-open shifted window as a bound on the absolute displacement. -/
theorem shift_bounds {m n : ℕ} {i : ℤ} {p q : ℕ}
    (qm : q∈partners i p) (idx : side m n i) :
    q.Prime ∧ (m:ℝ)*(2^512+1)≤|(q:ℝ)-3*p/2| ∧ |(q:ℝ)-3*p/2|≤(n:ℝ)*(2^512+1) := by
  rw [partners,MeanSquarePrimePartners.window,mem_filter] at qm
  obtain ⟨_,prime,lo,hi⟩ := qm
  simp only [FixedRatioShiftedPrimeSlabs.shiftedCenter,MeanSquarePrimePartners.center,
    Nat.cast_add,Nat.cast_one,H,Nat.cast_pow,Nat.cast_ofNat] at lo hi
  have size : (0:ℝ)≤2^512+1 := by positivity
  refine ⟨prime,?_⟩
  rcases idx with ⟨ml,nh⟩|⟨nl,mh⟩
  · have il : (m:ℝ)≤ i := by exact_mod_cast ml
    have ih : (i:ℝ)+1≤n := by exact_mod_cast (show i+1≤(n:ℤ) by omega)
    have lim := mul_le_mul_of_nonneg_right il size
    have cap := mul_le_mul_of_nonneg_right ih size
    have low : (m:ℝ)*(2^512+1)≤(q:ℝ)-3*p/2 := by linarith only [lo,lim]
    rw [abs_of_nonneg ((mul_nonneg (Nat.cast_nonneg _) size).trans low)]
    exact ⟨low,by linarith only [hi,cap]⟩
  · have il : -(n:ℝ)≤ i := by exact_mod_cast nl
    have ih : (i:ℝ)+1≤ -(m:ℝ) := by exact_mod_cast (show i+1≤ -(m:ℤ) by omega)
    have lim := mul_le_mul_of_nonneg_right il size
    have cap := mul_le_mul_of_nonneg_right ih size
    have low : (m:ℝ)*(2^512+1)≤ -((q:ℝ)-3*p/2) := by linarith only [hi,cap]
    rw [abs_of_nonpos (by linarith only [(mul_nonneg (Nat.cast_nonneg _) size).trans low])]
    exact ⟨low,by linarith only [lo,lim]⟩

theorem row {p q w m n L T : ℕ} {i : ℤ}
    (pm : p∈InteriorBatchPopulation.interior) (qm : q∈partners i p) (idx : side m n i)
    (width : w=5 ∨ w=15) (ncap : n≤1152)
    (within : (n:ℝ)*(2^512+1) ≤ (79*(2^1024/128))*radius w)
    (lm : 2*2^1024*L≤(m*(2^512+1))^2) (hm : 4*(n*(2^512+1))^2<7*2^1024*T) :
    (p,q)∈hits w ∧ (L:ℤ)<position p q w ∧ position p q w≤(T:ℤ) := by
  obtain ⟨prime,dl,dh⟩ := shift_bounds qm idx
  obtain ⟨low,high,pp⟩ := interior_bounds pm
  have pl : 79*((2:ℝ)^1024/128)≤p := by norm_num [U] at low ⊢; exact_mod_cast low
  have ph : (p:ℝ)≤82*((2:ℝ)^1024/128) := by norm_num [U] at high ⊢; exact_mod_cast high
  have cap := mul_le_mul_of_nonneg_right (show (n:ℝ)≤1152 by exact_mod_cast ncap)
    (by positivity : (0:ℝ)≤2^512+1)
  obtain ⟨lower,upper⟩ := abs_le.mp (dh.trans cap)
  have yl : 7*(2:ℝ)^1024/8≤3*(p:ℝ)/2 := by linarith only [pl]
  have yh : 3*(p:ℝ)/2≤(2:ℝ)^1024 := by linarith only [ph]
  have ql : 7*(2:ℝ)^1024/8≤q := by linarith only [pl,lower]
  have qh : (q:ℝ)<(2:ℝ)^1024 := by linarith only [ph,upper]
  have qlow : 7*(U/8)≤q := by norm_num [U] at ql ⊢; exact_mod_cast ql
  have qhigh : q<2*X := by norm_num [X] at qh ⊢; exact_mod_cast qh
  have pq := high.trans_lt ((by decide +kernel : 82*(U/128)<7*(U/8)).trans_le qlow)
  have p0 := (by decide +kernel : X≤79*(U/128)).trans low
  have pr : p∈primes := by rw [primes]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p0,pq.trans qhigh⟩,pp⟩
  have qr : q∈primes := by rw [primes]; exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p0.trans pq.le,qhigh⟩,prime⟩
  have prod := (by decide +kernel : 2*X^2≤(79*(U/128))*(7*(U/8))).trans (Nat.mul_le_mul low qlow)
  have inc : (p,q)∈eligible := by
    rw [eligible,MixedPrefixSample.sample]
    exact mem_filter.mpr ⟨MixedPrefixSample.mem_ordered.mpr ⟨pr,qr,pq.ne,prod,trivial⟩,pq⟩
  have rn : 0≤radius w := by unfold radius; positivity
  obtain ⟨distlo,disthi⟩ := abs_le.mp (dh.trans (within.trans (mul_le_mul_of_nonneg_right pl rn)))
  have rp : (0:ℝ)<p := by exact_mod_cast pp.pos
  have covered : (p,q)∈hits w := mem_hits.mpr ⟨inc,
    (le_div_iff₀ rp).mpr (by linarith only [distlo]),(div_le_iff₀ rp).mpr (by linarith only [disthi])⟩
  have large : (2:ℝ)^1023≤Real.sqrt ((p*q:ℕ):ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast (hit_spec covered).2.2.2.1))
  refine ⟨covered,FixedRatioRankGeometry.shell (Nat.mul_pos pp.pos prime.pos) ?_ ?_ yl yh ql qh.le dl dh lm hm⟩
  · rcases width with rfl|rfl <;> norm_num [radius]
  · rcases width with rfl|rfl <;> simp only [radius,Nat.cast_ofNat] <;> linarith only [large]

/-- Both central cells reach the genuine sum on the first integer label. -/
theorem first {p q w : ℕ} {i : ℤ} (pm : p∈InteriorBatchPopulation.interior) (qm : q∈partners i p)
    (idx : side 0 1 i) (width : w=5 ∨ w=15) :
    (p,q)∈hits w ∧ position p q w=1 := by
  obtain ⟨hit,lo,hi⟩ := row (L:=0) (T:=1) pm qm idx width (by decide)
    (by rcases width with rfl|rfl <;> norm_num [radius]) (by decide +kernel) (by decide +kernel)
  exact ⟨hit,by omega⟩

theorem early {p q w : ℕ} {i : ℤ} (pm : p∈InteriorBatchPopulation.interior) (qm : q∈partners i p)
    (idx : side 0 32 i) (width : w=5 ∨ w=15) :
    (p,q)∈hits w ∧ 0<position p q w ∧ position p q w≤586 := by
  exact row (L:=0) (T:=586) pm qm idx width (by decide)
    (by rcases width with rfl|rfl <;> norm_num [radius]) (by decide +kernel) FixedRatioRankGeometry.shell_constants.1

theorem middle {p q w : ℕ} {i : ℤ} (pm : p∈InteriorBatchPopulation.interior) (qm : q∈partners i p)
    (idx : side 320 384 i) (width : w=5 ∨ w=15) :
    (p,q)∈hits w ∧ 51200<position p q w ∧ position p q w≤84261 := by
  exact row (L:=51200) (T:=84261) pm qm idx width (by decide)
    (by rcases width with rfl|rfl <;> norm_num [radius]) FixedRatioRankGeometry.shell_constants.2.1
    FixedRatioRankGeometry.shell_constants.2.2.1

theorem late {p q : ℕ} {i : ℤ} (pm : p∈InteriorBatchPopulation.interior) (qm : q∈partners i p)
    (idx : side 1024 1152 i) :
    (p,q)∈hits 15 ∧ 524288<position p q 15 ∧ position p q 15≤758346 := by
  exact row (L:=524288) (T:=758346) pm qm idx (Or.inr rfl) (by decide) (by norm_num [radius])
    FixedRatioRankGeometry.shell_constants.2.2.2.1 FixedRatioRankGeometry.shell_constants.2.2.2.2

end PrimeFactors.FixedRatioShiftedMembership
