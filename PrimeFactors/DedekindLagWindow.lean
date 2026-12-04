import PrimeFactors.DedekindLagCounts
import PrimeFactors.ShortDiscriminantWindow
import PrimeFactors.Fermat
import Mathlib.Data.Complex.ExponentialBounds

/-! Useful mixed Dedekind lags in every square-root-length interval of
multipliers, under the two explicit analytic estimates in ShortDiscriminantWindow. -/
namespace PrimeFactors.DedekindLagWindow

open Finset
open ShortDiscriminantWindow
open private coordinates from PrimeFactors.DedekindLagCounts

/-- At a positive p-multiple coprime to q, the product −1 sum condition is
equivalent to existence of an actual mixed starting position. -/
theorem mixed_iff {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 5 ≤ p) (ph : p ∣ h) (qh : ¬ q ∣ h) :
    (∃ a : ZMod (p*q), DedekindLagCounts.mixed (h:ZMod (p*q)) a) ↔
      (h:ZMod q) ∈ factorSumResidues q (-1) := by
  let e := ZMod.chineseRemainder cop
  rw [mem_factorSumResidues_iff _ (neg_ne_zero.mpr one_ne_zero)]
  constructor
  · rintro ⟨a,hit⟩
    let y := (e a).2
    have root : y*(y+h)=1 := ((coordinates cop ph qh a).mp hit).2
    exact ⟨-y,y+h,by rw [neg_mul,root],by ring⟩
  · rintro ⟨x,y,prod,sum⟩
    have nz (n : ℕ) (np : 0<n) (np' : n<p) : (n:ZMod p)≠0 := fun h =>
      (Nat.not_dvd_of_pos_of_lt np np') ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
    have two : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
    have sq : (2:ZMod p)^2≠1 := by
      intro bad
      apply nz 3 (by decide) (by omega)
      norm_cast
      linear_combination bad
    let a := e.symm (2,-x)
    refine ⟨a,(coordinates cop ph qh a).mpr ?_⟩
    change ((e a).1≠0 ∧ (e a).1^2≠1) ∧ (e a).2*((e a).2+h)=1
    rw [show e a=(2,-x) by simp [a]]
    exact ⟨⟨two,sq⟩,by change (-x)*(-x+h)=1;rw [←sum];linear_combination -prod⟩

/-- Number of consecutive multipliers in the window. -/
def width (q : ℕ) := 32 * ceilSqrt q

private theorem ceil_eq (n : ℕ) : ceilSqrt n = ⌈Real.sqrt n⌉₊ := by
  have same (u : ℕ) : ceilSqrt n ≤ u ↔ ⌈Real.sqrt n⌉₊ ≤ u := by
    rw [ceilSqrt_le_iff,Nat.ceil_le,Real.sqrt_le_left (Nat.cast_nonneg u)]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((same _).mpr le_rfl) ((same _).mp le_rfl)

private theorem size_bounds {q : ℕ} (big : 16384 ≤ q) :
    128 ≤ Real.sqrt q ∧ Real.sqrt q ≤ ceilSqrt q ∧
      (ceilSqrt q:ℝ) < Real.sqrt q+1 ∧ width q < q := by
  have low : 128 ≤ Real.sqrt q := Real.le_sqrt_of_sq_le (by exact_mod_cast big)
  have above : Real.sqrt q ≤ ceilSqrt q := by rw [ceil_eq]; exact Nat.le_ceil _
  have below : (ceilSqrt q:ℝ) < Real.sqrt q+1 := by
    rw [ceil_eq]; exact Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have w : (32:ℝ)*(ceilSqrt q) < q := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg q),below,low,
      mul_nonneg (show 0≤Real.sqrt q-128 by linarith only [low]) (Real.sqrt_nonneg q)]
  exact ⟨low,above,below,by exact_mod_cast w⟩

/-- At least one sixteenth of each interval passes the affine residue test,
uniformly in the target product, start and invertible step. -/
theorem local_population {q : ℕ} [Fact q.Prime] (big : 16384 ≤ q) (w : Weil q) (s : ShortSums q)
    (n a b : ZMod q) (nz : n≠0) (unit : b≠0) :
    2 * ceilSqrt q ≤ count n a b (width q) := by
  obtain ⟨low,above,below,cap⟩ := size_bounds big
  let R := Real.sqrt q
  have pos : 0 < R := by dsimp [R]; linarith only [low]
  have size : (width q:ℝ)=32*(ceilSqrt q:ℝ) := by simp [width]
  have start : R < (width q:ℝ) := by rw [size]; dsimp [R]; linarith only [low,above]
  have est := progression w s (by omega) n a b nz unit (width q) start cap.le
  have arg : 4*Real.exp 8*(width q)/R ≤ Real.exp 8*(2:ℝ)^8 := by
    apply (div_le_iff₀ pos).mpr
    have factor : 4*(width q:ℝ) ≤ 256*R := by
      rw [size]
      dsimp only [R]
      linarith only [below,low]
    have := mul_le_mul_of_nonneg_left factor (Real.exp_pos 8).le
    nlinarith only [this]
  have logcap : Real.log (4*Real.exp 8*(width q)/R) ≤ 55/4 := by
    have positive : (0:ℝ) < width q := pos.trans start
    have logle := Real.log_le_log (by positivity) arg
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity),Real.log_exp,Real.log_pow] at logle
    linarith only [logle,Real.log_two_lt_d9]
  have err := (abs_le.mp est).1
  have budget := mul_le_mul_of_nonneg_left logcap (show 0 ≤ 2*R+2 by linarith only [pos])
  have result : (2:ℝ)*(ceilSqrt q:ℝ) ≤ count n a b (width q) := by
    change -( (2*R+2)*Real.log (4*Real.exp 8*(width q)/R)) ≤ _ at err
    have linear := (neg_le_neg budget).trans err
    rw [size] at linear
    change 128 ≤ R at low
    change R ≤ (ceilSqrt q:ℝ) at above
    linarith only [linear,above,low]
  exact_mod_cast result

/-- Offsets j in the multiplier interval [t,t+W) that admit an actual mixed
starting position at the lag p*(t+j). -/
noncomputable def useful (p q t W : ℕ) : Finset ℕ := by
  classical
  exact (range W).filter fun j =>
    ∃ a : ZMod (p*q), DedekindLagCounts.mixed ((p*(t+j):ℕ):ZMod (p*q)) a

theorem mem_useful {p q t W j : ℕ} : j ∈ useful p q t W ↔ j < W ∧
    ∃ a : ZMod (p*q), DedekindLagCounts.mixed ((p*(t+j):ℕ):ZMod (p*q)) a := by
  classical
  simp only [useful,mem_filter,mem_range]

private theorem passing {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 5 ≤ p) (t W : ℕ) :
    let S := (range W).filter (fun j : ℕ => (p:ZMod q)*t+p*j ∈ factorSumResidues q (-1))
    useful p q t W = S.filter (fun j => ¬q ∣ p*(t+j)) := by
  classical
  ext j
  simp only [useful,mem_filter]
  constructor
  · rintro ⟨index,a,hit⟩
    have qh : ¬q ∣ p*(t+j) := by
      intro div
      have prod := Nat.Coprime.mul_dvd_of_dvd_of_dvd cop (dvd_mul_right p (t+j)) div
      exact hit.2.2.1 ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr prod)
    have mem := (mixed_iff cop large (dvd_mul_right p (t+j)) qh).mp ⟨a,hit⟩
    exact ⟨⟨index,by simpa only [Nat.cast_mul,Nat.cast_add,mul_add] using mem⟩,qh⟩
  · rintro ⟨⟨index,mem⟩,qh⟩
    exact ⟨index, (mixed_iff cop large (dvd_mul_right p (t+j)) qh).mpr
      (by simpa only [Nat.cast_mul,Nat.cast_add,mul_add] using mem)⟩

private theorem at_most_one {p q W t : ℕ} [Fact q.Prime] (cop : p.Coprime q) (cap : W ≤ q)
    {S : Finset ℕ} (subset : S ⊆ range W) :
    (S.filter fun j => q ∣ p*(t+j)).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨si,di⟩ := mem_filter.mp hi
  obtain ⟨sj,dj⟩ := mem_filter.mp hj
  have iv := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (cop.symm.dvd_of_dvd_mul_left di)
  have jv := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (cop.symm.dvd_of_dvd_mul_left dj)
  rw [Nat.cast_add] at iv jv
  have eq := (ZMod.natCast_eq_natCast_iff ..).mp (add_left_cancel (iv.trans jv.symm))
  exact eq.eq_of_lt_of_lt ((mem_range.mp (subset si)).trans_le cap) ((mem_range.mp (subset sj)).trans_le cap)

/-- Every interval works, even across a multiple of q. At most one entry
is lost there because its cyclic lag is zero. -/
theorem population {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 5 ≤ p) (big : 16384 ≤ q) (w : Weil q) (s : ShortSums q) (t : ℕ) :
    2 * ceilSqrt q ≤ (useful p q t (width q)).card + 1 := by
  classical
  let S := (range (width q)).filter (fun j : ℕ => (p:ZMod q)*t+p*j ∈ factorSumResidues q (-1))
  have punit : (p:ZMod q)≠0 := fun h =>
    (Fact.out : q.Prime).coprime_iff_not_dvd.mp cop.symm ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have localCount : 2*ceilSqrt q ≤ S.card :=
    local_population big w s _ _ _ (neg_ne_zero.mpr one_ne_zero) punit
  have one := at_most_one (p:=p) (q:=q) (t:=t) (S:=S) cop (size_bounds big).2.2.2.le (filter_subset _ _)
  have total := filter_card_add_filter_neg_card_eq_card (s:=S) (p:=fun j => q ∣ p*(t+j))
  rw [passing cop large]
  change 2*ceilSqrt q ≤ (S.filter (fun j => ¬q ∣ p*(t+j))).card + 1
  omega

/-- If every multiplier is strictly between zero and q, the full one-sixteenth
population consists of useful lags. -/
theorem interior_population {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 5 ≤ p) (big : 16384 ≤ q) (w : Weil q) (s : ShortSums q)
    (t : ℕ) (pos : 0 < t) (inside : t + width q ≤ q) :
    2 * ceilSqrt q ≤ (useful p q t (width q)).card := by
  classical
  have punit : (p:ZMod q)≠0 := fun h =>
    (Fact.out : q.Prime).coprime_iff_not_dvd.mp cop.symm ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  rw [passing cop large]
  rw [filter_eq_self.mpr (fun j hj => ?_)]
  · exact local_population big w s _ _ _ (neg_ne_zero.mpr one_ne_zero) punit
  · have jr := mem_range.mp (mem_filter.mp hj).1
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by omega : 0<t+j) (by omega : t+j<q))
      (cop.symm.dvd_of_dvd_mul_left h)

/-- The first useful lag is at most 32*p*ceilSqrt(q), strictly below pq. -/
theorem first_lag {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (large : 5 ≤ p) (big : 16384 ≤ q) (w : Weil q) (s : ShortSums q) :
    ∃ k : ℕ, 0 < k ∧ k ≤ width q ∧ p*k < p*q ∧
      ∃ a : ZMod (p*q), DedekindLagCounts.mixed ((p*k:ℕ):ZMod (p*q)) a := by
  classical
  have cap := (size_bounds big).2.2.2
  have pop := interior_population cop large big w s 1 (by decide) (by omega)
  have cpos : 0 < ceilSqrt q := by
    have above := (size_bounds big).2.1
    have low := (size_bounds big).1
    exact_mod_cast (show (0:ℝ)<ceilSqrt q by linarith only [above,low])
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(useful p q 1 (width q)).card by omega)
  obtain ⟨jl,hit⟩ := mem_useful.mp hj
  exact ⟨1+j,by omega,by omega,Nat.mul_lt_mul_of_pos_left (by omega) (by omega),hit⟩

/-- For ordered primes the same upper bound can be stated using the product
alone, as h ≤ 33*N^(3/4), with fourth powers to keep it integral. -/
theorem product_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (order : p < q)
    (large : 5 ≤ p) (big : 16384 ≤ q) (w : Weil q) (s : ShortSums q) :
    ∃ h : ℕ, 0 < h ∧ h < p*q ∧ h^4 ≤ 33^4*(p*q)^3 ∧
      ∃ a : ZMod (p*q), DedekindLagCounts.mixed (h:ZMod (p*q)) a := by
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr order.ne
  obtain ⟨k,kp,kw,cap,hit⟩ := first_lag cop large big w s
  refine ⟨p*k,Nat.mul_pos (by omega) kp,cap,?_,hit⟩
  have scale : (width q : ℝ) ≤ 33 * Real.sqrt q := by
    have low := (size_bounds big).1
    have high := (size_bounds big).2.2.1
    dsimp [width]
    push_cast
    linarith only [low,high]
  have sq : (width q)^2 ≤ 33^2*q := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (width q)) scale 2
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg q)] at h
    exact_mod_cast h
  have ks := (Nat.pow_le_pow_left kw 2).trans sq
  calc
    (p*k)^4 = p^4*(k^2)^2 := by ring
    _ ≤ p^4*(33^2*q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ks 2)
    _ = (33^4*p^3*q^2)*p := by ring
    _ ≤ (33^4*p^3*q^2)*q := Nat.mul_le_mul_left _ order.le
    _ = 33^4*(p*q)^3 := by ring

section
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

/-- For two distinct 1,024-bit primes, the first useful lag is strictly below
2^1541. Computing the lag from the product requires a separate method. -/
theorem equal_width_1024 {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (order : p < q)
    (lo : 2^1023 ≤ p) (hi : q < 2^1024) (w : Weil q) (s : ShortSums q) :
    ∃ h : ℕ, 0 < h ∧ h < 2^1541 ∧
      ∃ a : ZMod (p*q), DedekindLagCounts.mixed (h:ZMod (p*q)) a := by
  have cop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr order.ne
  have small : 16384 ≤ p := (Nat.pow_le_pow_right (by decide : 0<2)
    (by decide : 14≤1023)).trans lo
  obtain ⟨k,kp,kw,_,hit⟩ := first_lag cop (by omega) (small.trans order.le) w s
  have root : ceilSqrt q ≤ 2^512 := ceilSqrt_le_iff.mpr (by simpa only [←pow_mul] using hi.le)
  have size := kw.trans (Nat.mul_le_mul_left 32 root)
  refine ⟨p*k,Nat.mul_pos (Fact.out : p.Prime).pos kp,?_,hit⟩
  apply (Nat.mul_lt_mul_of_lt_of_le (order.trans hi) size (kp.trans_le size)).trans_le
  rw [show (32:ℕ)=2^5 by decide,←pow_add,←pow_add]

end

end PrimeFactors.DedekindLagWindow
