import PrimeFactors.QuotientStripMeshResidues

/-!
# Inverse coordinates throughout the first public ratio bin

The primary trace is the sum and the second trace is the smaller coordinate.
The two rounded trace intervals suffice to keep every inverse pair in the
first ratio bin, including points with products different from the target.
-/

set_option exponentiation.threshold 4096

namespace PrimeFactors.QuotientStripFirstRatioBox
open QuotientStripTraceWidth

/-- For the second trace of weights (1,0), the entire rounded interval equals
the public integer-coordinate interval. -/
theorem coordinate_bounds {K l h : ℝ} (ne : firstX K h ≤ lastX K l) :
    lowerTrace K l h 1 0 = firstX K h ∧ upperTrace K l h 1 0 = lastX K l := by
  have V : values K l h 1 0 = Set.Icc (firstX K h : ℝ) (lastX K l : ℝ) := by
    simp [values, trace]
  have ne' : (firstX K h : ℝ) ≤ (lastX K l : ℝ) := by exact_mod_cast ne
  simp [lowerTrace, upperTrace, V, csInf_Icc ne', csSup_Icc ne']

private theorem sqrt_bounds :
    (129:ℝ)/128 ≤ Real.sqrt (33/32) ∧ Real.sqrt (33/32) ≤ 33/32 := by
  constructor
  · exact Real.le_sqrt_of_sq_le (by norm_num)
  · exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)

/-- It is enough for the unrounded factor interval to contain two units of
length; this condition holds throughout the full-width range below. -/
theorem nonempty {K : ℝ} (big : 258 ≤ K) : firstX K (33/32) ≤ lastX K 1 := by
  have rp : 0 < Real.sqrt (33/32) := Real.sqrt_pos.mpr (by norm_num)
  have bound : K/Real.sqrt (33/32) ≤ K-2 := by
    apply (div_le_iff₀ rp).2
    have mul := mul_le_mul_of_nonneg_left sqrt_bounds.1 (by linarith : 0 ≤ K-2)
    linarith only [big,mul]
  have lo := Int.ceil_lt_add_one (K/Real.sqrt (33/32))
  have hi := Int.lt_floor_add_one K
  change ⌈K/Real.sqrt (33/32)⌉ ≤ ⌊K/Real.sqrt 1⌋
  rw [Real.sqrt_one, div_one]
  exact_mod_cast (by linarith only [lo,hi,bound] :
    (⌈K/Real.sqrt (33/32)⌉:ℝ) ≤ (⌊K⌋:ℝ))

private theorem real_sum_range {K L U t : ℝ} (kp : 0 < K) (lp : 0 < L)
    (cap : K ≤ L*Real.sqrt (33/32)) (lt : L ≤ t) (th : t ≤ U) (uk : U ≤ K) :
    2*U ≤ trace K 1 1 t ∧ trace K 1 1 t ≤ 65*L/32 := by
  have tp := lp.trans_le lt
  have root := Real.sq_sqrt (by norm_num : 0 ≤ (33:ℝ)/32)
  have up : 32*K^2 ≤ 33*L^2 := by
    have sq := pow_le_pow_left₀ kp.le cap 2
    rw [mul_pow,root] at sq
    linarith only [sq]
  have tu : t ≤ L*(33/32) :=
    (th.trans uk).trans (cap.trans (mul_le_mul_of_nonneg_left sqrt_bounds.2 lp.le))
  simp only [trace, Nat.cast_one, one_mul]
  constructor
  · rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ tp).2
    nlinarith only [sq_nonneg (t-K),mul_le_mul_of_nonneg_right uk tp.le]
  · rw [← le_sub_iff_add_le']
    apply (div_le_iff₀ tp).2
    nlinarith only [up,mul_nonneg (sub_nonneg.mpr lt) (sub_nonneg.mpr tu)]

/-- Every admitted sum is at least twice the largest candidate coordinate,
and at most 65/32 times the smallest. Rounding respects both inequalities. -/
theorem rounded_bounds {K : ℝ} (kp : 0 < K) (ne : firstX K (33/32) ≤ lastX K 1)
    {z : ℤ} (hz : z ∈ Set.Icc (lowerTrace K 1 (33/32) 1 1) (upperTrace K 1 (33/32) 1 1)) :
    2*lastX K 1 ≤ z ∧ 32*z ≤ 65*firstX K (33/32) := by
  let L : ℝ := firstX K (33/32)
  let U : ℝ := lastX K 1
  let V := values K 1 (33/32) 1 1
  have lu : L ≤ U := by dsimp [L,U]; exact_mod_cast ne
  have uk : U ≤ K := by simpa [U,lastX] using Int.floor_le K
  have rp : 0 < Real.sqrt (33/32) := Real.sqrt_pos.mpr (by norm_num)
  have rounded : K/Real.sqrt (33/32) ≤ L := Int.le_ceil _
  have lp := (div_pos kp rp).trans_le rounded
  have cap := (div_le_iff₀ rp).mp rounded
  have ranges (v) (hv : v ∈ V) : 2*U ≤ v ∧ v ≤ 65*L/32 := by
    obtain ⟨t, ⟨lt, th⟩, rfl⟩ := hv
    exact real_sum_range kp lp cap lt th uk
  have non : V.Nonempty := ⟨trace K 1 1 L, L, ⟨le_rfl, lu⟩, rfl⟩
  have bottom := le_csInf non (fun v hv => (ranges v hv).1)
  have top := csSup_le non (fun v hv => (ranges v hv).2)
  have lo : sInf V ≤ (z:ℝ) := (Int.le_ceil _).trans (by exact_mod_cast hz.1)
  have hi : (z:ℝ) ≤ sSup V := (by exact_mod_cast hz.2 : (z:ℝ) ≤ (⌊sSup V⌋:ℝ)).trans (Int.floor_le _)
  constructor
  · have h := bottom.trans lo
    dsimp [U] at h
    exact_mod_cast h
  · have h : 32*(z:ℝ) ≤ 65*L := by linarith only [hi,top]
    dsimp [L] at h
    exact_mod_cast h

/-- Inverse image of the rounded rectangle under (z,w)=(x+y,x). -/
theorem inverse {K : ℝ} (kp : 0 < K) (ne : firstX K (33/32) ≤ lastX K 1)
    {z w : ℤ} (hz : z ∈ Set.Icc (lowerTrace K 1 (33/32) 1 1) (upperTrace K 1 (33/32) 1 1))
    (hw : w ∈ Set.Icc (lowerTrace K 1 (33/32) 1 0) (upperTrace K 1 (33/32) 1 0)) :
    0 < w ∧ w ≤ z-w ∧ 32*(z-w) ≤ 33*w := by
  obtain ⟨a,b⟩ := coordinate_bounds ne
  obtain ⟨hzl,hzh⟩ := rounded_bounds kp ne hz
  rw [a,b] at hw
  have lo := hw.1
  have hi := hw.2
  have rp : 0 < Real.sqrt (33/32) := Real.sqrt_pos.mpr (by norm_num)
  have pos : (0:ℝ) < (firstX K (33/32):ℝ) := (div_pos kp rp).trans_le (Int.le_ceil _)
  have pi : 0 < firstX K (33/32) := by exact_mod_cast pos
  omega

private theorem scale_sqrt {K T : ℝ} (kp : 0 ≤ K) (tp : 0 < T)
    (lo : 2*T^2 ≤ K^2) (hi : K^2 ≤ 3*T^2) : 5*T/4 ≤ K ∧ K ≤ 7*T/4 := by
  constructor
  · exact (sq_le_sq₀ (by positivity) kp).mp (by nlinarith only [lo,sq_nonneg T])
  · exact (sq_le_sq₀ kp (by positivity)).mp (by nlinarith only [hi,sq_nonneg T])

private theorem upper_padding {x y K T : ℝ} (tp : 0<T) (kh : K ≤ 7*T/4) (cap : x ≤ K)
    (rate : 32*y ≤ 33*x) : y < 2*T := by linarith

/-- In this explicit numerical part of the 2048-bit range, even inverse pairs
with an incorrect product have both coordinates between the 1024-bit endpoints. -/
theorem full_width {N : ℕ} (nlo : 2^2047 ≤ N) (nhi : N ≤ 3*2^2046) {z w : ℤ}
    (hz : z ∈ Set.Icc (lowerTrace (Real.sqrt N) 1 (33/32) 1 1)
      (upperTrace (Real.sqrt N) 1 (33/32) 1 1))
    (hw : w ∈ Set.Icc (lowerTrace (Real.sqrt N) 1 (33/32) 1 0)
      (upperTrace (Real.sqrt N) 1 (33/32) 1 0)) :
    2^1023 ≤ w ∧ w ≤ z-w ∧ 32*(z-w) ≤ 33*w ∧ z-w < 2^1024 := by
  let K := Real.sqrt (N:ℝ)
  let T : ℝ := 2^1023
  have kp : 0 ≤ K := Real.sqrt_nonneg _
  have tp : 0 < T := by dsimp [T]; positivity
  have ks : K^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have qlo : 2*T^2 ≤ K^2 := by
    rw [ks]
    exact (by norm_num [T] : 2*T^2 = (2:ℝ)^2047).le.trans (by exact_mod_cast nlo)
  have qhi : K^2 ≤ 3*T^2 := by
    rw [ks]
    exact (by exact_mod_cast nhi : (N:ℝ) ≤ 3*2^2046).trans_eq (by norm_num [T])
  obtain ⟨kl,kh⟩ := scale_sqrt kp tp qlo qhi
  have big : 258 ≤ K := (by norm_num [T] : 258 ≤ 5*T/4).trans kl
  have ne := nonempty big
  obtain ⟨_,ord,ratio⟩ := inverse (by linarith : 0<K) ne hz hw
  obtain ⟨a,b⟩ := coordinate_bounds ne
  change w ∈ Set.Icc (lowerTrace K 1 (33/32) 1 0) (upperTrace K 1 (33/32) 1 0) at hw
  rw [a,b] at hw
  have wp : T ≤ (w:ℝ) := by
    have rp : 0 < Real.sqrt (33/32) := Real.sqrt_pos.mpr (by norm_num)
    have bound : T ≤ K/Real.sqrt (33/32) := (le_div_iff₀ rp).2
      (by nlinarith only [kl,mul_le_mul_of_nonneg_left sqrt_bounds.2 tp.le,tp.le])
    exact (bound.trans (Int.le_ceil _)).trans (by exact_mod_cast hw.1)
  have cap : (w:ℝ) ≤ K := (by exact_mod_cast hw.2 : (w:ℝ) ≤ (lastX K 1:ℝ)).trans
    (by simpa [lastX] using Int.floor_le K)
  have rate : 32*((z:ℝ)-w) ≤ 33*w := by exact_mod_cast ratio
  have high : (z:ℝ)-w < 2*T := upper_padding tp kh cap rate
  have wy : 2*(2:ℝ)^1023 = 2^1024 := by norm_num
  dsimp [T] at wp high
  rw [wy] at high
  exact ⟨by exact_mod_cast wp,ord,ratio,by exact_mod_cast high⟩

private theorem sum_error {K x : ℝ} (xp : 0<x) :
    trace K 1 1 x - 2*K = (K-x)^2/x := by
  simp only [trace, Nat.cast_one, one_mul]
  field_simp [xp.ne']
  ring

/-- The excess over twice the square root at the exact outer endpoint. -/
theorem endpoint_excess {K δ : ℝ} (kp : 0<K) (dp : 0≤δ) :
    let r := Real.sqrt (1+δ)
    trace K 1 1 (K/r) - 2*K = K*δ^2/(r*(1+r)^2) := by
  let r := Real.sqrt (1+δ)
  have rp : 0<r := Real.sqrt_pos.mpr (by linarith)
  have rs : r^2 = 1+δ := Real.sq_sqrt (by linarith)
  have delta : δ = (r-1)*(1+r) := by linarith only [rs]
  change trace K 1 1 (K/r) - 2*K = K*δ^2/(r*(1+r)^2)
  rw [sum_error (div_pos kp rp),delta]
  field_simp [kp.ne',rp.ne',(by positivity : 1+r≠0)]
  ring

/-- The largest excess in the first ratio bin is attained at its lower
real-coordinate endpoint; its quadratic upper bound has leading constant 1/4. -/
theorem first_bin_excess {K δ x : ℝ} (kp : 0<K) (dp : 0≤δ)
    (lo : K/Real.sqrt (1+δ) ≤ x) (hi : x≤K) :
    0 ≤ trace K 1 1 x - 2*K ∧ trace K 1 1 x - 2*K ≤ K*δ^2/4 := by
  let r := Real.sqrt (1+δ)
  have r1 : 1≤r := Real.le_sqrt_of_sq_le (by linarith)
  have rp : 0<r := by linarith only [r1]
  have ep := div_pos kp rp
  have xp : 0<x := ep.trans_le lo
  have endpoint := endpoint_excess kp dp
  change trace K 1 1 (K/r)-2*K = K*δ^2/(r*(1+r)^2) at endpoint
  rw [sum_error ep] at endpoint
  have sq : (K-x)^2 ≤ (K-K/r)^2 := pow_le_pow_left₀ (sub_nonneg.mpr hi) (by linarith only [lo]) 2
  have den : 4 ≤ r*(1+r)^2 := by
    have small : (2:ℝ)^2 ≤ (1+r)^2 := pow_le_pow_left₀ (by norm_num) (by linarith only [r1]) 2
    nlinarith only [small,mul_nonneg (sub_nonneg.mpr r1) (sq_nonneg (1+r))]
  rw [sum_error xp]
  refine ⟨by positivity, ?_⟩
  calc (K-x)^2/x ≤ (K-K/r)^2/x := div_le_div_of_nonneg_right sq xp.le
    _ ≤ (K-K/r)^2/(K/r) := div_le_div_of_nonneg_left (sq_nonneg _) ep lo
    _ = K*δ^2/(r*(1+r)^2) := endpoint
    _ ≤ K*δ^2/4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) den

/-- Inward coordinate rounding can only shorten this spread; an empty real
factor interval gives a zero-width trace by the real complete-order convention. -/
theorem first_bin_width {K δ : ℝ} (kp : 0<K) (dp : 0≤δ) :
    (upperTrace K 1 (1+δ) 1 1:ℝ) - (lowerTrace K 1 (1+δ) 1 1:ℝ) ≤ K*δ^2/4 := by
  let l := firstX K (1+δ)
  let h := lastX K 1
  let V := values K 1 (1+δ) 1 1
  by_cases ne : l≤h
  · have non : V.Nonempty := ⟨trace K 1 1 l,l,⟨le_rfl,by exact_mod_cast ne⟩,rfl⟩
    have ends (v) (hv : v ∈ V) : 2*K ≤ v ∧ v ≤ 2*K+K*δ^2/4 := by
      obtain ⟨x,⟨lo,hi⟩,rfl⟩ := hv
      have xlo := (Int.le_ceil (K/Real.sqrt (1+δ))).trans lo
      have xhi : x≤K := hi.trans (by simpa [lastX] using Int.floor_le K)
      obtain ⟨a,b⟩ := first_bin_excess kp dp xlo xhi
      exact ⟨by linarith only [a],by linarith only [b]⟩
    have bot := le_csInf non (fun v hv => (ends v hv).1)
    have top := csSup_le non (fun v hv => (ends v hv).2)
    change (⌊sSup V⌋:ℝ) - (⌈sInf V⌉:ℝ) ≤ _
    linarith only [Int.floor_le (sSup V), Int.le_ceil (sInf V),top,bot]
  · have empty : V = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      rintro v ⟨x,⟨lo,hi⟩,_⟩
      exact ne (by exact_mod_cast lo.trans hi)
    change (⌊sSup V⌋:ℝ) - (⌈sInf V⌉:ℝ) ≤ _
    rw [empty]
    simp only [Real.sSup_empty, Real.sInf_empty, Int.floor_zero,Int.ceil_zero,Int.cast_zero,sub_self]
    positivity

/-- These are spans of integer sums, with both real extrema rounded inward. -/
theorem dyadic_cutoffs {K : ℝ} (kp : 0<K) (cap : K < 2^1024) :
    let span (e : ℕ) := upperTrace K 1 (1+1/2^e) 1 1 - lowerTrace K 1 (1+1/2^e) 1 1
    span 504 < 2^14 ∧ span 508 < 64 ∧ span 511 < 1 := by
  have at_exp (e : ℕ) :
      (upperTrace K 1 (1+1/2^e) 1 1:ℝ) - (lowerTrace K 1 (1+1/2^e) 1 1:ℝ) <
        2^1024*(1/(2:ℝ)^e)^2/4 := by
    apply (first_bin_width kp (show (0:ℝ) ≤ 1/2^e by positivity)).trans_lt
    gcongr
  have a := at_exp 504
  have b := at_exp 508
  have c := at_exp 511
  rw [show (2:ℝ)^1024*(1/2^504)^2/4=2^14 by norm_num] at a
  rw [show (2:ℝ)^1024*(1/2^508)^2/4=64 by norm_num] at b
  rw [show (2:ℝ)^1024*(1/2^511)^2/4=1 by norm_num] at c
  exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩

/-- The actual sum is in the executable rounded trace interval whenever the
two factors satisfy the first-bin ratio promise. -/
theorem factor_sum_mem {N p q : ℕ} (pp : 0<p) (order : p≤q) (prod : p*q=N)
    {δ : ℝ} (dp : 0≤δ) (ratio : (q:ℝ)≤(1+δ)*p) :
    let K := Real.sqrt N
    (p+q:ℤ) ∈ Set.Icc (lowerTrace K 1 (1+δ) 1 1) (upperTrace K 1 (1+δ) 1 1) := by
  let K := Real.sqrt (N:ℝ)
  let r := Real.sqrt (1+δ)
  have pos : (0:ℝ)<p := by exact_mod_cast pp
  have qp : (p:ℝ)≤q := by exact_mod_cast order
  have ks : K^2 = (p:ℝ)*q := by
    rw [←Nat.cast_mul,prod]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have posq : 0<q := pp.trans_le order
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast prod ▸ Nat.mul_pos pp posq)
  have rp : 0<r := Real.sqrt_pos.mpr (by linarith)
  have rs : r^2=1+δ := Real.sq_sqrt (by linarith)
  have kleft : K/r≤p := by
    apply (div_le_iff₀ rp).2
    apply (sq_le_sq₀ kp.le (mul_nonneg pos.le rp.le)).mp
    rw [ks,mul_pow,rs]
    nlinarith only [mul_le_mul_of_nonneg_left ratio pos.le]
  have kright : (p:ℝ)≤K := by
    apply (sq_le_sq₀ pos.le kp.le).mp
    rw [ks,pow_two]
    exact mul_le_mul_of_nonneg_left qp pos.le
  have Xlo : firstX K (1+δ) ≤ (p:ℤ) := Int.ceil_le.mpr (by simpa using kleft)
  have Xhi : (p:ℤ) ≤ lastX K 1 := by
    apply Int.le_floor.mpr
    simpa using kright
  let V := values K 1 (1+δ) 1 1
  have mem : ((p:ℝ)+q) ∈ V := by
    refine ⟨(p:ℝ),⟨by exact_mod_cast Xlo,by exact_mod_cast Xhi⟩,?_⟩
    simp only [trace,Nat.cast_one,one_mul,ks]
    field_simp [pos.ne']
  have bounds (v) (h : v ∈ V) : 2*K ≤ v ∧ v ≤ 2*K + K*δ^2/4 := by
    obtain ⟨x,⟨lo,hi⟩,rfl⟩ := h
    have xl := (Int.le_ceil (K/Real.sqrt (1+δ))).trans lo
    have xh : x≤K := hi.trans (by simpa [lastX] using Int.floor_le K)
    obtain ⟨a,b⟩ := first_bin_excess kp dp xl xh
    exact ⟨by linarith only [a],by linarith only [b]⟩
  have hi := le_csSup (show BddAbove V from ⟨_,fun v h => (bounds v h).2⟩) mem
  have lo := csInf_le (show BddBelow V from ⟨_,fun v h => (bounds v h).1⟩) mem
  exact ⟨Int.ceil_le.mpr (by simpa using lo),Int.le_floor.mpr (by simpa using hi)⟩

/-- At relative width 2⁻⁵⁰⁸ a supplied sum residue modulo 64 resolves
the sum uniquely; at 2⁻⁵¹¹ the bin alone does so. -/
theorem dyadic_uniqueness {K : ℝ} (kp : 0<K) (cap : K<2^1024) :
    let bins (e : ℕ) := Set.Icc (lowerTrace K 1 (1+1/2^e) 1 1) (upperTrace K 1 (1+1/2^e) 1 1)
    (∀ z ∈ bins 508, ∀ w ∈ bins 508, z ≡ w [ZMOD 64] → z=w) ∧
    (∀ z ∈ bins 511, ∀ w ∈ bins 511, z=w) := by
  obtain ⟨_,a,b⟩ := dyadic_cutoffs kp cap
  dsimp only at a b
  constructor
  · intro z ⟨zl,zh⟩ w ⟨wl,wh⟩ same
    obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp same
    omega
  · intro z ⟨zl,zh⟩ w ⟨wl,wh⟩
    omega

open QuotientStripMeshResidues QuotientStripResidueRectangle QuotientStripNeighborCertificate in
/-- The first public bin contains this many distinct trace pairs whose inverse
coordinates have the promised bit widths and ratio and pass the scalar
congruence, yet have the wrong product. -/
theorem false_population {N : ℕ} (nlo : 2^2047≤N) (nhi : N≤3*2^2046) {x₀ y₀ : ℤ}
    (xu : IsUnit (x₀ : ZMod 64)) (compatible : x₀*y₀ ≡ N [ZMOD 64]) :
    let K := Real.sqrt N
    let lo := lowerTrace K 1 (33/32)
    let hi := upperTrace K 1 (33/32)
    let C := candidates 64 1021 1 1 1 0 x₀ y₀ (lo 1 1) (hi 1 1) (lo 1 0) (hi 1 0) N
    2^1976 ≤ (C.filter fun pt => 2^1023 ≤ pt.2 ∧ pt.2 ≤ pt.1-pt.2 ∧
      32*(pt.1-pt.2) ≤ 33*pt.2 ∧ pt.1-pt.2 < 2^1024 ∧ pt.2*(pt.1-pt.2) ≠ (N:ℤ)).card := by
  let K := Real.sqrt (N:ℝ)
  let lo := lowerTrace K 1 (33/32)
  let hi := upperTrace K 1 (33/32)
  let C := candidates 64 1021 1 1 1 0 x₀ y₀ (lo 1 1) (hi 1 1) (lo 1 0) (hi 1 0) N
  have raw := (bin_population (c:=32) (a:=1) (b:=1) (u:=1) (v:=0) nlo
    (by decide) (by decide) xu (by norm_num) compatible).2
  have count : 2^1976 ≤ (C.filter fun pt => pt.2*(pt.1-pt.2) ≠ (N:ℤ)).card := by
    have cx (z w : ℤ) : coordX 1 1 1 0 z w = w := by simp [coordX]
    have cy (z w : ℤ) : coordY 1 1 1 0 z w = z-w := by simp [coordY]
    simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, show (32:ℝ)/32=1 by norm_num,
      show ((32:ℝ)+1)/32=33/32 by norm_num, cx, cy] at raw
    exact raw
  apply count.trans
  apply Finset.card_le_card
  intro pt hp
  obtain ⟨hm,bad⟩ := Finset.mem_filter.mp hp
  obtain ⟨mz,mw⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hm).1
  obtain ⟨zl,zh,_⟩ := mem_lane.mp mz
  obtain ⟨wl,wh,_⟩ := mem_lane.mp mw
  obtain ⟨lb,ord,ratio,ub⟩ := full_width nlo nhi (z:=pt.1) (w:=pt.2) ⟨zl,zh⟩ ⟨wl,wh⟩
  exact Finset.mem_filter.mpr ⟨hm,lb,ord,ratio,ub,bad⟩

end PrimeFactors.QuotientStripFirstRatioBox
