import PrimeFactors.FactorSumPascalCoefficient
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! Precision of a magnitude observation of the unreduced Pascal coefficient.
The observation retains an interval of consecutive possible integers and may
also retain one native congruence. Only information in those observations
is used when forming the set of possible residues. -/
namespace PrimeFactors.PascalMagnitudeObservation

open Finset
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

abbrev column (N : ℕ) := 2*N.sqrt
noncomputable def entry (N : ℕ) := FactorSumPascalCoefficient.coefficient N (column N)

private theorem choose_lower {n k a : ℕ} (size : a*k≤n+1-k) : a^k≤n.choose k := by
  apply Nat.le_of_mul_le_mul_left (c:=k.factorial) _ (Nat.factorial_pos k)
  calc
    k.factorial*a^k ≤ k^k*a^k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
    _ = (a*k)^k := by rw [mul_pow,Nat.mul_comm]
    _ ≤ (n+1-k)^k := Nat.pow_le_pow_left size _
    _ ≤ n.descFactorial k := Nat.pow_sub_le_descFactorial n k
    _ = k.factorial*n.choose k := Nat.descFactorial_eq_factorial_mul_choose ..

private theorem choose_upper {n k a : ℕ} (size : n≤a*k) : n.choose k≤(3*a)^k := by
  have fact : (k : ℝ)^k/(k.factorial : ℝ) ≤ (3:ℝ)^k := by
    apply (Real.pow_div_factorial_le_exp (x:=(k:ℝ)) (by positivity) k).trans
    have e : Real.exp 1≤(3:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa only [←Real.exp_nat_mul,mul_one] using (pow_le_pow_left₀ (Real.exp_pos 1).le e k)
  have size' : (n : ℝ)≤(a:ℝ)*k := by exact_mod_cast size
  have h : (n.choose k : ℝ) ≤ (3*(a:ℝ))^k := calc
    _ ≤ (n:ℝ)^k/(k.factorial : ℝ) := Nat.choose_le_pow_div k n
    _ ≤ ((a:ℝ)*k)^k/(k.factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) size' _) (by positivity)
    _ = (a:ℝ)^k*((k:ℝ)^k/(k.factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ (a:ℝ)^k*3^k := mul_le_mul_of_nonneg_left fact (by positivity)
    _ = _ := by rw [mul_pow,mul_comm]
  exact_mod_cast h

/-- Uniform size bracket for every full-width product, without assuming
primality, balance, or supplying any factor. -/
theorem magnitude {N : ℕ} (low : 2^2047≤N) (high : N<2^2048) :
    2^(1022*column N)≤entry N ∧ entry N≤2^(1025*column N) := by
  let s := N.sqrt
  have enough : 2*2^1022+2≤s := Nat.le_sqrt'.mpr
    ((by decide +kernel : (2*2^1022+2)^2≤2^2047).trans low)
  have cap : s<2^1024 := Nat.sqrt_lt'.mpr (by simpa only [←pow_mul] using high)
  have sq : s*s≤N := Nat.sqrt_le N
  have start : 1≤N := (by decide : 1≤2^2047).trans low
  have finish : N<s*(s+2)+1 := by
    have := Nat.lt_succ_sqrt' N
    simpa only [show (s+1)^2=s*(s+2)+1 by ring] using (show N<(s+1)^2 from this)
  change 2^(1022*(2*s))≤(N-1).choose (2*s) ∧ (N-1).choose (2*s)≤2^(1025*(2*s))
  rw [pow_mul,pow_mul 2 1025]
  constructor
  · apply choose_lower
    rw [Nat.sub_add_cancel start]
    apply Nat.le_sub_of_add_le
    exact (by nlinarith only [Nat.mul_le_mul_right s enough,sq])
  · apply (choose_upper (a:=2^1023+1) _).trans
    · exact Nat.pow_le_pow_left (by decide +kernel : 3*(2^1023+1)≤2^1025) _
    · have h : s+2≤2*(2^1023+1) := by omega
      exact (show N-1≤s*(s+2) by omega).trans
        ((Nat.mul_le_mul_left s h).trans_eq (by ring))

/-- The margins do not require storing or computing the exact binomial. -/
theorem bit_length {N : ℕ} (low : 2^2047≤N) (high : N<2^2048) :
    1022*column N+1≤(entry N).log2+1 ∧ (entry N).log2+1≤1025*column N+1 := by
  obtain ⟨floor,ceiling⟩:=magnitude low high
  have pos := (pow_pos (by decide : 0<2) _).trans_le floor
  have lg := (Nat.le_log2 pos.ne').mpr floor
  have lg' := Nat.log2_lt pos.ne' |>.mpr
    (ceiling.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
  omega

/-- Residues left possible by the half-open interval and the native observation
that its unknown integer is congruent to r modulo D. -/
noncomputable def residues (N D r lo width : ℕ) : Finset ℕ :=
  ((Ico lo (lo+width)).filter (fun t => t≡r [MOD D])).image (·%N)

private theorem representative {m : ℕ} (pos : 0<m) (lo z : ℕ) (short : z<m) :
    ∃ t, lo≤t ∧ t<lo+m ∧ t≡z [MOD m] := by
  have base := Nat.mod_add_div lo m
  have rm := Nat.mod_lt lo pos
  have eq (b : ℕ) : m*b+z≡z [MOD m] := by simp [Nat.ModEq,Nat.mul_add_mod]
  by_cases passed : z<lo%m
  · refine ⟨m*(lo/m+1)+z,?_,?_,eq _⟩ <;> rw [Nat.mul_add,Nat.mul_one] <;> omega
  · exact ⟨m*(lo/m)+z,by omega,by omega,eq _⟩

/-- An interval containing DN consecutive integers covers every canonical
residue, even after imposing any one native class modulo D coprime to N. -/
theorem saturated {N D r lo width : ℕ} (np : 0<N) (dp : 0<D) (cop : D.Coprime N)
    (wide : D*N≤width) : residues N D r lo width=range N := by
  ext j
  constructor
  · rintro hj
    obtain ⟨t,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mod_lt _ np)
  · intro hj
    let z := Nat.chineseRemainder cop r j
    have short := Nat.chineseRemainder_lt_mul cop r j dp.ne' np.ne'
    obtain ⟨t,left,right,equiv⟩ := representative (Nat.mul_pos dp np) lo z.val short
    have rclass := (equiv.of_dvd (dvd_mul_right D N)).trans z.property.1
    have jclass := (equiv.of_dvd (dvd_mul_left N D)).trans z.property.2
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_Ico.mpr ⟨left,by omega⟩,rclass⟩,
      (show t%N=j%N from jclass).trans (Nat.mod_eq_of_lt (mem_range.mp hj))⟩

/-- The uniform width threshold is exact. Below DN the interval [1,width]
misses residue zero in the native class zero. -/
theorem saturation_threshold {N D width : ℕ} (np : 0<N) (dp : 0<D) (cop : D.Coprime N) :
    (∀ lo r, residues N D r lo width=range N) ↔ D*N≤width := by
  constructor
  · intro full
    have zero : 0∈residues N D 0 1 width := by rw [full]; exact mem_range.mpr np
    obtain ⟨t,mem,nt⟩ := mem_image.mp zero
    obtain ⟨bounds,dt⟩ := mem_filter.mp mem
    obtain ⟨left,right⟩ := mem_Ico.mp bounds
    have div := cop.mul_dvd_of_dvd_of_dvd (Nat.modEq_zero_iff_dvd.mp dt) (Nat.dvd_of_mod_eq_zero nt)
    exact (Nat.le_of_dvd left div).trans (by omega)
  · intro wide lo r
    exact saturated np dp cop wide

/-- Necessary relative interval width to exclude even a single residue.
Here width is the number of consecutive integers in the observation cell. -/
theorem relative_width {N D r lo width d : ℕ} (low : 2^2047≤N) (high : N<2^2048)
    (dp : 0<D) (cop : D.Coprime N) (aux : D≤2^d)
    (excludes : residues N D r lo width≠range N) :
    (width : ℝ)/(entry N : ℝ)<(2:ℝ)^(2048+d)/2^(1022*column N) := by
  have np := (by decide : 0<2^2047).trans_le low
  have narrow : width<D*N := lt_of_not_ge (fun wide => excludes (saturated np dp cop wide))
  have cap : width<2^(2048+d) := by
    rw [add_comm,pow_add]
    exact narrow.trans_le (Nat.mul_le_mul aux high.le)
  have size : (2:ℝ)^(1022*column N)≤entry N := by exact_mod_cast (magnitude low high).1
  apply (div_le_div_of_nonneg_left (Nat.cast_nonneg width) (by positivity) size).trans_lt
  exact div_lt_div_of_pos_right (by exact_mod_cast cap) (by positivity)

/-- At the valid centered reading log E, each residue has an integer witness
consistent with the same absolute logarithmic tolerance and native class. -/
theorem log_aliases {E N D r : ℕ} {ε : ℝ} (ep : 0<E) (np : 0<N) (dp : 0<D)
    (cop : D.Coprime N) (tolerance : ((D*N:ℕ):ℝ)/E≤ε) {j : ℕ} (small : j<N) :
    ∃ t : ℕ, 0<t ∧ t≡r [MOD D] ∧ t%N=j ∧ |Real.log t-Real.log E|≤ε := by
  have member : j∈residues N D r E (D*N) := by
    rw [saturated np dp cop (le_refl _)]; exact mem_range.mpr small
  obtain ⟨t,inside,remainder⟩ := mem_image.mp member
  obtain ⟨bounds,cls⟩ := mem_filter.mp inside
  obtain ⟨left,right⟩ := mem_Ico.mp bounds
  have epos : (0:ℝ)<E := by exact_mod_cast ep
  have tpos : (0:ℝ)<t := by exact_mod_cast ep.trans_le left
  refine ⟨t,ep.trans_le left,cls,remainder,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log epos (by exact_mod_cast left))),
    ←Real.log_div tpos.ne' epos.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos tpos epos)).trans
  apply le_trans _ tolerance
  rw [sub_le_iff_le_add,←div_self epos.ne',←add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast right.le.trans_eq (Nat.add_comm ..)) epos.le

private theorem log_gap {a b : ℕ} (ap : 0<a) (lt : a<b) :
    1/((a:ℝ)+1)≤Real.log b-Real.log a := by
  have pos : (0:ℝ)<a := by exact_mod_cast ap
  have next : (0:ℝ)<a+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos pos next)
  rw [Real.log_div pos.ne' next.ne'] at h
  have algebra : (a:ℝ)/(a+1)-1= -(1/(a+1)) := by field_simp
  rw [algebra] at h
  have inc : Real.log ((a:ℝ)+1) ≤ Real.log b := Real.log_le_log next (by exact_mod_cast lt)
  linarith

/-- Two positive integers cannot both fit a shared logarithm reading with the
stated accuracy unless they are equal. -/
theorem log_unique {E t : ℕ} {y ε : ℝ} (ep : 0<E) (tp : 0<t)
    (actual : |Real.log E-y|≤ε) (alternative : |Real.log t-y|≤ε)
    (accuracy : 2*ε<1/((E:ℝ)+1)) : t=E := by
  have apart := abs_sub_le (Real.log t) y (Real.log E)
  rw [abs_sub_comm y (Real.log E)] at apart
  rcases lt_trichotomy t E with lt|eq|gt
  · have g := log_gap tp lt
    have d : 1/((E:ℝ)+1)≤1/((t:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right lt.le 1)
    have h := neg_abs_le (Real.log t-Real.log E)
    linarith
  · exact eq
  · have g := log_gap ep gt
    have h := le_abs_self (Real.log t-Real.log E)
    linarith

/-- Number of low bits discarded when retaining b significant bits and the
length of the unreduced integer exactly. -/
noncomputable def dropped (N b : ℕ) := (entry N).log2+1-b

noncomputable def first (N b : ℕ) := entry N/2^(dropped N b)*2^(dropped N b)

theorem contains_entry (N b : ℕ) :
    first N b≤entry N ∧ entry N<first N b+2^(dropped N b) := by
  have h := Nat.mod_add_div (entry N) (2^(dropped N b))
  have small := Nat.mod_lt (entry N) (pow_pos (by decide : 0<2) (dropped N b))
  dsimp only [first]
  rw [Nat.mul_comm (entry N / _)]
  omega

/-- Even the exact b-bit magnitude prefix and a prescribed congruence with
D≤2^d leave every residue possible under this bit budget. -/
theorem prefix_saturated {N D b d r : ℕ} (low : 2^2047≤N) (high : N<2^2048)
    (dp : 0<D) (cop : D.Coprime N) (aux : D≤2^d)
    (budget : b+2048+d≤1022*column N+1) :
    residues N D r (first N b) (2^(dropped N b))=range N := by
  apply saturated ((by decide : 0<2^2047).trans_le low) dp cop
  have length := (bit_length low high).1
  have omitted : d+2048≤dropped N b := by unfold dropped; omega
  calc
    _ ≤ 2^d*2^2048 := Nat.mul_le_mul aux high.le
    _ = 2^(d+2048) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) omitted

/-- Enough significant bits yield a singleton observation interval. -/
theorem prefix_exact {N b : ℕ} (low : 2^2047≤N) (high : N<2^2048)
    (enough : 1025*column N+1≤b) :
    dropped N b=0 ∧ first N b=entry N := by
  have length := (bit_length low high).2
  have h : dropped N b=0 := by unfold dropped; omega
  simp [first,h]

/-- A small existing benchmark. Even 371 of the 385 significant bits, combined
with the correct native class modulo seven, retain all 1,247 residues. -/
theorem sample :
    (entry 1247).log2+1=385 ∧ entry 1247%1247=832 ∧ entry 1247%7=4 ∧
    residues 1247 7 4 (first 1247 371) (2^(dropped 1247 371))=range 1247 := by
  let value : ℕ := 56234809817764906679983981970324856645028152904875547506037164871943843589121309671053231553736584968005343805495621
  have eq : entry 1247=value := by
    change (1247-1).choose (column 1247)=value
    rw [show column 1247=70 by decide +kernel,Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have length : (entry 1247).log2+1=385 := by
    have nz : value≠0 := by decide +kernel
    have lo := (Nat.le_log2 nz).mpr (by decide +kernel : 2^384≤value)
    have hi := (Nat.log2_lt nz).mpr (by decide +kernel : value<2^385)
    rw [eq]; omega
  refine ⟨length,?_,?_,?_⟩
  · rw [eq]; decide +kernel
  · rw [eq]; decide +kernel
  · apply saturated (by decide) (by decide) (by decide)
    rw [dropped,length]; decide +kernel

end PrimeFactors.PascalMagnitudeObservation
