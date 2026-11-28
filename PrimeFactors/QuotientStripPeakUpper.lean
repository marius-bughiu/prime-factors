import PrimeFactors.QuotientStripCoverUpper

/-! Peak charge counts all bin visits plus the largest single-bin label count. -/

namespace PrimeFactors.QuotientStripPeakUpper
open QuotientStripCoverUpper QuotientStripCoverBudget QuotientStripAdaptiveTrace

/-- All visits plus the maximum number of integer labels in one bin. -/
noncomputable def peak {n h d : ℕ} {scale : ℝ} (P : Partition n h d scale) (K : ℝ) : ℕ :=
  n + Finset.univ.sup fun i => labels K (left i) (right i) (P.a i) (P.b i)

theorem peak_le {n h d : ℕ} {scale K : ℝ} (P : Partition n h d scale)
    (kp : 0 < K) (ks : K < scale) : peak P K ≤ n+h :=
  Nat.add_le_add_left (Finset.sup_le (fun i _ => P.count i K kp ks)) n

/-- Enclose each bin on the public grid using a denominator cap and a single
bound on the linear and quadratic variations. -/
noncomputable def capped_grid (M Q H : ℕ) (scale : ℝ) (mp : 0 < M) (qp : 0 < Q)
    (cert : scale * ((1/(M:ℝ))/(2*((Q:ℝ)+1)) + Q*(1/(M:ℝ))^2/16) ≤ H) :
    Partition M H Q scale := by
  classical
  have pos : 0 < (M:ℝ) := by exact_mod_cast mp
  have rows (i : Fin M) : ∃ a b : ℕ,
      (0 < b ∧ b ≤ Q ∧ b ≤ a ∧ a ≤ 2*Q ∧ a.Coprime b) ∧
        ∀ K : ℝ, 0 < K → K < scale → labels K (left i) (right i) a b ≤ H := by
    obtain ⟨one, order, two, width⟩ := endpoints i
    obtain ⟨a,b,bpos,cap,ab,ba,co,all⟩ := capped (Kmax := scale) one order two
      width.le qp (by positivity) (le_refl _)
    refine ⟨a,b,⟨bpos,cap,ab,ba,co⟩,?_⟩
    intro K kp size
    have span := (all K kp size).2.trans_le cert
    have short : QuotientStripTraceWidth.upperTrace K (left i) (right i) a b -
        QuotientStripTraceWidth.lowerTrace K (left i) (right i) a b < (H:ℤ) := by exact_mod_cast span
    rw [labels, Int.card_Icc]
    omega
  choose a b weights count using rows
  exact ⟨a,b,mp,weights,count⟩

/-- With B² bins and denominator cap 2B, the cost per bin follows from
the variation coefficient 3/(8B³). -/
noncomputable def square_grid (B H : ℕ) (bp : 0 < B) (scale : ℝ) (sp : 0 ≤ scale)
    (ks : scale*(3/(8*(B:ℝ)^3)) ≤ H) : Partition (B^2) H (2*B) scale := by
  apply capped_grid _ _ _ _ (by positivity) (by positivity)
  apply le_trans _ ks
  apply mul_le_mul_of_nonneg_left _ sp
  push_cast
  calc
    _ ≤ (1/(B:ℝ)^2)/(2*(2*(B:ℝ))) + (2*B)*(1/(B:ℝ)^2)^2/16 := by gcongr; linarith
    _ = 3/(8*(B:ℝ)^3) := by
      have : 0 < (B:ℝ) := by exact_mod_cast bp
      field_simp
      ring

/-- Below scale B⁵ the maximum enclosure contains at most B² integers. -/
noncomputable def grid (B : ℕ) (bp : 0 < B) : Partition (B^2) (B^2) (2*B) ((B:ℝ)^5) := by
  apply square_grid _ _ bp _ (by positivity)
  have pos : 0 < (B:ℝ) := by exact_mod_cast bp
  push_cast
  calc
    _ = (3/8)*(B:ℝ)^2 := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)

/-- Product-uniform fifth-power certificate over the full ratio interval. -/
theorem fifth_power {N : ℕ} (np : 0 < N) :
    ∃ (B : ℕ) (bp : 0 < B), N < B^10 ∧ (peak (grid B bp) (Real.sqrt N))^5 ≤ 32768*N := by
  have ex : ∃ t : ℕ, N < (t+1)^10 :=
    ⟨N, (Nat.lt_succ_self N).trans_le (Nat.le_self_pow (by decide) _)⟩
  let t := Nat.find ex
  have high : N < (t+1)^10 := Nat.find_spec ex
  have tp : 0 < t := by
    by_contra! zero
    rw [show t=0 by omega] at high
    norm_num at high
    omega
  have low : t^10 ≤ N := by
    have prev := Nat.find_min ex (show t-1 < t by omega)
    simpa only [show t-1+1=t by omega, not_lt] using prev
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have scale : Real.sqrt N < (((t+1:ℕ):ℝ))^5 := by
    apply (Real.sqrt_lt' (by positivity)).2
    rw [← pow_mul]
    exact_mod_cast high
  have base := peak_le (grid (t+1) (Nat.succ_pos t)) kp scale
  have power := Nat.pow_le_pow_left (show t+1 ≤ 2*t by omega) 10
  refine ⟨t+1,Nat.succ_pos t,high,?_⟩
  calc
    _ ≤ ((t+1)^2+(t+1)^2)^5 := Nat.pow_le_pow_left base 5
    _ = 32*(t+1)^10 := by ring
    _ ≤ 32*(2*t)^10 := Nat.mul_le_mul_left _ power
    _ = 32768*t^10 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ low

set_option exponentiation.threshold 4096 in
/-- For 2^409 bins the dyadic denominator cap 2^206 makes both variation
terms at most 2^408 at the full-size scale. -/
noncomputable def dyadic : Partition (2^409) (2^409) (2^206) (2^1024) := by
  apply capped_grid _ _ _ _ (by positivity) (by positivity)
  norm_num

set_option exponentiation.threshold 4096 in
/-- At 2048 bits the 2^409-bin grid has at most 2^409 labels in any bin,
giving peak charge at most 2^410. -/
theorem full_width {N : ℕ} (np : 0<N) (hi : N<2^2048) :
    peak dyadic (Real.sqrt N) ≤ 2^410 := by
  have kp := Real.sqrt_pos.mpr (show (0:ℝ)<N by exact_mod_cast np)
  have small : Real.sqrt N < 2^1024 := by
    apply (Real.sqrt_lt' (by positivity)).2
    exact_mod_cast (show N < (2^1024)^2 from hi.trans_le (by norm_num))
  exact (peak_le _ kp small).trans (by norm_num)

end PrimeFactors.QuotientStripPeakUpper
