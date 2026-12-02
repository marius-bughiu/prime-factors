import PrimeFactors.OddPrefixSineDistance

/-! Spectral mass and exact energy of the normalized four-sine signal.
When frequencies coincide, the integral coefficients combine before their
absolute values are counted. -/
namespace PrimeFactors.OddGridSineSpectralMass

open Finset OddPrefixSineWave
open private plus minus tally coefficient wave expansion extract from PrimeFactors.OddPrefixSineDistance
open scoped ComplexConjugate

/-- The signed multiplicity of a frequency in the sixteen-term expansion. -/
noncomputable def coeff {l : ℕ} (a b c e k : ZMod l) : ℤ := coefficient a b c e k

/-- Sum of the absolute integer multiplicities, after collecting repeated frequencies. -/
noncomputable def mass {l : ℕ} [NeZero l] (a b c e : ZMod l) : ℝ :=
  ∑ k : ZMod l, |(coeff a b c e k : ℝ)|

private theorem tally_nonneg {l : ℕ} (f : Fin 8 → ZMod l) (k : ZMod l) : 0≤tally f k :=
  sum_nonneg fun _ _ => by split <;> decide

private theorem tally_sum {l : ℕ} [NeZero l] (f : Fin 8 → ZMod l) : ∑ k : ZMod l, tally f k=8 := by
  classical
  simp only [tally]
  rw [sum_comm]
  simp

/-- The absolute coefficient mass cannot exceed the sixteen original terms. -/
theorem mass_le_sixteen {l : ℕ} [NeZero l] (a b c e : ZMod l) : mass a b c e ≤ 16 := by
  have cmp (k : ZMod l) :
      |coeff a b c e k| ≤ tally (plus a b c e) k+tally (minus a b c e) k := by
    simpa only [coeff,coefficient,abs_of_nonneg (tally_nonneg _ _)] using
      (abs_sub (tally (plus a b c e) k) (tally (minus a b c e) k))
  have h := sum_le_sum (fun k (_ : k∈(univ : Finset (ZMod l))) => cmp k)
  rw [sum_add_distrib,tally_sum,tally_sum] at h
  unfold mass
  exact_mod_cast h

/-- Every sample is bounded by the mass of its collected coefficients. -/
theorem magnitude_le {l : ℕ} [NeZero l] (a b c e t : ZMod l) :
    |16*signal a b c e t| ≤ mass a b c e := by
  have h := (congrArg norm (expansion a b c e t)).trans_le (norm_sum_le ..)
  simpa only [mass,coeff,wave,ZMod.stdAddChar_apply, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤16),Complex.norm_ofNat,Complex.norm_intCast] using h

private theorem reverse_expansion {l : ℕ} [NeZero l] (a b c e t : ZMod l) :
    (16:ℂ)*(signal a b c e t:ℂ)=∑ k, (coeff a b c e k:ℂ)*wave t (-k) := by
  have h := congrArg (fun z : ℂ => conj z) (expansion a b c e t)
  simpa only [map_mul, Complex.conj_ofNat,Complex.conj_ofReal, map_sum,map_intCast,
    wave,conjugate,mul_neg,coeff] using h

/-- Orthogonality identifies the exact second moment, including coincidences
of any of the sixteen signed frequencies. -/
theorem parseval {l : ℕ} [NeZero l] (a b c e : ZMod l) :
    ∑ t : ZMod l,(16*signal a b c e t)^2 = (l:ℝ)*∑ k : ZMod l,(coeff a b c e k:ℝ)^2 := by
  let F (t : ZMod l) : ℂ := 16*(signal a b c e t:ℂ)
  let C (k : ZMod l) : ℂ := (coeff a b c e k:ℂ)
  have identity : ∑ t : ZMod l,(F t)^2 = (l:ℂ)*∑ k : ZMod l, (C k)^2 := by
    calc
      _ = ∑ t, ∑ k, C k*(F t*wave t (-k)) := by
        apply sum_congr rfl
        intro t _
        rw [sq]
        conv_lhs => rhs; rw [show F t=∑ k,C k*wave t (-k) from reverse_expansion ..]
        rw [mul_sum]
        apply sum_congr rfl
        intro _ _; ring
      _ = ∑ k, C k*((l:ℂ)*C k) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        rw [←mul_sum]
        exact congrArg (C k * ·) (extract a b c e k)
      _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl
        intro _ _; ring
  apply Complex.ofReal_injective
  push_cast
  exact identity

/-- An integer coefficient's square is at least its absolute value. -/
theorem energy_ge {l : ℕ} [NeZero l] (a b c e : ZMod l) :
    (l:ℝ)*mass a b c e ≤ ∑ t : ZMod l, (16*signal a b c e t)^2 := by
  rw [parseval]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro k _
  let z := coeff a b c e k
  have sqbound : |z|≤z^2 := by
    rw [←sq_abs]
    have h := abs_nonneg z
    by_cases zero : |z|=0
    · simp [zero]
    · have h' : 1≤|z| := by omega
      nlinarith only [mul_nonneg h (sub_nonneg.mpr h')]
  exact_mod_cast sqbound

/-- A nonzero site makes the mass strictly positive. -/
theorem mass_pos {l : ℕ} [NeZero l] (a b c e : ZMod l) {t : ZMod l}
    (nz : signal a b c e t≠0) : 0<mass a b c e :=
  (abs_pos.mpr (mul_ne_zero (by norm_num) nz)).trans_le (magnitude_le a b c e t)

/-- For odd prime width and four unit multipliers, one mass simultaneously
bounds every site from above and the complete squared energy from below. -/
theorem bounds {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    ∃ M : ℝ, 0<M ∧ M≤16 ∧ (∀ t, |16*signal a.val b.val c.val e.val t|≤M) ∧
        (l:ℝ)*M ≤ ∑ t : ZMod l, (16*signal a.val b.val c.val e.val t)^2 := by
  refine ⟨mass a.val b.val c.val e.val,mass_pos _ _ _ _ (t:=1) ?_,mass_le_sixteen ..,(fun t => magnitude_le _ _ _ _ t),energy_ge ..⟩
  simp only [signal,one_mul,mul_ne_zero_iff]
  exact ⟨⟨⟨sine_ne_zero lo a.ne_zero,sine_ne_zero lo b.ne_zero⟩,sine_ne_zero lo c.ne_zero⟩,sine_ne_zero lo e.ne_zero⟩

end PrimeFactors.OddGridSineSpectralMass
