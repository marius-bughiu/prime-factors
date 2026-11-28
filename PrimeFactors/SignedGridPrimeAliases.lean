import PrimeFactors.DivisorFourierSupport
import PrimeFactors.SignedGridDivisorResponse
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.Data.Complex.ExponentialBounds

/-!
# Individual divisor coefficients in a signed combination of grids

At N=pq the shifted degrees N+pj are composites and have precisely the
divisibility masks of j for periods below p. Their coefficients are large
because q+j is a proper divisor. Positive and negative contributions to the
sum may cancel. All weights target the residue of N in their respective grids.
-/
namespace PrimeFactors.SignedGridPrimeAliases
open Finset DivisorAliasInterval
open scoped Classical
set_option exponentiation.threshold 8192

/-- Multiplier of a coefficient at n when each grid selects the residue of N. -/
noncomputable def multiplier (B : ℕ) (w : ℕ→ℝ) (N n : ℕ) :=
  ∑ m∈Icc 1 B, if n%m=N%m then w m else 0

/-- Explicitly interchange the sums in the combined real bin means. -/
theorem signed_mean (B D N : ℕ) (w : ℕ→ℝ) :
    (∑ m∈Icc 1 B, w m * ∑ n∈(Icc 2 D).filter (fun k => k%m=N%m), (coeff n:ℝ)) =
    ∑ n∈Icc 2 D, multiplier B w N n*(coeff n:ℝ) := by
  simp only [sum_filter,mul_sum,mul_ite,mul_zero,multiplier,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]

theorem target (B N : ℕ) (w : ℕ→ℝ) : multiplier B w N N=∑ m∈Icc 1 B,w m := by simp [multiplier]

theorem shifted {p q B : ℕ} (hp : p.Prime) (short : B<p) (w : ℕ→ℝ) (j : ℕ) :
    multiplier B w (p*q) (p*q+p*j) = ∑ m∈Icc 1 B, if m∣j then w m else 0 := by
  apply sum_congr rfl
  intro m hm
  obtain ⟨mp,mb⟩ := mem_Icc.mp hm
  have co := Nat.coprime_of_lt_prime mp (mb.trans_lt short) hp
  have modiff : Nat.ModEq m (p*q+p*j) (p*q) ↔ m∣j := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.le_add_right ..),Nat.add_sub_cancel_left]
    exact co.symm.dvd_mul_left
  change (if Nat.ModEq m (p*q+p*j) (p*q) then w m else 0) = _
  simp only [modiff]

/-- A single visible ordered factor pair gives a lower bound on this integer coefficient. -/
theorem large_term {p q j : ℕ} (pp : 2≤p) (qp : 2≤q) :
    ((q+j:ℕ):ℤ) ≤ coeff (p*q+p*j) := by
  let x := p*q+p*j
  have sz : 2≤x := qp.trans ((Nat.le_mul_of_pos_left _ (by omega : 0<p)).trans (Nat.le_add_right _ _))
  have in_pairs : (q+j,p)∈DivisorFourierSupport.pairs x :=
    (DivisorFourierSupport.mem_pairs sz).mpr ⟨by omega, pp,by dsimp [x]; ring⟩
  have total : q+j≤∑ t∈DivisorFourierSupport.pairs x,t.1 :=
    single_le_sum (f:=Prod.fst) (fun _ _ => Nat.zero_le _) in_pairs
  change _≤coeff x
  rw [DivisorFourierSupport.coeff_pairs sz]
  exact_mod_cast total

/-- Every normalized real weighting of all periods up to 2^40 leaves some
actual positive divisor coefficient with a large absolute individual contribution.
The witness has degree strictly between N and 2N. -/
theorem full_size {p q : ℕ} (hp : p.Prime) (lo : 2^1023≤p) (ord : p≤q)
    (w : ℕ→ℝ) (norm : ∑ m∈Icc 1 (2^40), w m=1) :
    ∃ j∈Icc 1 (2^40), let n:=p*q+p*j
      p*q<n ∧ n<2*(p*q) ∧
      (2:ℝ)^978 < |multiplier (2^40) w (p*q) n*(coeff n:ℝ)| := by
  have pos : 0<(2:ℕ)^40 := by decide +kernel
  obtain ⟨j,jm,signal⟩ := SignedGridDivisorResponse.exists_response pos w norm
  have hsmall : 2^40<p := lt_of_lt_of_le (by decide +kernel) lo
  have p2 := hp.two_le
  have q2 := p2.trans ord
  have jb : j<q := ((mem_Icc.mp jm).2.trans_lt hsmall).trans_le ord
  have hpj := Nat.mul_lt_mul_of_pos_left jb hp.pos
  have jp := (mem_Icc.mp jm).1
  have pj := Nat.mul_pos hp.pos jp
  refine ⟨j,jm,by omega,by omega,?_⟩
  dsimp only
  rw [abs_mul,shifted hp hsmall]
  change _ < |SignedGridDivisorResponse.response (2^40) w j| * |(coeff (p*q+p*j):ℝ)|
  have hlog := harmonic_le_one_add_log (2^40)
  have lg : Real.log (((2^40:ℕ):ℝ)) = 40*Real.log 2 := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]; norm_num
  have harmonic_small : (harmonic (2^40):ℝ)<32 := by
    rw [lg] at hlog
    linarith only [hlog, Real.log_two_lt_d9]
  have positive_harmonic : 0<(harmonic (2^40):ℝ) := by
    exact_mod_cast harmonic_pos pos.ne'
  have denom : 0<((2^40:ℕ):ℝ)*(harmonic (2^40):ℝ) := mul_pos (Nat.cast_pos.mpr pos) positive_harmonic
  have denlt : ((2^40:ℕ):ℝ)*(harmonic (2^40):ℝ)<2^45 := by
    exact (mul_lt_mul_of_pos_left harmonic_small (Nat.cast_pos.mpr pos)).trans_le (by norm_num)
  have response_pos : 1/(2:ℝ)^45 < |SignedGridDivisorResponse.response (2^40) w j| :=
    (one_div_lt_one_div_of_lt denom denlt).trans_le signal
  have nlo := large_term (j:=j) p2 q2
  have qlo : 2^1023≤q+j := (lo.trans ord).trans (Nat.le_add_right _ _)
  have coeff_lo : (2:ℝ)^1023 ≤ (coeff (p*q+p*j):ℝ) := by
    exact_mod_cast ((show (2:ℤ)^1023≤((q+j:ℕ):ℤ) by exact_mod_cast qlo).trans nlo)
  rw [abs_of_nonneg ((by positivity : (0:ℝ)≤2^1023).trans coeff_lo)]
  calc
    _ = (1/(2:ℝ)^45)*2^1023 := by norm_num
    _ < _ := mul_lt_mul_of_pos_right response_pos (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left coeff_lo (abs_nonneg _)

end PrimeFactors.SignedGridPrimeAliases
