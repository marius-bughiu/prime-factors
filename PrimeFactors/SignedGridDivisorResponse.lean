import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
# Extremal signed responses to the masks of divisibility by j

A common real weight is assigned to each positive index through B. The response
on j adds the weights at divisors of j. Finite Möbius inversion expresses the
total weight as a linear function of the first B responses. This gives an exact
minimax value for their absolute magnitudes under normalization to total one.
The values on different j are measured individually.
-/
namespace PrimeFactors.SignedGridDivisorResponse
open Finset ArithmeticFunction
open scoped ArithmeticFunction

noncomputable def response (B : ℕ) (w : ℕ→ℝ) (j : ℕ) : ℝ :=
  ∑ m∈Icc 1 B, if m∣j then w m else 0

noncomputable def mertens (q : ℕ) : ℤ := ∑ k∈Icc 1 q, μ k
noncomputable def mass (B : ℕ) : ℝ := ∑ j∈Icc 1 B, |(mertens (B/j):ℝ)|

private theorem divisors_in {B n : ℕ} (hn : n∈Icc 1 B) :
    n.divisors=(Icc 1 B).filter (·∣n) := by
  obtain ⟨np,le⟩ := mem_Icc.mp hn
  ext d
  simp only [Nat.mem_divisors,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 np,(Nat.le_of_dvd np h.1).trans le⟩,h.1⟩,
    fun h => ⟨h.2,by omega⟩⟩

theorem response_on {B j : ℕ} (hj : j∈Icc 1 B) (w : ℕ→ℝ) :
    response B w j=∑ m∈j.divisors,w m := by rw [response,divisors_in hj,sum_filter]

private theorem multiples {B j : ℕ} (jp : 0<j) :
    (Icc 1 B).filter (j∣·)=(Icc 1 (B/j)).image (j*·) := by
  ext n
  simp only [mem_filter,mem_Icc,mem_image]
  constructor
  · rintro ⟨⟨np,hi⟩,⟨k,rfl⟩⟩
    have kp : 0<k := by
      by_cases zero : k=0
      · simp [zero] at np
      · omega
    exact ⟨k,⟨kp,
      (Nat.le_div_iff_mul_le jp).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
  · rintro ⟨k,⟨kp,kl⟩,rfl⟩
    exact ⟨⟨Nat.mul_pos jp kp,by simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le jp).mp kl⟩,
      dvd_mul_right j k⟩

noncomputable def inverse (f : ℕ→ℝ) (n : ℕ) : ℝ :=
  ∑ d∈n.divisorsAntidiagonal,(μ d.1:ℝ)*f d.2

/-- Every response profile on the positive indices is attainable. -/
theorem response_inverse {B j : ℕ} (hj : j∈Icc 1 B) (f : ℕ→ℝ) :
    response B (inverse f) j=f j := by
  rw [response_on hj]
  exact (sum_eq_iff_sum_mul_moebius_eq.mpr (fun _ _ => rfl)) j (mem_Icc.mp hj).1

private theorem prefix_inverse (B : ℕ) (f : ℕ→ℝ) :
    ∑ n∈Icc 1 B,inverse f n=∑ j∈Icc 1 B,f j*(mertens (B/j):ℝ) := by
  let I := Icc 1 B
  calc
    _ = ∑ n∈I, ∑ j∈I, if j∣n then (μ (n/j):ℝ)*f j else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [inverse,Nat.sum_divisorsAntidiagonal' (fun d j => (μ d:ℝ)*f j),divisors_in hn,sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j jm
      have jp := (mem_Icc.mp jm).1
      change (∑ n∈Icc 1 B,if j∣n then (μ (n/j):ℝ)*f j else 0)=_
      rw [←sum_filter,multiples jp,sum_image (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_left jp eq)]
      simp only [Nat.mul_div_cancel_left _ jp]
      rw [←sum_mul,mul_comm]
      simp only [mertens,Int.cast_sum]

/-- The coefficient of the jth response is the Mertens sum through ⌊B/j⌋. -/
theorem reconstruct (B : ℕ) (w : ℕ→ℝ) :
    ∑ m∈Icc 1 B,w m=∑ j∈Icc 1 B,response B w j*(mertens (B/j):ℝ) := by
  let f (n : ℕ) := ∑ m∈n.divisors,w m
  have inv (n : ℕ) (pn : 0<n) : inverse f n=w n :=
    (sum_eq_iff_sum_mul_moebius_eq (f:=w) (g:=f)).mp (fun _ _ => rfl) n pn
  calc
    _ = ∑ n∈Icc 1 B,inverse f n := sum_congr rfl fun n hn => (inv n (mem_Icc.mp hn).1).symm
    _ = _ := (prefix_inverse B f).trans (sum_congr rfl fun j hj =>
      congrArg (·*(mertens (B/j):ℝ)) (response_on hj w).symm)

private theorem mass_pos {B : ℕ} (bp : 0<B) : 0<mass B := by
  have h := single_le_sum (s:=Icc 1 B) (f:=fun j => |(mertens (B/j):ℝ)|)
    (fun _ _ => abs_nonneg _) (mem_Icc.mpr ⟨bp,le_rfl⟩)
  have pos : (0:ℝ) < |(mertens (B/B):ℝ)| := by simp [Nat.div_self bp,mertens]
  exact pos.trans_le h


private theorem mertens_bound (q : ℕ) : |(mertens q:ℝ)|≤q := by
  rw [mertens,Int.cast_sum]
  calc _ ≤ _ := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _i∈Icc 1 q,(1:ℝ) := sum_le_sum fun i _ => by exact_mod_cast abs_moebius_le_one (n:=i)
       _ = _ := by simp [Nat.card_Icc]

theorem mass_le_harmonic (B : ℕ) : mass B≤(B:ℝ)*(harmonic B:ℝ) := by
  calc _ ≤ ∑ j∈Icc 1 B, (B:ℝ)/j := sum_le_sum fun j _ => (mertens_bound (B/j)).trans Nat.cast_div_le
       _ = _ := by simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,mul_sum,div_eq_mul_inv]

/-- The exact lower bound on at least one absolute response. -/
theorem sharp_lower {B : ℕ} (bp : 0<B) (w : ℕ→ℝ) (target : ∑ m∈Icc 1 B,w m=1) :
    ∃ j∈Icc 1 B,1/mass B≤|response B w j| := by
  obtain ⟨j,jm,largest⟩ := exists_max_image (Icc 1 B) (fun i => |response B w i|) (nonempty_Icc.mpr bp)
  refine ⟨j,jm,(div_le_iff₀ (mass_pos bp)).mpr ?_⟩
  have value := (reconstruct B w).symm.trans target
  calc
    1 = |∑ i∈Icc 1 B,response B w i*(mertens (B/i):ℝ)| := by rw [value,abs_one]
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈Icc 1 B, |response B w j| * |(mertens (B/i):ℝ)| := sum_le_sum (fun i im => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (largest i im) (abs_nonneg _))
    _ = _ := (mul_sum ..).symm

/-- A numerical bound needing no Mertens values. -/
theorem exists_response {B : ℕ} (bp : 0<B) (w : ℕ→ℝ) (target : ∑ m∈Icc 1 B,w m=1) :
    ∃ j∈Icc 1 B,1/((B:ℝ)*(harmonic B:ℝ))≤|response B w j| := by
  obtain ⟨j,jm,low⟩ := sharp_lower bp w target
  exact ⟨j,jm,(one_div_le_one_div_of_le (mass_pos bp) (mass_le_harmonic B)).trans low⟩

/-- Signs chosen from the Mertens coefficients attain the exact minimax bound.
A zero coefficient may use either sign; this choice gives every absolute
response precisely the same magnitude. -/
theorem attain {B : ℕ} (bp : 0<B) :
    ∃ w : ℕ→ℝ, (∑ m∈Icc 1 B,w m)=1 ∧ ∀ j∈Icc 1 B,|response B w j|=1/mass B := by
  let f (j : ℕ) : ℝ := if 0≤(mertens (B/j):ℝ) then 1/mass B else -(1/mass B)
  have sign (j : ℕ) : f j*(mertens (B/j):ℝ)=|(mertens (B/j):ℝ)|/mass B := by
    dsimp only [f]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨inverse f,?_,?_⟩
  · calc _ = _ := prefix_inverse B f
         _ = ∑ j∈Icc 1 B, |(mertens (B/j):ℝ)|/mass B := sum_congr rfl fun j _ => sign j
         _ = 1 := by rw [←sum_div,←mass,div_self (mass_pos bp).ne']
  · intro j jm
    rw [response_inverse jm]
    dsimp only [f]
    split_ifs <;> simp only [abs_neg,abs_of_nonneg (one_div_nonneg.mpr (mass_pos bp).le)]

end PrimeFactors.SignedGridDivisorResponse
