import PrimeFactors.TiltedSixPhase

/-! Fourth-root phases represented by Gaussian integer coordinates. -/
namespace PrimeFactors.TiltedFourPhase
open Finset

def phase (j : ℕ) : ℤ × ℤ :=
  match j % 4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

def mass (z : ℤ × ℤ) : ℤ := z.1^2 + z.2^2

private theorem phase_eq {j k : ℕ} (same : j ≡ k [MOD 4]) : phase j = phase k := by
  unfold phase
  rw [show j%4 = k%4 from same]

/-- Every four consecutive phases cancel. The only possible remainder
with mass greater than one is a pair of adjacent phases, of mass two. -/
theorem consecutive (a h n : ℕ) (odd : Odd h) :
    mass (∑ i ∈ range n, phase (a+h*i)) ≤ (n:ℤ) := by
  have check : ∀ a h : Fin 4, h.val%2=1 →
      (∑ i ∈ range 4, phase (a.val+h.val*i)) = 0 ∧
      ∀ n : Fin 4, mass (∑ i ∈ range n.val, phase (a.val+h.val*i)) ≤ (n.val:ℤ) := by
    decide +kernel
  have facts := check ⟨a%4,by omega⟩ ⟨h%4,by omega⟩ (by
    obtain ⟨k,hk⟩ := odd
    dsimp only
    omega)
  have reduce (k : ℕ) :
      (∑ i ∈ range k, phase (a+h*i)) = ∑ i ∈ range k, phase (a%4+h%4*i) :=
    sum_congr rfl fun i _ =>
      phase_eq ((Nat.mod_modEq a 4).add ((Nat.mod_modEq h 4).mul_right i)).symm
  have cancel : (∑ i ∈ range 4, phase (a+h*i)) = 0 := (reduce 4).trans facts.1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases sm : n < 4
    · rw [reduce]
      exact facts.2 ⟨n,sm⟩
    have period (i : ℕ) : phase (a+h*(4+i)) = phase (a+h*i) := by
      have eq : 4+i ≡ i [MOD 4] := by simp [Nat.ModEq]
      exact phase_eq ((eq.mul_left h).add_left a)
    rw [show n = 4+(n-4) by omega,sum_range_add,cancel,zero_add]
    simp_rw [period]
    exact (ih (n-4) (by omega)).trans (by omega)

/-- Each visit costs at most one unit of mass after folding by the odd conductor.
The frequency and the step in the progression must both be units. -/
theorem total {d : ℕ} [NeZero d] (a t n : ℕ) (freq : Odd t) (odd : Odd d)
    (s h : ZMod d) (hu : IsUnit h) :
    (∑ x : ZMod d, mass (∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0)) ≤
      (n:ℤ) := by
  calc
    _ ≤ ∑ x : ZMod d, ∑ i ∈ range n, if s+h*i=x then (1:ℤ) else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hit : ∃ k : ℕ, s+h*k=x
      · obtain ⟨k,hk⟩ := hit
        have same (i : ℕ) : s+h*i=x ↔ i%d=k%d := by
          rw [← hk,add_right_inj,hu.mul_right_inj,ZMod.natCast_eq_natCast_iff']
        have kd := Nat.mod_lt k (NeZero.pos d)
        simp_rw [same]
        rw [TiltedSixPhase.gather kd n (fun i => phase (a+t*i)),
          TiltedSixPhase.gather kd n (fun _ => (1:ℤ))]
        simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
        simp_rw [show ∀ i, a+t*(k%d+d*i) = (a+t*(k%d))+t*d*i from fun i => by ring]
        exact consecutive _ _ _ (freq.mul odd)
      · have miss (i : ℕ) : s+h*i ≠ x := fun eq => hit ⟨i,eq⟩
        simp [miss,mass]
    _ = _ := by rw [sum_comm]; simp

end PrimeFactors.TiltedFourPhase
