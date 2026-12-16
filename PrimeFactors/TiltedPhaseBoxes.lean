import PrimeFactors.TiltedPhaseEnergy
import PrimeFactors.TiltedFourPhase

/-! Fourth- and sixth-root characters of the step indices of a smoothed
Jacobi interval. We fold the two intervals separately into residue weights. -/
namespace PrimeFactors.TiltedPhaseBoxes
open Finset ReciprocalSumCharacter

variable {d : ℕ} [NeZero d]

noncomputable def weights (phase : ℕ → ℤ × ℤ) (a t n : ℕ) (s h x : ZMod d) : ℤ × ℤ :=
  ∑ i ∈ range n, if s+h*i=x then phase (a+t*i) else 0

/-- Squared norm of a twisted sum in integer coordinates.
Sixth roots carry a factor two in each weight, hence 16 in the norm. -/
noncomputable def power (k : ℤ) (f g : ZMod d → ℤ × ℤ) : ℤ :=
  let u := fun i => ∑ j, (g j).1 * sign (i+j)
  let v := fun i => ∑ j, (g j).2 * sign (i+j)
  (∑ i, ((f i).1*u i-k*(f i).2*v i))^2 + k*(∑ i, ((f i).1*v i+(f i).2*u i))^2

open TiltedFourPhase in
theorem fourth (large : 1 < d) (odd : Odd d) (sf : Squarefree d)
    (a t A J : ℕ) (freq : Odd t) (s h : ZMod d) (hu : IsUnit h) :
    power 1 (weights phase a t A s h) (weights phase 0 t J 0 h) ≤ (d:ℤ)*A*J := by
  let f := weights phase a t A s h
  let g := weights phase 0 t J 0 h
  have E := TiltedPhaseEnergy.bilinear (k:=1) (Or.inl rfl) large odd sf
    (fun i => (f i).1) (fun i => (f i).2) (fun i => (g i).1) (fun i => (g i).2) A J
  have L := total a t A freq odd s h hu
  have R := total 0 t J freq odd 0 h hu
  simp only [one_mul] at E
  simpa only [power, one_mul, mul_left_comm, mul_assoc] using E L R

open TiltedSixPhase in
theorem sixth (large : 1 < d) (unit : d.Coprime 6) (sf : Squarefree d)
    (a t A J H : ℕ) (freq : t%6 ≠ 0) (s h : ZMod d) (hu : IsUnit h)
    (hp : 3 ≤ H) (size : A ≤ (H+1)*J) :
    power 3 (weights phase a t A s h) (weights phase 0 t J 0 h) ≤
      (d:ℤ)*(4*rate t*(H+1)*J^2) := by
  let f := weights phase a t A s h
  let g := weights phase 0 t J 0 h
  let X := ∑ i, mass (f i)
  let Y := ∑ i, mass (g i)
  have odd := Nat.coprime_two_left.mp (unit.symm.of_dvd_left (by decide : 2 ∣ 6))
  have E : power 3 f g ≤ X*((d:ℤ)*Y) :=
    TiltedPhaseEnergy.bilinear (k:=3) (Or.inr rfl) large odd sf
      (fun i => (f i).1) (fun i => (f i).2) (fun i => (g i).1) (fun i => (g i).2)
      X Y le_rfl le_rfl
  have xp : 0 ≤ X := sum_nonneg fun _ _ => by unfold mass; positivity
  have yp : 0 ≤ Y := sum_nonneg fun _ _ => by unfold mass; positivity
  have L : X ≤ rate t*A := total a t A freq unit s h hu
  have R : Y ≤ rate t*J := total 0 t J freq unit 0 h hu
  have lengths : (A:ℤ) ≤ (H+1)*J := by exact_mod_cast size
  apply E.trans
  rw [mul_left_comm X]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have cases : rate t=4 ∨ rate t=6 := by unfold rate; split <;> simp
  rcases cases with eq | eq
  · rw [eq] at L R ⊢
    have caps : X ≤ 4*((H:ℤ)+1)*J := by linarith
    exact (mul_le_mul caps R yp (xp.trans caps)).trans_eq (by ring)
  · rw [eq] at L R ⊢
    have cap : X ≤ 16*d := total_cap a t A freq unit s h hu
    have distinct (short : (J:ℤ) ≤ d) : Y ≤ 4*J :=
      total_short 0 t J (by exact_mod_cast short) 0 h hu
    exact TiltedPhaseEnergy.mixed xp yp (by positivity) (by exact_mod_cast hp)
      lengths L cap R distinct

end PrimeFactors.TiltedPhaseBoxes
