import PrimeFactors.ReciprocalDivisorClasses
import Mathlib.Algebra.GCDMonoid.Finset

/-! Pairwise coprime divisor-sign moduli built with the same public square
root 1. They can accept every member of any prescribed finite window. -/
namespace PrimeFactors.DivisorSignPlateau

open Finset ReciprocalDivisorClasses

/-- Index zero corresponds to the first discriminant. -/
def modulus (N L i : ℕ) := 4*N*L*(i+1)-1

private theorem next {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (i : ℕ) :
    modulus N L i + 1 = 4*N*L*(i+1) := by
  exact Nat.sub_add_cancel (show 0 < 4*N*L*(i+1) by positivity)

theorem three {N L : ℕ} (hn : 0 < N) (hl : 0 < L) (i : ℕ) : modulus N L i % 4 = 3 := by
  have eq := next hn hl i
  have factor : 4*N*L*(i+1) = 4*(N*L*(i+1)) := by ring
  omega

/-- No common prime can divide two moduli. It would have to divide their
index difference, hence the factorial already dividing the common step. -/
theorem independent {k N L : ℕ} (hn : 0 < N) (hl : 0 < L) (cover : k.factorial ∣ L) :
    Pairwise (fun i j : Fin k => (modulus N L i).Coprime (modulus N L j)) := by
  let B := 4*N*L
  have step_coprime (i : Fin k) : B.Coprime (modulus N L i) := by
    apply (show (modulus N L i + 1).Coprime (modulus N L i) by simp [Nat.coprime_self_add_left]).of_dvd_left
    rw [next hn hl i]
    exact dvd_mul_right _ _
  have ordered {i j : Fin k} (lt : i < j) : (modulus N L i).Coprime (modulus N L j) := by
    apply Nat.coprime_of_dvd
    intro r prime left right
    have low : (i : ℕ) < (j : ℕ) := lt
    have diff_pos : 0 < (j : ℕ)-i := by omega
    have small : (j : ℕ)-i ≤ k := (Nat.sub_le ..).trans j.isLt.le
    have kill : (j : ℕ)-i ∣ B := (Nat.dvd_factorial diff_pos small).trans
      (cover.trans (dvd_mul_left L (4*N)))
    have eq : modulus N L i + B*((j : ℕ)-i) = modulus N L j := by
      have ei := next hn hl i.val
      have ej := next hn hl j.val
      change modulus N L i + 1 = B*(i.val+1) at ei
      change modulus N L j + 1 = B*(j.val+1) at ej
      have sum : B*(i.val+1)+B*(j.val-i.val)=B*(j.val+1) := by
        rw [←Nat.mul_add]
        congr 1
        omega
      omega
    have common : r ∣ B*((j : ℕ)-i) := (Nat.dvd_add_iff_right left).mpr (by rwa [eq])
    have divides : r ∣ B := (prime.dvd_mul.mp common).elim id (fun h => h.trans kill)
    exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt divides left) (step_coprime i)
  intro i j ne
  exact (lt_or_gt_of_ne ne).elim ordered (fun h => (ordered h).symm)

private theorem sign_of_succ {D c : ℕ} (three_mod : D%4=3) (odd : Odd c) (hit : c ∣ D+1) :
    jacobiSym (c : ℤ) D = 1 := by
  apply divisor_of_witness (N:=c) (a:=1) three_mod odd dvd_rfl ((show (D+1).Coprime D by simp [Nat.coprime_self_add_left]).of_dvd_left hit)
  simpa only [one_pow,add_comm (1:ℤ),Nat.cast_add,Nat.cast_one] using (Int.natCast_dvd_natCast.mpr hit)

/-- Every actual odd divisor of N passes; each witness uses the same root 1. -/
theorem true_divisor {N L c : ℕ} (hn : 0 < N) (hl : 0 < L) (odd : Odd c) (dv : c ∣ N) (i : ℕ) :
    jacobiSym (c : ℤ) (modulus N L i) = 1 := by
  apply sign_of_succ (three hn hl i) odd
  rw [next hn hl i]
  exact ((dv.trans (dvd_mul_left N 4)).mul_right L).trans (dvd_mul_right _ _)

/-- The same proof applies to every prescribed odd c dividing the multiplier. -/
theorem prescribed {N L c : ℕ} (hn : 0 < N) (hl : 0 < L) (odd : Odd c) (dv : c ∣ L) (i : ℕ) :
    jacobiSym (c : ℤ) (modulus N L i) = 1 := by
  apply sign_of_succ (three hn hl i) odd
  rw [next hn hl i]
  exact (dv.trans (dvd_mul_left L (4*N))).trans (dvd_mul_right _ _)

/-- Taking a least common multiple avoids inserting duplicate factors into the step. -/
noncomputable def scale (k : ℕ) (C : Finset ℕ) := k.factorial.lcm (C.lcm id)

private theorem scale_pos (k : ℕ) {C : Finset ℕ} (odd : ∀ c ∈ C, Odd c) : 0 < scale k C := by
  apply Nat.lcm_pos (Nat.factorial_pos _)
  apply Nat.pos_of_ne_zero
  intro z
  obtain ⟨c,hc,eq⟩ := Finset.lcm_eq_zero_iff.mp z
  exact (odd c hc).pos.ne' eq

/-- Exactly one in 2^k units passes over a complete period, simultaneously
with every element of the specified finite set passing every sign test. -/
theorem plateau {N : ℕ} (hn : 0 < N) (k : ℕ) (C : Finset ℕ) (odd : ∀ c ∈ C, Odd c) :
    let D : Fin k → ℕ := fun i => modulus N (scale k C) i
    (2^k * Nat.card {u : (ZMod (∏ i, D i))ˣ // Passes D u} = (∏ i, D i).totient) ∧
    ∀ c ∈ C, ∀ i, jacobiSym (c : ℤ) (D i) = 1 := by
  dsimp only
  have pos := scale_pos k odd
  refine ⟨count _ (fun i => three hn pos i) (independent hn pos (Nat.dvd_lcm_left ..)),?_⟩
  intro c hc i
  exact prescribed hn pos (odd c hc) ((Finset.dvd_lcm (f:=id) hc).trans (Nat.dvd_lcm_right ..)) i

end PrimeFactors.DivisorSignPlateau
