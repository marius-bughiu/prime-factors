import PrimeFactors.QuotientStripGlobalSquare
import Mathlib.Data.Nat.Squarefree

/-! # Reading the square content from a shorter period

Write the positive weight product as k = s² r with r squarefree. For a trace z,
put h = gcd(z,sr). The weight content gcd(z²,k) is a square precisely when h
divides s, in which case it equals h². The same table of s and sr works for
every input N. Neither the square of z nor an integer square root is required
to read the scale. -/
namespace PrimeFactors.QuotientStripWeightContent

/-- Any square divisor of s²r has its root dividing s, even if s shares primes with r. -/
theorem square_root_dvd {s r c : ℕ} (sp : 0<s) (rp : 0<r) (free : Squarefree r)
    (div : c^2 ∣ s^2*r) : c∣s := by
  have nz : c≠0 := by rintro rfl; simp at div; omega
  have factors := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 nz)
    (Nat.mul_pos (pow_pos sp 2) rp).ne').2 div
  rw [Nat.factorization_mul (pow_pos sp 2).ne' rp.ne', Nat.factorization_pow,
    Nat.factorization_pow] at factors
  apply (Nat.factorization_le_iff_dvd nz sp.ne').1
  intro p
  have e := factors p
  have small := (Nat.squarefree_iff_factorization_le_one rp.ne').1 free p
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
  omega

private theorem gcd_of_allowed {s r z : ℕ} (sp : 0<s) (rp : 0<r)
    (allow : z.gcd (s*r) ∣ s) : (z^2).gcd (s^2*r)=(z.gcd (s*r))^2 := by
  let h := z.gcd (s*r)
  have hp : 0<h := Nat.gcd_pos_of_pos_right _ (Nat.mul_pos sp rp)
  have hz : h*(z/h)=z := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hs : h*(s/h)=s := Nat.mul_div_cancel' allow
  have hm : h*((s*r)/h)=s*r := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have div : s/h∣(s*r)/h := by
    apply Nat.dvd_of_mul_dvd_mul_left hp
    rw [hs, hm]
    exact dvd_mul_right ..
  have cop := Nat.coprime_div_gcd_div_gcd (m:=z) (n:=s*r) hp
  have red := (cop.pow_left 2).mul_right ((cop.of_dvd_right div).pow_left 2)
  have prod : s^2*r=h^2*((s*r/h)*(s/h)) := by
    calc s^2*r = (s*r)*s := by ring
         _ = (h*((s*r)/h))*(h*(s/h)) := by rw [hs,hm]
         _ = _ := by ring
  change (z^2).gcd (s^2*r)=h^2
  rw [prod, ←hz, mul_pow,Nat.gcd_mul_left,red.gcd_eq_one,Nat.mul_one]

/-- The single gcd and divisibility check used when k has been preprocessed. -/
def decode (s r z : ℕ) : Option ℕ :=
  let h := z.gcd (s*r)
  if h ∣ s then some h else none

/-- Exact eligibility and normalization for every positive weight product. -/
theorem read_scale {s r z : ℕ} (sp : 0<s) (rp : 0<r) (free : Squarefree r) :
    (∃ c : ℕ, (z^2).gcd (s^2*r)=c^2) ↔ z.gcd (s*r) ∣ s := by
  refine ⟨?_,fun ok => ⟨_,gcd_of_allowed sp rp ok⟩⟩
  rintro ⟨c,eqn⟩
  have cp : 0<c := by
    have g := Nat.gcd_pos_of_pos_right (z^2) (Nat.mul_pos (pow_pos sp 2) rp)
    rw [eqn] at g
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at g)
  have cs := square_root_dvd sp rp free (eqn ▸ Nat.gcd_dvd_right ..)
  have cz := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (eqn ▸ Nat.gcd_dvd_left ..)
  let h := z.gcd (s*r)
  have divides_z : c*h ∣ z^2 := by simpa [pow_two] using Nat.mul_dvd_mul cz (Nat.gcd_dvd_left z (s*r))
  have divides_k : c*h ∣ s^2*r := by
    rw [show s^2*r=s*(s*r) by ring]
    exact Nat.mul_dvd_mul cs (Nat.gcd_dvd_right ..)
  have g := Nat.dvd_gcd divides_z divides_k
  rw [eqn,pow_two] at g
  exact (Nat.dvd_of_mul_dvd_mul_left cp g).trans cs

theorem normalize_without_root {s r z N : ℕ} (sp : 0<s) (rp : 0<r)
    (allow : z.gcd (s*r) ∣ s) :
    let c := z.gcd (s*r)
    (z^2).gcd (s^2*r)=c^2 ∧ ∀ d, QuotientStripGlobalSquare.Row N (s^2*r) z d ↔
      ∃ e : ℕ, d=c*e ∧ QuotientStripGlobalSquare.Row N (s^2*r/c^2) (z/c) e := by
  have eqn := gcd_of_allowed sp rp allow
  exact ⟨eqn,(QuotientStripGlobalSquare.normalize (N:=N)
    (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos sp rp)) eqn).2.2.2⟩

theorem same_scale {s r z w : ℕ} (same : z ≡ w [MOD s*r]) :
    z.gcd (s*r)=w.gcd (s*r) := same.gcd_eq

/-- The table entry specifies the exact square content, including its root. -/
theorem decode_iff {s r z c : ℕ} (sp : 0<s) (rp : 0<r) (free : Squarefree r) :
    decode s r z = some c ↔ (z^2).gcd (s^2*r) = c^2 := by
  unfold decode
  by_cases ok : z.gcd (s*r)∣s
  · simp only [if_pos ok,Option.some.injEq,gcd_of_allowed sp rp ok,Nat.pow_left_inj (by decide : 2≠0)]
  · simp only [if_neg ok,reduceCtorEq,false_iff]
    exact fun h => ok ((read_scale sp rp free).mp ⟨c,h⟩)

end PrimeFactors.QuotientStripWeightContent
