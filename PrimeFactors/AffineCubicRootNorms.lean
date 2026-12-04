import PrimeFactors.CubicBaseAgreement

/-! # Coefficient norms of an affine change of cubic roots

If a supplied affine expression changes the cubic-root orientation at
exactly one prime, its two coefficient norms encode the local choices.
The readouts depend only on the coefficients and the product. -/

namespace PrimeFactors.AffineCubicRootNorms

open CubicBaseAgreement
open private PrimeFactors.CubicBaseAgreement.read PrimeFactors.CubicBaseAgreement.root_mod
  from PrimeFactors.CubicBaseAgreement

def directNorm (a b : ℤ) := a^2-a*(b-1)+(b-1)^2
def conjugateNorm (a b : ℤ) := (a+1)^2-(a+1)*(b+1)+(b+1)^2

def readouts (N : ℕ) (a b : ℤ) : ℕ × ℕ :=
  (N.gcd (directNorm a b).natAbs,N.gcd (conjugateNorm a b).natAbs)

theorem norm_difference (a b : ℤ) : conjugateNorm a b = directNorm a b + 3*b := by
  unfold conjugateNorm directNorm
  ring

private theorem divides_norm {l a c r : ℤ} (root : l∣r^2+r+1) (vanishes : l∣a+c*r) :
    l∣a^2-a*c+c^2 := by
  have hit := dvd_add (dvd_mul_of_dvd_left vanishes (a-c-c*r)) (dvd_mul_of_dvd_right root (c^2))
  convert hit using 1
  ring

theorem direct_divides {l : ℕ} {a b r : ℤ} (root : RootAt l r)
    (same : Agrees l r (a+b*r)) : (l:ℤ) ∣ directNorm a b := by
  apply divides_norm root
  unfold Agrees at same
  convert same using 1
  ring

theorem conjugate_divides {l : ℕ} {a b r : ℤ} (root : RootAt l r)
    (flipped : Agrees l (r^2) (a+b*r)) : (l:ℤ) ∣ conjugateNorm a b := by
  apply divides_norm root
  unfold Agrees at flipped
  convert dvd_add flipped root using 1
  ring

/-- In the direct orientation the second norm is congruent to `3*b`. -/
theorem direct_residues {l : ℕ} {a b r : ℤ} (root : RootAt l r)
    (same : Agrees l r (a+b*r)) :
    (l:ℤ)∣directNorm a b ∧ (l:ℤ)∣conjugateNorm a b-3*b := by
  simpa only [norm_difference,add_sub_cancel_right,and_self] using direct_divides root same

/-- In the conjugate orientation the first norm is congruent to `-3*b`. -/
theorem conjugate_residues {l : ℕ} {a b r : ℤ} (root : RootAt l r)
    (flipped : Agrees l (r^2) (a+b*r)) :
    (l:ℤ)∣conjugateNorm a b ∧ (l:ℤ)∣directNorm a b+3*b := by
  simpa only [←norm_difference,and_self] using conjugate_divides root flipped

private theorem gcd_table {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q) (z : ℤ) :
    (p*q).gcd z.natAbs=(if (p:ℤ)∣z then p else 1)*(if (q:ℤ)∣z then q else 1) := by
  simpa only [Agrees,sub_zero] using PrimeFactors.CubicBaseAgreement.read hp hq apart 0 z

/-- The complete table also includes slopes divisible by one or both primes. -/
theorem mixed_table {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q)
    {a b r : ℤ} (rp : RootAt p r) (rq : RootAt q r)
    (same : Agrees p r (a+b*r)) (flipped : Agrees q (r^2) (a+b*r)) :
    readouts (p*q) a b =
      (p*(if (q:ℤ)∣3*b then q else 1),(if (p:ℤ)∣3*b then p else 1)*q) := by
  have pd := direct_divides rp same
  have qc := conjugate_divides rq flipped
  have pc : (p:ℤ)∣conjugateNorm a b ↔ (p:ℤ)∣3*b := by rw [norm_difference,dvd_add_right pd]
  have qd : (q:ℤ)∣directNorm a b ↔ (q:ℤ)∣3*b := by
    rw [show directNorm a b=conjugateNorm a b+ -(3*b) by rw [norm_difference]; ring,
      dvd_add_right qc,dvd_neg]
  simp only [readouts,gcd_table hp hq apart,pd,qc,pc,qd,if_true]

private theorem int_unit_at_prime {N l : ℕ} {z : ℤ} (prime : l.Prime) (divisor : l∣N)
    (unit : N.Coprime z.natAbs) : ¬(l:ℤ)∣z := by
  intro divides
  have dn : l∣z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr divides
  exact prime.not_dvd_one (unit.gcd_eq_one ▸ Nat.dvd_gcd divisor dn)

theorem mixed_unit {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q)
    {a b r : ℤ} (rp : RootAt p r) (rq : RootAt q r)
    (same : Agrees p r (a+b*r)) (flipped : Agrees q (r^2) (a+b*r))
    (unit : (p*q).Coprime (3*b).natAbs) : readouts (p*q) a b=(p,q) := by
  have pu := int_unit_at_prime hp (dvd_mul_right ..) unit
  have qu := int_unit_at_prime hq (dvd_mul_left ..) unit
  simp only [mixed_table hp hq apart rp rq same flipped,pu,qu,if_false,mul_one,one_mul]

/-- If the orientation changes at precisely one prime, the two public
coefficient gcds recover both primes for a unit slope at an unramified product. -/
theorem separates {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q)
    (p3 : p≠3) (q3 : q≠3) {a b r : ℤ} (root : RootAt (p*q) r)
    (transformed : RootAt (p*q) (a+b*r))
    (opposite : Agrees p r (a+b*r) ↔ ¬Agrees q r (a+b*r))
    (unit : (p*q).Coprime (3*b).natAbs) :
    readouts (p*q) a b=(p,q) ∨ readouts (p*q) a b=(q,p) := by
  obtain ⟨rp,rq⟩ := root_factors root
  obtain ⟨sp,sq⟩ := root_factors transformed
  by_cases same : Agrees p r (a+b*r)
  · exact Or.inl (mixed_unit hp hq apart rp rq same ((local_choice hq q3 rq sq).mpr (opposite.mp same)) unit)
  · have swapped := mixed_unit hq hp apart.symm rq rp (by tauto : Agrees q r (a+b*r))
      ((local_choice hp p3 rp sp).mpr same) (Nat.mul_comm .. ▸ unit)
    exact Or.inr (Nat.mul_comm .. ▸ swapped)

/-- A nontrivial, proper slope gcd on its own gives one of the primes. -/
theorem slope_split {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q) {b : ℤ}
    (nonunit : 1<(p*q).gcd b.natAbs) (proper : (p*q).gcd b.natAbs<p*q) :
    (p*q).gcd b.natAbs=p ∨ (p*q).gcd b.natAbs=q := by
  rw [gcd_table hp hq apart] at *
  split_ifs at * <;> simp_all

/-- On an unramified modulus with a root as affine output, both coefficient
gcds equal the whole input exactly when the slope vanishes modulo it. -/
theorem constant_iff {N : ℕ} {a b r : ℤ} (unramified : N.Coprime 3)
    (root : RootAt N (a+b*r)) : readouts N a b=(N,N) ↔ (N:ℤ)∣b := by
  have gcd_eq (z : ℤ) : N.gcd z.natAbs=N ↔ (N:ℤ)∣z := by
    rw [Nat.gcd_eq_left_iff_dvd,←Int.natAbs_dvd_natAbs]
    rfl
  rw [readouts,Prod.mk.injEq,gcd_eq,gcd_eq]
  constructor
  · rintro ⟨d,c⟩
    rw [norm_difference,dvd_add_right d] at c
    have prod : N∣3*b.natAbs := by
      simpa only [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_ofNat] using Int.natAbs_dvd_natAbs.mpr c
    simpa only [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast] using unramified.dvd_of_dvd_mul_left prod
  · intro slope
    have bzero := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr slope
    have source := PrimeFactors.CubicBaseAgreement.root_mod root
    push_cast at source
    simp only [bzero,zero_mul,add_zero] at source
    constructor <;> rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    · unfold directNorm
      push_cast
      rw [bzero]
      linear_combination source
    · unfold conjugateNorm
      push_cast
      rw [bzero]
      linear_combination source

/-- Three supplied affine expressions acting on the same first root. -/
theorem control : RootAt 91 9 ∧ RootAt 91 (1-2*9) ∧ readouts 91 1 (-2)=(13,7) ∧
    RootAt 91 (11+7*9) ∧ Nat.gcd 91 7=7 ∧ readouts 91 11 7=(91,7) ∧
    RootAt 91 (-17) ∧ readouts 91 (-17) 0=(91,91) := by decide +kernel

end PrimeFactors.AffineCubicRootNorms
