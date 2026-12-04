import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Comparing two integral roots of the third cyclotomic polynomial

Over each prime other than three there are two possible orientations for
a second root. Ordinary gcds of the two differences distinguish the
orientations when the two primes make different choices.
-/
namespace PrimeFactors.CubicBaseAgreement

abbrev RootAt (p : ℕ) (x : ℤ) := (p:ℤ) ∣ x^2+x+1
abbrev Agrees (p : ℕ) (r s : ℤ) := (p:ℤ) ∣ s-r

def readouts (N : ℕ) (r s : ℤ) : ℕ×ℕ :=
  (N.gcd (s-r).natAbs,N.gcd (s-r^2).natAbs)

private theorem root_mod {p : ℕ} {x : ℤ} (h : RootAt p x) :
    (x:ZMod p)^2+(x:ZMod p)+1=0 := by
  simpa only [Int.cast_add,Int.cast_pow,Int.cast_one] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h

private theorem agrees_mod (p : ℕ) (r s : ℤ) :
    Agrees p r s ↔ (s:ZMod p)=(r:ZMod p) := by
  rw [Agrees,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]

/-- At each prime the second root agrees with exactly one of r or r². -/
theorem local_choice {p : ℕ} (hp : p.Prime) (unramified : p≠3) {r s : ℤ}
    (rootR : RootAt p r) (rootS : RootAt p s) : Agrees p (r^2) s ↔ ¬Agrees p r s := by
  letI : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := r
  let y : ZMod p := s
  have xr : x^2+x+1=0 := root_mod rootR
  have yr : y^2+y+1=0 := root_mod rootS
  have square : x^2= -x-1 := by linear_combination xr
  have split : (y-x)*(y-x^2)=0 := by
    rw [square]
    linear_combination yr-xr
  have distinct : x ≠ x^2 := by
    intro same
    have root : x*(x-1)=0 := by linear_combination -same
    rcases mul_eq_zero.mp root with zero|one
    · simp [zero] at xr
    · have h := sub_eq_zero.mp one
      rw [h] at xr
      have three : (3:ZMod p)=0 := by linear_combination xr
      exact unramified ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp three))
  rw [agrees_mod,agrees_mod,Int.cast_pow]
  change y=x^2 ↔ y≠x
  exact ⟨fun sq same => distinct (same.symm.trans sq),fun diff =>
    sub_eq_zero.mp ((mul_eq_zero.mp split).resolve_left (sub_ne_zero.mpr diff))⟩

private theorem read {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (r s : ℤ) :
    (p*q).gcd (s-r).natAbs =
      (if Agrees p r s then p else 1)*(if Agrees q r s then q else 1) := by
  classical
  have eq (l : ℕ) (prime : l.Prime) :
      (s-r).natAbs.gcd l = if Agrees l r s then l else 1 := by
    have dv : l ∣ (s-r).natAbs ↔ Agrees l r s := by
      simpa only [Int.natAbs_natCast,Agrees] using
        (Int.natAbs_dvd_natAbs (a:=(l:ℤ)) (b:=s-r))
    split_ifs with h
    · exact Nat.gcd_eq_right (dv.mpr h)
    · exact (prime.coprime_iff_not_dvd.mpr (fun x => h (dv.mp x))).symm.gcd_eq_one
  rw [Nat.gcd_comm,((Nat.coprime_primes hp hq).mpr distinct).gcd_mul,eq p hp,eq q hq]

/-- Both prime readouts are determined by the two direct agreements. -/
theorem table {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (p3 : p≠3) (q3 : q≠3) {r s : ℤ}
    (rp : RootAt p r) (rq : RootAt q r) (sp : RootAt p s) (sq : RootAt q s) :
    readouts (p*q) r s =
      if Agrees p r s then (if Agrees q r s then (p*q,1) else (p,q))
      else (if Agrees q r s then (q,p) else (1,p*q)) := by
  classical
  rw [readouts,read hp hq distinct,read hp hq distinct]
  have pc := local_choice hp p3 rp sp
  have qc := local_choice hq q3 rq sq
  by_cases pd : Agrees p r s <;> by_cases qd : Agrees q r s <;> simp [pc,qc,pd,qd]

/-- The direct gcd is proper precisely on disagreement between the two
local orientations. In that case the other gcd gives the complementary prime. -/
theorem separates_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (p3 : p≠3) (q3 : q≠3) {r s : ℤ}
    (rp : RootAt p r) (rq : RootAt q r) (sp : RootAt p s) (sq : RootAt q s) :
    (1 < (readouts (p*q) r s).1 ∧ (readouts (p*q) r s).1 < p*q) ↔
      (Agrees p r s ↔ ¬Agrees q r s) := by
  classical
  rw [table hp hq distinct p3 q3 rp rq sp sq]
  have pl : p<p*q := lt_mul_of_one_lt_right hp.pos hq.one_lt
  have ql : q<p*q := lt_mul_of_one_lt_left hq.pos hp.one_lt
  by_cases pd : Agrees p r s <;> by_cases qd : Agrees q r s <;>
    simp [pd,qd,hp.one_lt,hq.one_lt,pl,ql]

/-- A root certificate modulo the public product supplies both local certificates. -/
theorem root_factors {p q : ℕ} {r : ℤ} (h : RootAt (p*q) r) :
    RootAt p r ∧ RootAt q r := by
  unfold RootAt at *
  rw [Nat.cast_mul] at h
  exact ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩

/-- Two supplied integral roots on 2257 = 37*61, with opposite orientations. -/
theorem control : RootAt 2257 47 ∧ RootAt 2257 30181 ∧ readouts 2257 47 30181=(61,37) := by
  decide +kernel

end PrimeFactors.CubicBaseAgreement
