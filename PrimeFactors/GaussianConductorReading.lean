import PrimeFactors.SphereCircleIdentity
import PrimeFactors.Fermat
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The missing Euler factors at the two primes of an odd squarefree
semiprime express its norm-one circle count as a ratio of actual complex
Dirichlet L-values. Mathlib's change-of-level and nonvanishing theorems
give the analytic identity unconditionally. The cutoff below the first
prime factor and the rounding classification are finite arithmetic.

The change-of-level theorem is imported from Apache-2.0 Mathlib,
`Mathlib.NumberTheory.LSeries.DirichletContinuation` at c44e0c8e.
The vanishing corrections in `LLS/Thm11/Common.lean` at 649ccd81
inspired the finite cutoff question. The LLS source is GPL-3.0 and
is used only as a reference. Cox, *Primes of the Form x² + ny²*,
Theorem 7.24, identifies half the circle count with the Gaussian
ring class number for this conductor. That classical interpretation
is external to the theorems below. -/
namespace PrimeFactors.GaussianConductorReading

open Finset DirichletCharacter ThreeSquareRadiusCounts
open private PrimeFactors.ThreeSquareRadiusCounts.four_dvd from PrimeFactors.ThreeSquareRadiusCounts

/-- The nonprincipal character on the Gaussian discriminant, with complex values. -/
noncomputable def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem nonprincipal : chi ≠ 1 := by
  intro eq
  have he := congrArg (fun c : DirichletCharacter ℂ 4 => c (3:ZMod 4)) eq
  have unit : IsUnit (3:ZMod 4) := isUnit_of_mul_eq_one _ _ (by decide : (3:ZMod 4)*3=1)
  have hc : chi (3:ZMod 4) = -1 := by
    change ((ZMod.χ₄ (3:ZMod 4) : ℤ) : ℂ) = -1
    rw [show ZMod.χ₄ (3:ZMod 4) = -1 by decide]
    norm_num
  change chi (3:ZMod 4) = (1:DirichletCharacter ℂ 4) (3:ZMod 4) at he
  rw [hc, MulChar.one_apply unit] at he
  norm_num at he

/-- Ratio of the value at one for the character induced to level 4N to the
value for its fixed primitive character at level four. -/
noncomputable def reading (N : ℕ) [NeZero N] : ℂ :=
  LFunction (changeLevel (show 4 ∣ 4*N from dvd_mul_right ..) chi) 1 / LFunction chi 1

/-- Euler correction attached to a prime in the conductor. -/
noncomputable def weight (l : ℕ) : ℂ := 1 - chi l / l

/-- Public finite product obtained by checking prime divisibility through B. -/
noncomputable def cutoff (N B : ℕ) : ℂ :=
  ∏ l ∈ (range (B+1)).filter (fun l => l.Prime ∧ l ∣ N), weight l

private theorem chi_at {p : ℕ} (odd : Odd p) : chi p = (sign p : ℂ) := by
  change ((ZMod.χ₄ p : ℤ) : ℂ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four, Nat.odd_iff.mp odd]
  simp [sign]

private theorem euler {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (op : p≠2) (oq : q≠2) [NeZero (p*q)] :
    reading (p*q) = weight p * weight q := by
  have factors : (4*(p*q)).primeFactors = {2,p,q} := by
    rw [Nat.primeFactors_mul (by decide) (Nat.mul_ne_zero hp.ne_zero hq.ne_zero),
      Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
      show (4:ℕ).primeFactors = {2} by
        change (2*2:ℕ).primeFactors = {2}
        rw [Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors, union_idempotent]]
    ext x; simp [or_assoc]
  have atTwo : chi (2:ZMod 4)=0 := by
    change ((ZMod.χ₄ (2:ZMod 4) : ℤ) : ℂ)=0
    rw [show ZMod.χ₄ (2:ZMod 4)=0 by decide]; norm_num
  rw [reading, LFunction_changeLevel _ _ (.inl nonprincipal), factors]
  simp [op.symm, oq.symm, ne, Complex.cpow_neg_one, atTwo, weight, div_eq_mul_inv,
    mul_right_comm, LFunction_apply_one_ne_zero nonprincipal]

/-- At every cutoff the product can use just the exposed prime factors. -/
theorem cutoff_stages {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (B : ℕ) :
    cutoff (p*q) B = (if p≤B then weight p else 1)*(if q≤B then weight q else 1) := by
  have support : (range (B+1)).filter (fun l => l.Prime ∧ l ∣ p*q) =
      ({p,q} : Finset ℕ).filter (·≤B) := by
    ext l
    simp only [mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hl,prime,dvd⟩
      rcases prime.dvd_mul.mp dvd with lp|lq
      · exact ⟨.inl ((Nat.prime_dvd_prime_iff_eq prime hp).mp lp),by omega⟩
      · exact ⟨.inr ((Nat.prime_dvd_prime_iff_eq prime hq).mp lq),by omega⟩
    · rintro ⟨rfl|rfl,hl⟩
      · exact ⟨by omega,hp,dvd_mul_right ..⟩
      · exact ⟨by omega,hq,dvd_mul_left ..⟩
  rw [cutoff,support]
  by_cases a : p≤B <;> by_cases b : q≤B <;> simp [Finset.filter_insert,Finset.filter_singleton,a,b,ne]

/-- The early reading stays exactly one even when the primes have different signs. -/
theorem cutoff_below {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (early : B<p) :
    cutoff (p*q) B = 1 := by simp [cutoff_stages hp hq lt.ne,not_le.mpr early,not_le.mpr (early.trans lt)]

/-- Direct Euler corrections recover the analytic reading once both primes have been exposed. -/
theorem cutoff_complete {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : p≠2) (oq : q≠2) (late : q≤B) [NeZero (p*q)] : cutoff (p*q) B=reading (p*q) := by
  simp [cutoff_stages hp hq lt.ne, euler hp hq lt.ne op oq, late, lt.le.trans late]

/-- The factor-bearing character differs from its fixed base precisely by
the principal-character mask of the public modulus N. -/
theorem coefficient (N k : ℕ) [NeZero N] :
    changeLevel (show 4∣4*N from dvd_mul_right ..) chi (k:ZMod (4*N)) =
      if k.Coprime N then chi (k:ZMod 4) else 0 := by
  let h : 4∣4*N := dvd_mul_right ..
  by_cases cop : k.Coprime (4*N)
  · obtain ⟨_,right⟩ := Nat.coprime_mul_iff_right.mp cop
    have hu := (ZMod.isUnit_iff_coprime k (4*N)).mpr cop
    have eq := changeLevel_eq_cast_of_dvd chi h hu.unit
    rw [hu.unit_spec, ZMod.cast_natCast h] at eq
    simpa only [if_pos right] using eq
  · have nu : ¬IsUnit (k:ZMod (4*N)) := fun hu => cop ((ZMod.isUnit_iff_coprime ..).mp hu)
    rw [MulChar.map_nonunit _ nu]
    split_ifs with right
    · have low : ¬IsUnit (k:ZMod 4) := fun hu =>
        cop (Nat.coprime_mul_iff_right.mpr ⟨(ZMod.isUnit_iff_coprime ..).mp hu,right⟩)
      rw [MulChar.map_nonunit _ low]
    · rfl

/-- The smaller prime itself is a witness as soon as the cutoff reaches it.
The induced coefficient is zero while its base value is one or minus one. -/
theorem first_change {p q : ℕ} (hp : p.Prime) (op : p≠2) [NeZero (p*q)] :
    changeLevel (show 4∣4*(p*q) from dvd_mul_right ..) chi (p:ZMod (4*(p*q)))=0 ∧
      chi (p:ZMod 4)≠0 := by
  have nc := fun (cop : p.Coprime (p*q)) => hp.coprime_iff_not_dvd.mp cop (dvd_mul_right ..)
  constructor
  · rw [coefficient,if_neg nc]
  · rw [chi_at (hp.odd_of_ne_two op)]
    unfold sign
    split_ifs <;> norm_num

/-- Any finite weighted character sum through B<p has the same value at
the induced and base levels, using exactly the same weights on both sides. -/
theorem weighted_prefix {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (early : B<p) [NeZero (p*q)] (w : ℕ → ℂ) :
    (∑ k ∈ Icc 1 B, w k * changeLevel (show 4∣4*(p*q) from dvd_mul_right ..) chi
      (k:ZMod (4*(p*q)))) = ∑ k ∈ Icc 1 B, w k * chi (k:ZMod 4) := by
  apply sum_congr rfl
  intro k hk
  obtain ⟨pos,cap⟩ := mem_Icc.mp hk
  have cop {l:ℕ} (prime : l.Prime) (kl : k<l) : k.Coprime l :=
    (prime.coprime_iff_not_dvd.mpr (fun divides => (not_le_of_gt kl) (Nat.le_of_dvd pos divides))).symm
  rw [coefficient,if_pos (Nat.coprime_mul_iff_right.mpr
    ⟨cop hp (cap.trans_lt early),cop hq ((cap.trans_lt early).trans lt)⟩)]

/-- The finite group counted by the analytic ratio is the actual norm-one circle modulo N. -/
noncomputable def circleCount (N : ℕ) [NeZero N] : ℕ :=
  (SphereCircleIdentity.circle (ZMod N) 1).card

private theorem circle_formula {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (op : p≠2) (oq : q≠2) :
    (circleCount (p*q):ℤ)=((p:ℤ)-sign p)*((q:ℤ)-sign q) :=
  SphereCircleIdentity.semiprime ne op oq isUnit_one

/-- No RH or class number premise is used. Multiplying the ratio by the
public N gives exactly the circle count. -/
theorem reading_eq_circle {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (op : p≠2) (oq : q≠2) : (p*q:ℕ)*reading (p*q)=(circleCount (p*q):ℂ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have cp : (p:ℂ)≠0 := by exact_mod_cast hp.ne_zero
  have cq : (q:ℂ)≠0 := by exact_mod_cast hq.ne_zero
  have count : (circleCount (p*q):ℂ)=((p:ℂ)-(sign p:ℂ))*((q:ℂ)-(sign q:ℂ)) := by
    exact_mod_cast circle_formula ne op oq
  rw [count,euler hp hq ne op oq]
  simp only [Nat.cast_mul,weight,chi_at (hp.odd_of_ne_two op),chi_at (hq.odd_of_ne_two oq)]
  field_simp

/-- Rounding an odd conductor to its nearest multiple of sixteen has no ties. -/
def round16 (n : ℕ) : ℕ := 16*((n+8)/16)

theorem round16_iff {n c : ℕ} (odd : Odd n) (grid : 16∣c) :
    round16 n=c ↔ |(c:ℤ)-(n:ℤ)|<8 := by
  obtain ⟨k,rfl⟩ := grid
  obtain ⟨a,ha⟩ := odd
  simp only [round16,Nat.cast_mul,Nat.cast_ofNat,abs_lt]
  omega

private theorem circle_grid {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (op : p≠2) (oq : q≠2) : 16∣circleCount (p*q) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨a,ha⟩ := PrimeFactors.ThreeSquareRadiusCounts.four_dvd (hp.odd_of_ne_two op)
  obtain ⟨b,hb⟩ := PrimeFactors.ThreeSquareRadiusCounts.four_dvd (hq.odd_of_ne_two oq)
  have grid : (16:ℤ) ∣ (circleCount (p*q):ℤ) := by
    refine ⟨a*b,?_⟩
    rw [circle_formula ne op oq,ha,hb]; ring
  exact_mod_cast grid

/-- A supplied real approximation to the analytic ratio at error below
8/N suffices to recover the circle count by rounding on the grid 16ℤ. -/
theorem precision {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q)
    (op : p≠2) (oq : q≠2) (x : ℝ)
    (accuracy : |x - (reading (p*q)).re| < 8/(p*q:ℕ)) :
    16*⌊(((p*q:ℕ):ℝ)*x+8)/16⌋ = (circleCount (p*q):ℤ) := by
  have pos : 0<((p*q:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos
  have value : ((p*q:ℕ):ℝ)*(reading (p*q)).re = circleCount (p*q) := by
    simpa [Complex.mul_re] using
      congrArg Complex.re (reading_eq_circle ne op oq)
  have interval : |((p*q:ℕ):ℝ)*x - circleCount (p*q)| < 8 := calc
    _ = |((p*q:ℕ):ℝ)*(x-(reading (p*q)).re)| := by rw [mul_sub,value]
    _ = |x-(reading (p*q)).re| * ((p*q:ℕ):ℝ) := by rw [abs_mul,abs_of_pos pos,mul_comm]
    _ < 8 := (lt_div_iff₀ pos).mp accuracy
  obtain ⟨k,grid⟩ := circle_grid ne op oq
  rw [grid] at interval ⊢
  push_cast at interval ⊢
  have bounds := abs_lt.mp interval
  have floor : ⌊(((p*q:ℕ):ℝ)*x+8)/16⌋ = (k:ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  push_cast at floor
  rw [floor]

/-- Exact error in using the factor-blind Euler value one. -/
theorem bias {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (op : p≠2) (oq : q≠2) :
    (circleCount (p*q):ℤ)-(p*q:ℕ) = -(p:ℤ)*sign q-(q:ℤ)*sign p+sign p*sign q := by
  rw [circle_formula ne op oq,Nat.cast_mul]; ring

/-- The known circle count gives the factor sum or difference, with its
branch determined by the product alone. -/
theorem signed_distance {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q)
    (op : p≠2) (oq : q≠2) :
    |(circleCount (p*q):ℤ)-(p*q:ℕ)-sign (p*q)| =
      if (p*q)%4=1 then (p:ℤ)+q else (q:ℤ)-p := by
  have po := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two op)
  have qo := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two oq)
  have pq : (p:ℤ)≤q := by exact_mod_cast lt.le
  rw [bias lt.ne op oq]
  rcases (show p%4=1 ∨ p%4=3 by omega) with a|a <;>
    rcases (show q%4=1 ∨ q%4=3 by omega) with b|b <;>
    norm_num [sign,Nat.mul_mod,a,b] <;>
    first | positivity | (rw [abs_of_nonneg (by linarith)]; ring) | (rw [abs_of_nonpos (by linarith)]; ring)

/-- Complete classification for odd distinct primes. Changing which prime is
one modulo four changes the error by two, but leaves the successful gaps unchanged. -/
theorem rounds_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q)
    (op : p≠2) (oq : q≠2) :
    round16 (p*q)=circleCount (p*q) ↔ p%4 ≠ q%4 ∧ (q=p+2 ∨ q=p+6) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have oddp := hp.odd_of_ne_two op
  have oddq := hq.odd_of_ne_two oq
  have p_odd := Nat.odd_iff.mp oddp
  have q_odd := Nat.odd_iff.mp oddq
  have pl := hp.two_le
  rw [round16_iff (oddp.mul oddq) (circle_grid lt.ne op oq), bias lt.ne op oq,abs_lt]
  unfold sign
  split_ifs <;> simp only [mul_neg,neg_mul,mul_one,one_mul,neg_neg] <;> omega

/-- Every successful factor-blind rounding is already a first-midpoint
Fermat factorization, with the displayed half-gap furnishing the square. -/
theorem first_fermat {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (lt : p<q)
    (op : p≠2) (oq : q≠2) (rounded : round16 (p*q)=circleCount (p*q)) :
    ceilSqrt (p*q)=(p+q)/2 ∧ ((p+q)/2)^2=p*q+((q-p)/2)^2 := by
  have pl : 2<p := lt_of_le_of_ne (Fact.out : p.Prime).two_le op.symm
  obtain alt|alt := ((rounds_iff lt op oq).mp rounded).2 <;> subst q
  all_goals
    constructor
    · apply le_antisymm
      · apply ceilSqrt_le_iff.mpr
        first | rw [show (p+(p+2))/2=p+1 by omega]; nlinarith
              | rw [show (p+(p+6))/2=p+3 by omega]; nlinarith
      · by_contra! less
        have lower := ceilSqrt_le_iff.mp (Nat.le_sub_one_of_lt less)
        first | rw [show (p+(p+2))/2-1=p by omega] at lower; nlinarith
              | rw [show (p+(p+6))/2-1=p+2 by omega] at lower; nlinarith
    · first | rw [show (p+(p+2))/2=p+1 by omega, show (p+2-p)/2=1 by omega]; ring
            | rw [show (p+(p+6))/2=p+3 by omega, show (p+6-p)/2=3 by omega]; ring

end PrimeFactors.GaussianConductorReading
