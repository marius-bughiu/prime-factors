import PrimeFactors.QuadraticClassEight
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Ordinary quadratic class numbers with identical small Euler factors

Choose a prime product N congruent to minus one modulo a growing factorial.
For every a up to the chosen range, [a,1,(N+1)/(4a)] contributes to the actual
enumeration of primitive reduced forms. The class-number corollary spells out
the classical identification of this enumeration with the ordinary class
number of the maximal order at a fundamental discriminant. -/

namespace PrimeFactors.EulerReadingsClassNumber

open DyadicGenus

private noncomputable def cell (N a b : ℕ) : ℕ :=
  let c := (b*b+N)/(4*a)
  if 4*a*c != b*b+N || c<a || Nat.gcd a (Nat.gcd b c) != 1 then 0
  else if b==0 || b==a || a==c then 1 else 2

private noncomputable def row (N a : ℕ) : ℕ := ((List.range (a+1)).map (cell N a)).sum

private theorem step (N k : ℕ) : reducedCountThrough N (k+1) =
    reducedCountThrough N k + row N (k+1) := by
  simp only [reducedCountThrough,List.range_succ (n:=k),List.map_append,List.sum_append,
    List.map_singleton,List.sum_singleton,row,cell]
  rfl

private theorem row_lower {N a : ℕ} (pos : 0 < a) (size : 4*a^2 < N+1)
    (div : 4*a ∣ N+1) : (if a = 1 then 1 else 2) ≤ row N a := by
  have mem : cell N a 1 ∈ (List.range (a+1)).map (cell N a) := by
    exact List.mem_map.mpr ⟨1,List.mem_range.mpr (by omega),rfl⟩
  have ge := List.le_sum_of_mem mem
  apply le_trans _ ge
  let c := (1+N)/(4*a)
  have eq : 4*a*c=1+N := by
    apply Nat.mul_div_cancel'
    simpa only [Nat.add_comm] using div
  have lt : a < c := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*a) h
    nlinarith only [this,size,eq]
  change _ ≤ (if 4*a*((1*1+N)/(4*a)) != 1*1+N || (1*1+N)/(4*a)<a ||
    Nat.gcd a (Nat.gcd 1 ((1*1+N)/(4*a))) != 1 then 0 else _)
  simp only [one_mul]
  change _ ≤ (if 4*a*c != 1+N || c<a || Nat.gcd a (Nat.gcd 1 c) != 1 then 0
    else if 1==0 || 1==a || a==c then 1 else 2)
  by_cases first : a = 1 <;> simp_all [Nat.not_lt_of_ge lt.le,Ne.symm lt.ne] <;> split <;> omega

/-- Each leading coefficient up to k contributes two opposite middle
coefficients, except at a=1 where the canonical tie convention gives one. -/
theorem many_forms {N k : ℕ} (size : 4*k^2 ≤ N) (div : 4*k.factorial ∣ N+1) :
    2*k ≤ reducedCountThrough N ((N/3).sqrt) + 1 := by
  have byRow : ∀ j ≤ k, 2*j ≤ reducedCountThrough N j + 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro inside
      have pos : 0 < j+1 := by omega
      have rowBound := row_lower (a:=j+1) pos
        (lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left inside 2))
          (Nat.lt_succ_of_le size))
        (dvd_trans (Nat.mul_dvd_mul_left 4 (Nat.dvd_factorial pos inside)) div)
      rw [step]
      cases j with
      | zero => simp at rowBound ⊢; omega
      | succ j =>
        have prev := ih (by omega)
        simp at rowBound
        omega
  have bound : k ≤ (N/3).sqrt := Nat.le_sqrt'.mpr
    ((Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith only [size]))
  have monotone : Monotone (reducedCountThrough N) :=
    monotone_nat_of_le_succ fun j => by rw [step]; omega
  exact (byRow k le_rfl).trans (Nat.add_le_add_right (monotone bound) 1)

/-- Every queried odd prime through B splits; the dyadic prime splits
because the discriminant is one modulo eight. Both prime factors may be
required to exceed any supplied lower endpoint A. -/
theorem all_split (B k A : ℕ) :
    ∃ p q : ℕ, A < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p*q % 8 = 7 ∧
      (∀ l : ℕ, l.Prime → l ≤ B → jacobiSym (-(p*q : ℕ) : ℤ) l = 1) ∧
      2*k ≤ reducedCountThrough (p*q) ((p*q/3).sqrt) + 1 := by
  let M := 8*(max B k).factorial
  letI : NeZero M := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.factorial_pos _))⟩
  obtain ⟨p,lp,pp,hp⟩ := Nat.forall_exists_prime_gt_and_eq_mod (isUnit_one (M := ZMod M))
    (max A (4*k^2))
  obtain ⟨q,lt,qp,hq⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    (isUnit_one (M := ZMod M)).neg p
  have congr : M ∣ p*q+1 := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hp,hq]; ring
  have eight : 8 ∣ p*q+1 := dvd_trans (dvd_mul_right 8 _) congr
  have rem := Nat.mod_eq_zero_of_dvd eight
  have room : 4*k^2 ≤ p*q := (le_max_right A _).trans
    (lp.le.trans (Nat.le_mul_of_pos_right _ qp.pos))
  refine ⟨p,q,(le_max_left ..).trans_lt lp,lt,pp,qp,by omega,?_,many_forms room ?_⟩
  · intro l prime small
    have ldiv : l ∣ p*q+1 := dvd_trans ((Nat.dvd_factorial prime.pos
      (small.trans (le_max_left B k))).trans (dvd_mul_left _ 8)) congr
    have eq : -(p*q : ℕ) ≡ (1 : ℤ) [ZMOD l] := by
      rw [Int.modEq_iff_dvd]
      simpa [sub_neg_eq_add,add_comm] using (Int.natCast_dvd_natCast.mpr ldiv)
    rw [jacobiSym.mod_left' eq, jacobiSym.one_left]
  · apply dvd_trans _ congr
    exact Nat.mul_dvd_mul (by decide : 4 ∣ 8) (Nat.factorial_dvd_factorial (le_max_right B k))

/-- Gauss's reduced-form / ideal-class correspondence for the negative
fundamental discriminants used here. An explicit interface to the external
identification; the combinatorial counts above are independent of it. -/
def FormClassInput : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → p*q % 8 = 7 →
    QuadraticClassEight.classNumber false (p*q) =
      reducedCountThrough (p*q) ((p*q/3).sqrt)

/-- Any estimator depending only on this fixed prime prefix has an unbounded
absolute underestimation on its all-split observation vector. -/
theorem arbitrarily_large (correspondence : FormClassInput) (B H A : ℕ) :
    ∃ p q : ℕ, A < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p*q%8=7 ∧
      (∀ l : ℕ, l.Prime → l ≤ B → jacobiSym (-(p*q : ℕ) : ℤ) l = 1) ∧
      H < QuadraticClassEight.classNumber false (p*q) := by
  obtain ⟨p,q,above,lt,pp,qp,br,signs,large⟩ := all_split B (H+1) A
  refine ⟨p,q,above,lt,pp,qp,br,signs,?_⟩
  rw [correspondence p q pp qp lt br]
  omega

/-- The two 14-bit fundamental discriminants share every local Euler factor
through prime 23. The first separating prime is 29. Their actual reduced
counts differ modulo eight, with both pairs made of seven-bit primes. -/
theorem matched_controls :
    ([3,5,7,11,13,17,19,23].map (jacobiSym (-9167))) =
      [1,-1,-1,-1,-1,1,-1,-1] ∧
    ([3,5,7,11,13,17,19,23].map (jacobiSym (-11663))) =
      [1,-1,-1,-1,-1,1,-1,-1] ∧
    jacobiSym (-9167) 29 = -1 ∧ jacobiSym (-11663) 29 = 1 ∧
    9167%8=7 ∧ 11663%8=7 ∧ 9167=89*103 ∧ 11663=107*109 ∧
    Nat.Prime 89 ∧ Nat.Prime 103 ∧ Nat.Prime 107 ∧ Nat.Prime 109 ∧
    reducedCountThrough 9167 ((9167/3).sqrt) = 54 ∧
    reducedCountThrough 11663 ((11663/3).sqrt) = 58 := by
  have first : (9167/3).sqrt = 55 := Nat.le_antisymm
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))
  have second : (11663/3).sqrt = 62 := Nat.le_antisymm
    (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (by decide))) (Nat.le_sqrt'.mpr (by decide))
  rw [first,second]
  refine ⟨?_,?_,by norm_num,by norm_num,by decide,by decide,by decide,by decide,
    by norm_num,by norm_num,by norm_num,by norm_num,by decide +kernel,by decide +kernel⟩ <;>
    norm_num

theorem matched_class_numbers (correspondence : FormClassInput) :
    QuadraticClassEight.classNumber false 9167 = 54 ∧
      QuadraticClassEight.classNumber false 11663 = 58 := by
  obtain ⟨_,_,_,_,br₁,br₂,n₁,n₂,p₁,q₁,p₂,q₂,h₁,h₂⟩ := matched_controls
  rw [n₁, correspondence 89 103 p₁ q₁ (by decide) (n₁ ▸ br₁), ←n₁,
    n₂, correspondence 107 109 p₂ q₂ (by decide) (n₂ ▸ br₂), ←n₂]
  exact ⟨h₁,h₂⟩

/-- Even after supplying the usual square-root size factor, a single
multiplier for the shared Euler readings makes a relative error over 1/41
on at least one of the two exact class counts. -/
theorem scaled_estimate (z : ℝ) :
    let u := 54 / Real.sqrt 9167
    let v := 58 / Real.sqrt 11663
    u/41 < |z-u| ∨ v/41 < |z-v| := by
  let x : ℝ := Real.sqrt 9167
  let y : ℝ := Real.sqrt 11663
  have xp : 0 < x := Real.sqrt_pos.2 (by norm_num)
  have yp : 0 < y := Real.sqrt_pos.2 (by norm_num)
  have x2 : x^2=9167 := Real.sq_sqrt (by norm_num)
  have y2 : y^2=11663 := Real.sq_sqrt (by norm_num)
  have ratio : 21*(58/y) < 20*(54/x) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ yp xp]
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [x2,y2]
  change (54/x)/41 < |z-54/x| ∨ (58/y)/41 < |z-58/y|
  by_contra! h
  have lo := (abs_le.mp h.1).1
  have hi := (abs_le.mp h.2).2
  linarith

end PrimeFactors.EulerReadingsClassNumber
