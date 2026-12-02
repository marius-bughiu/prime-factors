import PrimeFactors.JacobiPrefixLagCovariance

/-! # What a rationally placed Jacobi-prefix increment-energy slope contains -/

namespace PrimeFactors.JacobiRationalLagSlopes
open Finset JacobiPrefixLagCovariance
open private PrimeFactors.JacobiPrefixLagCovariance.kernel
  PrimeFactors.JacobiPrefixLagCovariance.triangle_kernel
  PrimeFactors.JacobiPrefixLagCovariance.partial_kernel
  PrimeFactors.JacobiPrefixLagCovariance.second_parabola
  PrimeFactors.JacobiPrefixLagCovariance.public_kernel from PrimeFactors.JacobiPrefixLagCovariance
open private PrimeFactors.FilterSwapPhaseMoment.triangle_succ from PrimeFactors.FilterSwapPhaseMoment

noncomputable def slope (N h : ℕ) [NeZero N] : ℤ := energy N (h+1)-energy N h

private theorem delta {m : ℕ} (hm : 0<m) (h : ℕ) :
    parabola m (h+1)-parabola m h=(m:ℤ)-1-2*(h%m:ℕ) := by
  have eq:=PrimeFactors.FilterSwapPhaseMoment.triangle_succ h (PrimeFactors.JacobiPrefixLagCovariance.kernel m)
  rw [PrimeFactors.JacobiPrefixLagCovariance.partial_kernel hm] at eq
  simp only [PrimeFactors.JacobiPrefixLagCovariance.triangle_kernel hm,
    PrimeFactors.JacobiPrefixLagCovariance.kernel,dvd_zero,if_true] at eq
  linarith

/-- After multiplication by d, the carry at a rational lag has a linear
expression in the period and the public residue modulo d. -/
private theorem carry {m d : ℕ} (mp : 0<m) (dp : 0<d) (u : ℕ) :
    (d:ℤ)*((m*u/d)%m:ℕ)=(m:ℤ)*(u%d:ℕ)-(m*u%d:ℕ) := by
  have id : m*u=m*(u%d)+(m*(u/d))*d := by
    calc m*u=m*(u%d+d*(u/d)) := by rw [Nat.mod_add_div]
         _ = _ := by ring
  have low : m*(u%d)/d<m := (Nat.div_lt_iff_lt_mul dp).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ dp) mp)
  have rem : (m*u/d)%m=m*(u%d)/d := by
    rw [id,Nat.add_mul_div_right _ _ dp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
  have div:=Nat.mod_add_div (m*(u%d)) d
  rw [Nat.mul_mod_mod] at div
  rw [rem]
  have cast : ((m*u%d:ℕ):ℤ)+(d:ℤ)*(m*(u%d)/d:ℕ)=(m:ℤ)*(u%d:ℕ) := by exact_mod_cast div
  linarith

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]

theorem slope_eq (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) :
    slope (p*q) h=(p:ℤ)*q-p-q+1-2*((h%(p*q):ℕ)-(h%p:ℕ)-(h%q:ℕ)) := by
  unfold slope
  rw [energy_eq ne op oq,energy_eq ne op oq]
  have full:=delta (Nat.mul_pos hp.out.pos hq.out.pos) h
  push_cast only [Nat.cast_mul] at full
  linear_combination full-delta hp.out.pos h-delta hq.out.pos h

/-- At every rational lag, the first difference is a single linear form in
the prime factors with coefficients determined by their endings modulo d. -/
theorem rational (ne : p≠q) (op : p≠2) (oq : q≠2) (j d : ℕ) (dp : 0<d) :
    (d:ℤ)*slope (p*q) (j*(p*q)/d)=
      ((d:ℤ)-2*(j%d:ℕ))*((p:ℤ)*q)+(2*(j*q%d:ℕ)-(d:ℤ))*p+
      (2*(j*p%d:ℕ)-(d:ℤ))*q+d-2*(j*(p*q)%d:ℕ) := by
  have n:=carry (Nat.mul_pos hp.out.pos hq.out.pos) dp j
  have a:=carry hp.out.pos dp (j*q)
  have b:=carry hq.out.pos dp (j*p)
  rw [Nat.mul_comm (p*q) j] at n
  rw [show p*(j*q)=j*(p*q) by ring] at a
  rw [show q*(j*p)=j*(p*q) by ring] at b
  push_cast only [Nat.cast_mul] at n
  rw [slope_eq ne op oq]
  linear_combination -2*n+2*a+2*b

/-- A nonunit index contributes its public gcd to the running total. -/
def hitWeight (N u : ℕ) : ℤ := if N.gcd u=1 then 0 else (N.gcd u:ℤ)

private theorem next (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) (nz : ¬p*q∣h+1) :
    slope (p*q) (h+1)=slope (p*q) h+2-2*hitWeight (p*q) (h+1) := by
  have t:=PrimeFactors.JacobiPrefixLagCovariance.public_kernel ne nz
  have adj : PrimeFactors.JacobiPrefixLagCovariance.kernel (p*q) (h+1)-
      PrimeFactors.JacobiPrefixLagCovariance.kernel p (h+1)-
      PrimeFactors.JacobiPrefixLagCovariance.kernel q (h+1)=1-hitWeight (p*q) (h+1) := by
    unfold hitWeight
    split_ifs at t ⊢ <;> linarith
  simp only [slope,energy_eq ne op oq]
  linear_combination PrimeFactors.JacobiPrefixLagCovariance.second_parabola (Nat.mul_pos hp.out.pos hq.out.pos) h-
    PrimeFactors.JacobiPrefixLagCovariance.second_parabola hp.out.pos h-
    PrimeFactors.JacobiPrefixLagCovariance.second_parabola hq.out.pos h+2*adj

/-- At every lag in a period, the initial totient and the cumulative gcd
events completely explain the slope. The sum has exactly h positions. -/
theorem cumulative (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) (lt : h<p*q) :
    slope (p*q) h=((p:ℤ)-1)*(q-1)+2*h-2*∑j∈range h,hitWeight (p*q) (j+1) := by
  induction h with
  | zero => simp [slope_eq ne op oq]; ring
  | succ h ih =>
    have nz : ¬p*q∣h+1 := fun d=>(not_le_of_gt lt) (Nat.le_of_dvd (by omega) d)
    rw [next ne op oq h nz,ih (by omega),sum_range_succ]
    push_cast; ring

/-- The factor-ending cases at one third yield the negative sum, positive
sum, and one oriented difference after subtracting the public baseline. -/
theorem thirds (ne : p≠q) (op : p≠2) (oq : q≠2) :
    let N:=p*q
    let D:=3*slope N (N/3)
    (p%3=1 → q%3=1 → D=(N:ℤ)-((p:ℤ)+q)+1) ∧
    (p%3=2 → q%3=2 → D=(N:ℤ)+((p:ℤ)+q)+1) ∧
    (p%3=1 → q%3=2 → D=(N:ℤ)+((p:ℤ)-q)-1) ∧
    (p%3=2 → q%3=1 → D=(N:ℤ)+((q:ℤ)-p)-1) := by
  dsimp only
  have eq:=rational ne op oq 1 3 (by decide)
  simp only [one_mul,Nat.mod_eq_of_lt (by decide : 1<3)] at eq
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b <;>
    rw [Nat.mul_mod p q,a,b] at eq <;> norm_num at eq <;>
    push_cast only [Nat.cast_mul] <;> linear_combination eq

/-- The public product residue decides which absolute-value expression
is a sum and which is a gap. No individual prime ending is supplied. -/
theorem third_readout (ne : p≠q) (bp : 3<p) (bq : 3<q) :
    let N:=p*q
    let D:=3*slope N (N/3)
    (N%3=1 → |D-((N:ℤ)+1)|=(p:ℤ)+q) ∧
    (N%3=2 → |D-((N:ℤ)-1)|=|(p:ℤ)-q|) := by
  have sides {r : ℕ} (rp : r.Prime) (big : 3<r) : r%3=1 ∨ r%3=2 := by
    have nd : ¬3∣r := fun h=>big.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h)
    have nz:=mt Nat.dvd_of_mod_eq_zero nd
    omega
  have facts:=thirds ne (by omega) (by omega)
  dsimp only at facts ⊢
  rcases sides hp.out bp with a|a <;> rcases sides hq.out bq with b|b
  · have eq:=facts.1 a b
    rw [eq,Nat.mul_mod p q,a,b]
    norm_num
    rw [abs_of_nonpos (by omega)]; omega
  · have eq:=facts.2.2.1 a b
    rw [eq,Nat.mul_mod p q,a,b]
    norm_num
  · have eq:=facts.2.2.2 a b
    rw [eq,Nat.mul_mod p q,a,b]
    norm_num [abs_sub_comm (q:ℤ) p]
  · have eq:=facts.2.1 a b
    rw [eq,Nat.mul_mod p q,a,b]
    norm_num
    positivity

/-- All three cases occur. The same numerical slope can mean three
different relations at three different public products. -/
theorem controls : slope 91 30=24 ∧ slope 55 18=24 ∧ slope 77 25=24 := by
  letI : Fact (Nat.Prime 5):=⟨by decide⟩
  letI : Fact (Nat.Prime 7):=⟨by decide⟩
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  letI : Fact (Nat.Prime 13):=⟨by decide⟩
  have left := (thirds (p:=7) (q:=13) (by decide) (by decide) (by decide)).1 (by decide) (by decide)
  have both := (thirds (p:=5) (q:=11) (by decide) (by decide) (by decide)).2.1 (by decide) (by decide)
  have diff := (thirds (p:=7) (q:=11) (by decide) (by decide) (by decide)).2.2.1 (by decide) (by decide)
  norm_num at left both diff
  omega

end PrimeFactors.JacobiRationalLagSlopes
