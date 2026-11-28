import PrimeFactors.DivisorAliasInterval
import PrimeFactors.SumIntervalExclusion
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient

/-!
# What a whole-period squared-gcd measurement determines

The complete period contains one term for each index from 0 to N−1. For
N = pq with distinct primes, counting the multiples of p, q and pq gives a
closed formula for every nonnegative integer moment. For the second moment,
division by N gives (1+p−1/p)(1+q−1/q). This is the finite mean appearing in
the proposed analytic residue calculation.

The modulus and its full table determine the mean exactly. A supplied
estimate within 3/2 also suffices to determine the factor sum for balanced
primes at least eight. The table has N entries, and a nonzero index with a
proper gcd already gives a factor. The finite proofs here do not require a
limit of a zeta function or assume an efficient way to obtain its residue.
-/

namespace PrimeFactors.DivisorAliasGcdMean
open Finset

private theorem local_gcd {p t : ℕ} (hp : p.Prime) :
    t.gcd p = if p ∣ t then p else 1 := by
  split_ifs with div
  · exact Nat.gcd_eq_right div
  · exact (hp.coprime_iff_not_dvd.mpr div).symm.gcd_eq_one

private theorem layers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (t k : ℕ) :
    ((p*q).gcd t : ℝ)^k = 1+(if p∣t then (p:ℝ)^k-1 else 0)+
      (if q∣t then (q:ℝ)^k-1 else 0)+
      (if p*q∣t then ((p:ℝ)^k-1)*((q:ℝ)^k-1) else 0) := by
  have cop := (Nat.coprime_primes hp hq).mpr ne
  have both : p*q∣t ↔ p∣t ∧ q∣t :=
    ⟨fun d => ⟨(dvd_mul_right ..).trans d,(dvd_mul_left ..).trans d⟩,
     fun d => cop.mul_dvd_of_dvd_of_dvd d.1 d.2⟩
  rw [Nat.gcd_comm,cop.gcd_mul,local_gcd hp,local_gcd hq]
  by_cases dp : p∣t <;> by_cases dq : q∣t <;> simp [both,dp,dq,mul_pow]
  ring

/-- The full-period raw moment includes index zero and excludes the period
endpoint. The formula also holds for k=0 and k=1. -/
theorem period_moment {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (k : ℕ) :
    ∑ t∈range (p*q), ((p*q).gcd t : ℝ)^k =
      ((p:ℝ)^k+p-1)*((q:ℝ)^k+q-1) := by
  let n := p*q
  let f (t : ℕ) := (n.gcd t : ℝ)^k
  have span : range (n+1)=insert 0 (Ioc 0 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  have shift := Finset.sum_range_succ f n
  rw [span,Finset.sum_insert (by simp)] at shift
  have same : f 0=f n := by simp [f]
  have eq : ∑ t∈range n,f t=∑ t∈Ioc 0 n,f t := by linarith only [shift,same]
  change ∑ t∈range n,f t=_
  rw [eq]
  dsimp only [f,n]
  simp_rw [layers hp hq ne,sum_add_distrib]
  simp only [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,Nat.card_Ioc,Nat.sub_zero,
    nsmul_eq_mul,Nat.mul_div_cancel_left _ hp.pos,Nat.mul_div_cancel _ hq.pos,
    Nat.div_self (Nat.mul_pos hp.pos hq.pos),Nat.cast_one,Nat.cast_mul]
  ring

/-- The normalization is by N, with the complete residue system as the input. -/
noncomputable def mean (N : ℕ) : ℝ := (∑ j∈range N, (N.gcd j : ℝ)^2)/N

/-- A nonzero index below the period has squared-gcd contribution one or
its gcd is a nontrivial divisor of the product. -/
theorem individual_term {N j : ℕ} (positive : 0<j) (below : j<N) :
    (N.gcd j)^2=1 ∨ 1<N.gcd j ∧ N.gcd j<N ∧ N.gcd j∣N := by
  have one := Nat.gcd_pos_of_pos_right N positive
  by_cases eq : N.gcd j=1
  · exact Or.inl (by simp [eq])
  · exact Or.inr ⟨by omega,(Nat.le_of_dvd positive (Nat.gcd_dvd_right N j)).trans_lt below,
      Nat.gcd_dvd_left N j⟩

/-- Closed value of the normalized second moment on a semiprime. -/
theorem mean_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    mean (p*q) = (1+p-1/(p:ℝ))*(1+q-1/(q:ℝ)) := by
  rw [mean,period_moment hp hq ne,Nat.cast_mul]
  have pp : (p:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  have qp : (q:ℝ)≠0 := by exact_mod_cast hq.ne_zero
  field_simp
  ring

/-- A public class modulo four and a radius-two interval identify the
unique feasible integer sum. Measurement error 3/2 is permitted because
the intrinsic error in the centered squared-gcd mean is strictly below 1/2. -/
theorem reading_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (large : 8≤p) (balanced : q≤2*p) {y : ℝ}
    (accuracy : |y-mean (p*q)|≤3/2) (s : ℕ) :
    (s%4=(p*q+1)%4 ∧ |(y-(p*q:ℕ)+5/4)-(s:ℝ)|<2) ↔ s=p+q := by
  have natural : (p+q)%4=(p*q+1)%4 := SumIntervalExclusion.sum_congruence
    (Nat.odd_iff.mp ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega))))
  have err := DivisorAliasInterval.pole_error (p:=(p:ℝ)) (q:=(q:ℝ))
    (by exact_mod_cast large) (by exact_mod_cast ord.le) (by exact_mod_cast balanced)
  rw [←mean_eq hp hq ord.ne,←Nat.cast_mul] at err
  have center : |(y-(p*q:ℕ)+5/4)-((p+q:ℕ):ℝ)|<2 := by
    rw [abs_lt,Nat.cast_add]
    obtain ⟨l,r⟩ := abs_lt.mp err
    obtain ⟨u,v⟩ := abs_le.mp accuracy
    constructor <;> linarith only [l,r,u,v]
  constructor
  · rintro ⟨res,near⟩
    have lo : (s:ℤ)-((p+q:ℕ):ℤ)<4 := by exact_mod_cast
      (show (s:ℝ)-((p+q:ℕ):ℝ)<4 by linarith only [(abs_lt.mp near).1,(abs_lt.mp center).2])
    have hi : ((p+q:ℕ):ℤ)-s<4 := by exact_mod_cast
      (show ((p+q:ℕ):ℝ)-s<4 by linarith only [(abs_lt.mp near).2,(abs_lt.mp center).1])
    omega
  · rintro rfl
    exact ⟨natural,center⟩

/-- At 143 the exact mean has denominator 143, and its known shift puts the
true sum in the certified class even if the reading is moved by 3/2. -/
theorem control_143 : mean 143=23711/143 ∧
    ∀ y : ℝ, |y-mean 143|≤3/2 → ∀ s : ℕ,
      (s%4=0 ∧ |(y-143+5/4)-(s:ℝ)|<2) ↔ s=24 := by
  constructor
  · have h := mean_eq (p:=11) (q:=13) (by decide) (by decide) (by decide)
    norm_num at h ⊢
    exact h
  · intro y h s
    simpa using reading_iff (p:=11) (q:=13) (by decide) (by decide) (by decide)
      (by decide) (by decide) h s

end PrimeFactors.DivisorAliasGcdMean
