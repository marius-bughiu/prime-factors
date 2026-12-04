import Mathlib.Data.Nat.Sqrt
import PrimeFactors.FactorSum

/-! A direct sum-window comparison for the supplied residue in the higher-degree
measurement model. The modulus of the sum is the square of the supplied divisor. -/
namespace PrimeFactors.ResidueAlignedSumWindow

/-- Ceiling of twice the real square root at positive inputs. -/
def lower (n : ℕ) := (4*n-1).sqrt+1

/-- Largest integer whose square is strictly below 9n/2. -/
def upper (n : ℕ) := ((9*n-1)/2).sqrt

/-- First sum at or above the lower endpoint in the promised class. -/
def first (n m : ℕ) := lower n+(n+1-lower n)%(m^2)

theorem endpoints {p q : ℕ} (pos : 0<p) (lt : p<q) (band : q<2*p) :
    lower (p*q)≤p+q ∧ p+q≤upper (p*q) := by
  have prod := Nat.mul_pos pos (pos.trans lt)
  have discr : 4*(p*q)≤(p+q)^2 := by nlinarith only [sq_nonneg ((q:ℤ)-p)]
  have strict : 2*(p+q)^2<9*(p*q) := by
    zify at pos lt band ⊢
    nlinarith only [mul_pos (sub_pos.mpr band) (show (0:ℤ)<2*q-p by omega)]
  constructor
  · exact Nat.succ_le_of_lt (Nat.sqrt_lt'.mpr (by omega))
  · exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide : 0<2)).mpr (by omega))

/-- The factor-pair sum occurs on this public progression, with a bound on
the number of increments from its first term. -/
theorem progression {p q m a b : ℕ} (pos : 0<p) (lt : p<q) (band : q<2*p)
    (pa : p=m*a+1) (qb : q=m*b+1) :
    ∃ t≤(upper (p*q)-lower (p*q))/(m^2), p+q=first (p*q) m+m^2*t := by
  obtain ⟨lo,hi⟩:=endpoints pos lt band
  have expansion : p*q+1=(p+q)+m^2*(a*b) := by rw [pa,qb];ring
  have subtract : p*q+1-lower (p*q)=(p+q-lower (p*q))+m^2*(a*b) := by omega
  have base : first (p*q) m=lower (p*q)+(p+q-lower (p*q))%(m^2) := by
    simp only [first,subtract,Nat.add_mul_mod_self_left]
  refine ⟨(p+q-lower (p*q))/(m^2),Nat.div_le_div_right (by omega),?_⟩
  have split := Nat.mod_add_div (p+q-lower (p*q)) (m^2)
  omega

theorem single {p q m a b : ℕ} (pos : 0<p) (lt : p<q) (band : q<2*p)
    (pa : p=m*a+1) (qb : q=m*b+1)
    (fits : upper (p*q)-lower (p*q)<m^2) :
    first (p*q) m=p+q := by
  obtain ⟨t,ht,eq⟩ := progression pos lt band pa qb
  rw [Nat.div_eq_of_lt fits] at ht
  simpa [show t=0 by omega] using eq.symm

/-- The common odd-prime promise lets the sum sieve use the least common
multiple of 2 and the supplied modulus even when that modulus is odd. -/
theorem parity_stride {p m a : ℕ} (po : Odd p) (pa : p=m*a+1) :
    ∃ b, p=Nat.lcm 2 m*b+1 := by
  obtain ⟨j,hj⟩:=po
  have two : 2∣p-1 := ⟨j,by omega⟩
  have stride : m∣p-1 := ⟨a,by omega⟩
  obtain ⟨b,hb⟩:=Nat.lcm_dvd two stride
  exact ⟨b,by omega⟩

/-- A public width bound for every positive product through 2048 bits. -/
theorem fullwidth_span {n : ℕ} (pos : 0<n) (bits : n<2^2048) :
    upper n-lower n<2^1021 := by
  have lpos : 0<lower n := Nat.succ_pos _
  have lfloor := Nat.lt_succ_sqrt' (4*n-1)
  change 4*n-1<(lower n)^2 at lfloor
  have lmin : 4*n≤(lower n)^2 := by omega
  have umax := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (Nat.sqrt_le' ((9*n-1)/2))
  change (upper n)^2*2≤9*n-1 at umax
  have scale : 16*upper n<17*lower n := by
    by_contra! h
    have sq := Nat.pow_le_pow_left h 2
    nlinarith only [sq,umax,lmin,Nat.sub_le (9*n) 1,sq_pos_of_pos lpos]
  have lift : lower n≤2^1025 := by
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt'.mpr
    have big : (2^1025:ℕ)^2=4*2^2048 := by norm_num
    rw [big]
    omega
  have mag : (2:ℕ)^1025=16*2^1021 := by norm_num
  omega

theorem wide_single {p q m a b : ℕ} (pos : 0<p) (lt : p<q) (band : q<2*p)
    (bits : p*q<2^2048) (width : 2^511≤m) (pa : p=m*a+1) (qb : q=m*b+1) :
    first (p*q) m=p+q := by
  apply single pos lt band pa qb
  have limit := fullwidth_span (Nat.mul_pos pos (pos.trans lt)) bits
  exact limit.trans_le ((by norm_num : (2:ℕ)^1021≤(2^511)^2).trans (Nat.pow_le_pow_left width 2))

end PrimeFactors.ResidueAlignedSumWindow
