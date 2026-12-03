import PrimeFactors.ResidueAlignedDegreeMeasurement
import PrimeFactors.NodalPascalSpectrum

/-! One translation of a nodal polynomial of degree m+1, and the cost of a successful column. -/
noncomputable section
namespace PrimeFactors.NodalDegreeAnchor

open Polynomial
open scoped Polynomial

def model (m : ℕ) : ℤ[X] := X^m * (X+1)

/-- At the root -1 the translated coefficient is a single signed binomial. -/
theorem signed {m n : ℕ} (index : m ∣ n-1) :
    ResidueAlignedDegreeMeasurement.reading m (model m) n (-1) =
      (-1 : ℤ)^((n-1)/m) * ((n-1).choose ((n-1)/m) : ℤ) := by
  let h := (n-1)/m
  have prod : m*h=n-1 := Nat.mul_div_cancel' index
  have lo : h≤n-1 := Nat.div_le_self _ _
  have shift : (model m).comp (X+C (-1)) = (X+C (-1))^m * X := by simp [model]
  change (((model m).comp (X+C (-1)))^h).coeff (n-1) = _
  rw [shift,mul_pow,←pow_mul,prod,coeff_mul_X_pow',if_pos lo,coeff_X_add_C_pow,
    Nat.choose_symm lo,Nat.sub_sub_self lo]

/-- The factor congruences are unnecessary for this one observation. -/
theorem gcd {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (band : q<2*p)
    (hm : 2≤m) (index : m ∣ p*q-1) :
    (ResidueAlignedDegreeMeasurement.reading m (model m) (p*q) (-1)).natAbs.gcd (p*q) =
      if (m-1)*(q-p)<p then p else 1 := by
  rw [signed index]
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,
    one_mul,Int.natAbs_natCast]
  change NodalPascalSpectrum.rowGCD _ _ = _
  rw [NodalPascalSpectrum.fraction hp hq lt band hm]
  have eq : (m-1)*q=(m-1)*(q-p)+(m-1)*p := by
    rw [←Nat.mul_add,Nat.sub_add_cancel lt.le]
  have mp : m*p=(m-1)*p+p := calc
    m*p=((m-1)+1)*p := congrArg (·*p) (by omega)
    _ = _ := by ring
  have cut : (m-1)*q<m*p ↔ (m-1)*(q-p)<p := by omega
  simp only [cut]

/-- If both primes are 1 modulo m, the smallest possible positive gap is m. -/
theorem spacing {m p q a b : ℕ} (hm : 2≤m) (pa : p=m*a+1) (qb : q=m*b+1)
    (lt : p<q) (hit : (m-1)*(q-p)<p) : m*(m-1)<p ∧ m-1≤a := by
  have ab : a<b := by
    by_contra! h
    have := Nat.mul_le_mul_left m h
    omega
  have gap : m≤q-p := by
    have h := Nat.mul_le_mul_left m (show a+1≤b by omega)
    rw [Nat.mul_add,Nat.mul_one] at h
    omega
  have mm : m*(m-1)<p := (by simpa only [Nat.mul_comm m (m-1)] using
    (Nat.mul_le_mul_left (m-1) gap).trans_lt hit)
  exact ⟨mm,(Nat.le_of_mul_le_mul_left (by omega : m*(m-1)≤m*a) (by omega))⟩

/-- A successful residue-aligned anchor costs more than B*q binomial updates
whenever the smaller prime exceeds B(B+1)+1. -/
theorem work_floor {m p q a b B : ℕ} (hm : 2≤m) (pa : p=m*a+1) (qb : q=m*b+1)
    (lt : p<q) (hit : (m-1)*(q-p)<p) (large : B*(B+1)+1<p) :
    B*q < (p*q-1)/m := by
  have stride := (spacing hm pa qb lt hit).2
  have ba : B<a := by
    by_contra! h
    have cap := Nat.mul_le_mul (show m≤B+1 by omega) h
    rw [Nat.mul_comm (B+1) B] at cap
    omega
  have idx : p*q-1=m*(a*q+b) := by
    have h : p*q=m*(a*q+b)+1 := by
      calc
        p*q = (m*a)*q+q := by rw [pa,Nat.add_mul,Nat.one_mul]
        _ = (m*a)*q+(m*b+1) := congrArg ((m*a)*q+·) qb
        _ = _ := by ring
    omega
  rw [idx,Nat.mul_div_cancel_left _ (by omega)]
  exact (Nat.mul_lt_mul_of_pos_right ba (by omega)).trans_le (Nat.le_add_right _ _)

/-- Even with just the product-index condition, a successful column costs at
least the smaller prime times the gap in direct binomial updates. -/
theorem gap_work {m p q : ℕ} (hm : 2≤m) (pos : 0<p) (lt : p<q)
    (hit : (m-1)*(q-p)<p) : p*(q-p) ≤ (p*q-1)/m := by
  have eq : m*(q-p)=(m-1)*(q-p)+(q-p) := calc
    m*(q-p)=((m-1)+1)*(q-p) := congrArg (·*(q-p)) (by omega)
    _ = _ := by ring
  have cut : m*(q-p)<q := by omega
  have h := Nat.mul_lt_mul_of_pos_left cut pos
  rw [Nat.le_div_iff_mul_le (by omega)]
  have eq' : p*(q-p)*m=p*(m*(q-p)) := by ring
  omega

/-- Count Fermat midpoint increments separately from the cost of each
square test. Starting at the floor square root gives a conservative bound. -/
theorem fermat_comparison {m p q : ℕ} (hm : 2≤m) (pos : 0<p) (lt : p<q)
    (hit : (m-1)*(q-p)<p) :
    2*p*((p+q)/2-(p*q).sqrt) ≤ (p*q-1)/m := by
  have sq : p≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have short : 2*((p+q)/2-(p*q).sqrt)≤q-p := by omega
  calc
    2*p*((p+q)/2-(p*q).sqrt) = p*(2*((p+q)/2-(p*q).sqrt)) := by ring
    _ ≤ p*(q-p) := Nat.mul_le_mul_left p short
    _ ≤ _ := gap_work hm pos lt hit

/-- For two 1024-bit primes the aligned positive branch exceeds this
direct multiplication count, whichever admissible m was chosen. -/
theorem fullwidth {m p q a b : ℕ} (hm : 2≤m) (pa : p=m*a+1) (qb : q=m*b+1)
    (lt : p<q) (width : 2^1023≤p) (hit : (m-1)*(q-p)<p) : 2^1534 < (p*q-1)/m := by
  have large : 2^511*(2^511+1)+1<p :=
    lt_of_lt_of_le (by norm_num : (2:ℕ)^511*(2^511+1)+1<2^1023) width
  have scale : (2:ℕ)^1534=2^511*2^1023 := by rw [←pow_add]
  rw [scale]
  exact (Nat.mul_le_mul_left (2^511) (width.trans lt.le)).trans_lt (work_floor hm pa qb lt hit large)

end PrimeFactors.NodalDegreeAnchor
