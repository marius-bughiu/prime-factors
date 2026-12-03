import PrimeFactors.CubicHasseNodalDegree
import PrimeFactors.ShortPascalRow

/-! The translate by −1 of the nodal cubic gives one signed central binomial coefficient. -/
namespace PrimeFactors.CubicHasseNodalAnchor

open Polynomial CubicHasseCoefficient CubicHasseNodalDegree
open scoped Polynomial
open private product_half from PrimeFactors.TranslatedHasse

/-- At the simple root, translating the nodal cubic reduces the reading to one binomial. -/
theorem value_neg_one {R : Type*} [CommRing R] (h : ℕ) :
    value (model R) h (-1) = (-1 : R)^h * ((2*h).choose h : R) := by
  have shift : (model R).comp (X+C (-1)) = (X+C (-1))^2 * X := by
    simp [model]
  rw [value,shift,mul_pow,←pow_mul,two_mul h,coeff_mul_X_pow,coeff_X_add_C_pow]
  simp

/-- Lucas removes the low base-p digit of the product's half-index. The factor
from that digit is nonzero, even when the partner is much larger than p. -/
theorem local_dvd {p q : ℕ} (hp : p.Prime) (po : Odd p) (qo : Odd q) :
    p ∣ (p*q-1).choose ((p*q-1)/2) ↔ p ∣ (q-1).choose ((q-1)/2) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,pa⟩ := po
  obtain ⟨b,qb⟩ := qo
  have half := product_half pa qb
  have row : p*q-1=2*a+p*(2*b) := by
    rw [qb,Nat.mul_add,Nat.mul_one]
    omega
  have ps := hp.pos
  have alo : a<p := by omega
  have dlo : 2*a<p := by omega
  have lucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n:=p*q-1) (k:=(p*q-1)/2) (p:=p)
  rw [half,row,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ ps,Nat.add_mul_div_left _ _ ps,Nat.mod_eq_of_lt dlo,
    Nat.mod_eq_of_lt alo,Nat.div_eq_of_lt dlo,Nat.div_eq_of_lt alo,zero_add,zero_add] at lucas
  have unit := ShortPascalRow.prime_above_row hp dlo (show a≤2*a by omega)
  rw [←row,←half] at lucas
  rw [lucas.dvd_iff (dvd_refl p),hp.dvd_mul,or_iff_right unit,
    show q-1=2*b by omega,show 2*b/2=b by omega]

/-- The larger prime cannot occur, regardless of the ratio of the two factors. -/
theorem larger_misses {p q : ℕ} (hq : q.Prime) (po : Odd p) (qo : Odd q) (lt : p<q) :
    ¬q ∣ (p*q-1).choose ((p*q-1)/2) := by
  rw [mul_comm p q,local_dvd hq qo po]
  exact ShortPascalRow.prime_above_row hq (by omega) (by omega)

/-- The smaller prime hits throughout the balanced interval. -/
theorem central_gcd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    ((p*q-1).choose ((p*q-1)/2)).gcd (p*q) = p := by
  apply NormBatchGCD.one_batch hq
  · apply (local_dvd hp po qo).mpr
    apply hp.dvd_choose <;> omega
  · exact larger_misses hq po qo lt

/-- Absolute value of the actual integer reading; the sign disappears in the gcd. -/
theorem magnitude (n : ℕ) :
    (reading (model ℤ) n (-1)).natAbs = (2*((n-1)/2)).choose ((n-1)/2) := by
  simp [reading,value_neg_one,Int.natAbs_mul,Int.natAbs_pow]

theorem anchor_gcd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (lt : p<q) (band : q<2*p) :
    (reading (model ℤ) (p*q) (-1)).natAbs.gcd (p*q) = p := by
  obtain ⟨a,ha⟩ := po.mul qo
  rw [magnitude,show 2*((p*q-1)/2)=p*q-1 by omega]
  exact central_gcd hp hq po qo lt band

/-- An exact integer evaluator must represent at least this magnitude. -/
theorem size_floor (n : ℕ) :
    2^((n-1)/2) ≤ (reading (model ℤ) n (-1)).natAbs := by
  rw [magnitude]
  exact ShortPascalRow.entry_floor le_rfl

theorem selected : (reading (model ℤ) 1961 (-1)).natAbs.gcd 1961 = 37 := by
  exact anchor_gcd (p:=37) (q:=53) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_exception : (reading (model ℤ) 6 (-1)).natAbs.gcd 6 = 6 := by
  rw [magnitude]
  decide

/-- A public half-index for the translated cubic at a row near the square root. -/
def rootIndex (n : ℕ) := (n.sqrt+1)/2

def diagonalGCD (n j : ℕ) := ((2*j).choose j).gcd n

theorem diagonal_value (n j : ℕ) :
    (value (model ℤ) j (-1)).natAbs.gcd n = diagonalGCD n j := by
  simp [value_neg_one,diagonalGCD,Int.natAbs_mul,Int.natAbs_pow]

private theorem diagonal_hit {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (start : p≤2*j) (bottom : j<p) (top : 2*j<q) :
    diagonalGCD (p*q) j = p :=
  NormBatchGCD.one_batch hq (hp.dvd_choose bottom (by omega) start)
    (ShortPascalRow.prime_above_row hq top (by omega))

private theorem diagonal_miss {p q j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (miss : ¬p ∣ (2*j).choose j) (top : 2*j<q) : diagonalGCD (p*q) j = 1 :=
  (Nat.coprime_mul_iff_right.mpr
    ⟨(hp.coprime_iff_not_dvd.mpr miss).symm,
      (hq.coprime_iff_not_dvd.mpr (ShortPascalRow.prime_above_row hq top (by omega))).symm⟩).gcd_eq_one

/-- All earlier anchors have gcd one. This threshold needs no ratio assumption. -/
theorem first_diagonal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (lt : p<q) :
    diagonalGCD (p*q) ((p+1)/2) = p ∧
      ∀ j < (p+1)/2, diagonalGCD (p*q) j = 1 := by
  obtain ⟨a,pa⟩ := po
  obtain ⟨b,qb⟩ := qo
  have := hp.one_lt
  constructor
  · apply diagonal_hit hp hq <;> omega
  · intro j early
    exact diagonal_miss hp hq
      (ShortPascalRow.prime_above_row hp (by omega) (by omega)) (by omega)

/-- Exact end of the range where both denominator factorials stop before p. -/
theorem root_index_lt {p q : ℕ} (pos : 0<p) :
    rootIndex (p*q)<p ↔ q+4≤4*p := by
  cases p with
  | zero => omega
  | succ a =>
    rw [show rootIndex ((a+1)*q)<a+1 ↔ ((a+1)*q).sqrt<2*a+1 by unfold rootIndex; omega,
      Nat.sqrt_lt]
    constructor
    · intro bound
      by_contra! large
      have h := Nat.mul_le_mul_left (a+1) (show 4*a+1≤q by omega)
      nlinarith only [bound,h,Nat.zero_le a]
    · intro bound
      have h := Nat.mul_le_mul_left (a+1) (show q≤4*a by omega)
      nlinarith only [h]

private theorem rounded_row {p q : ℕ} (hq : q.Prime) (qo : Odd q) (lt : p<q) :
    p≤2*rootIndex (p*q) ∧ 2*rootIndex (p*q)<q := by
  have low : p≤(p*q).sqrt := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  have high : (p*q).sqrt<q := Nat.sqrt_lt.mpr (Nat.mul_lt_mul_of_pos_right lt hq.pos)
  obtain ⟨b,hb⟩ := qo
  unfold rootIndex
  omega

/-- The diagonal at the even row obtained by rounding the integer square root up. -/
theorem root_diagonal {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qo : Odd q) (lt : p<q) (band : q+4≤4*p) :
    diagonalGCD (p*q) (rootIndex (p*q)) = p := by
  obtain ⟨low,high⟩ := rounded_row hq qo lt
  exact diagonal_hit hp hq low ((root_index_lt hp.pos).mpr band) high

/-- Direct statement for the shorter actual nodal reading. -/
theorem root_anchor {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qo : Odd q) (lt : p<q) (band : q<2*p) :
    (value (model ℤ) (rootIndex (p*q)) (-1)).natAbs.gcd (p*q) = p := by
  rw [diagonal_value]
  apply root_diagonal hp hq qo lt
  have := hp.two_le
  omega

/-- At the next odd endpoint the selected column equals p. Lucas gives
the residue 2 modulo p and the larger prime still misses the whole row. -/
theorem root_endpoint {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (qo : Odd q) (lt : p<q) (edge : q+3=4*p) :
    rootIndex (p*q)=p ∧ diagonalGCD (p*q) (rootIndex (p*q))=1 := by
  have high : (p*q).sqrt<2*p := Nat.sqrt_lt.mpr (by
    have h := Nat.mul_lt_mul_of_pos_left (show q<4*p by omega) hp.pos
    nlinarith only [h])
  have lower := (root_index_lt (p:=p) (q:=q) hp.pos).not.mpr (by omega)
  have index : rootIndex (p*q)=p := by unfold rootIndex at *; omega
  have top := (rounded_row hq qo lt).2
  rw [index] at top
  refine ⟨index,?_⟩
  rw [index]
  apply diagonal_miss hp hq _ top
  letI : Fact p.Prime := ⟨hp⟩
  have modtwo : (2*p).choose p ≡ 2 [MOD p] := by
    simpa [hp.pos, hp.ne_zero] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*p) (k:=p))
  rw [modtwo.dvd_iff (dvd_refl p)]
  obtain ⟨a,pa⟩ := po
  have := hp.two_le
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

/-- The extra diagonal updates beyond the first hit are priced directly by
the distance between the square root and the smaller prime. -/
theorem overhead {p q : ℕ} (po : Odd p) (lt : p<q) :
    rootIndex (p*q)-(p+1)/2 = ((p*q).sqrt-p)/2 := by
  have := Nat.le_sqrt.mpr (Nat.mul_le_mul_left p lt.le)
  obtain ⟨a,pa⟩ := po
  unfold rootIndex
  omega

/-- Under 2:1 balance, literal diagonal steps stay within a factor √2 of
the unknown first successful diagonal. Both counts are integer indices. -/
theorem balanced_overhead {p q : ℕ} (po : Odd p) (band : q<2*p) :
    (rootIndex (p*q))^2 < 2*((p+1)/2)^2 := by
  obtain ⟨a,pa⟩ := po
  have pos : 0<p := by omega
  have big := Nat.mul_lt_mul_of_pos_left band pos
  have sq := Nat.sqrt_le (p*q)
  have short : (p*q).sqrt<2*p := Nat.sqrt_lt.mpr (by nlinarith only [big,Nat.zero_le (p*p)])
  have ceil : 2*rootIndex (p*q)≤(p*q).sqrt+1 := by unfold rootIndex; omega
  have twice : 2*((p+1)/2)=p+1 := by omega
  have rounded : (2*rootIndex (p*q))^2 < 2*(2*((p+1)/2))^2 := by
    rw [twice]
    nlinarith only [Nat.pow_le_pow_left ceil 2,sq,big,short]
  nlinarith only [rounded]

end PrimeFactors.CubicHasseNodalAnchor
