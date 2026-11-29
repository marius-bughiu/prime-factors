import PrimeFactors.DyadicDifferencePrecision

/-! # Signed-sum precision before a second unequal digit appears

The window contains positions 0 through h−1. Its observed XOR is either zero
or a single power of two. The public product is needed only at the promised
output precision. -/

namespace PrimeFactors.IncompleteDyadicPrecision

open Finset DyadicPrefixSignedSum DyadicDifferencePrecision
open private PrimeFactors.DyadicDifferencePrecision.bit PrimeFactors.DyadicDifferencePrecision.low_diff
  PrimeFactors.DyadicDifferencePrecision.sign_of_xor PrimeFactors.DyadicDifferencePrecision.lifted_square
  PrimeFactors.DyadicDifferencePrecision.oriented_root PrimeFactors.DyadicDifferencePrecision.oriented_two
  from PrimeFactors.DyadicDifferencePrecision
open private PrimeFactors.DyadicPrefixSignedSum.common_three from PrimeFactors.DyadicPrefixSignedSum

/-- Recognize a proposed small XOR word solely from the supplied prefixes and the product. -/
theorem window_iff {p q h x : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (one : (p*q)%8=1) (small : x<2^h) (low : x%8=0) :
    (p ^^^ q)%2^h=x ↔ ∀ j, 3≤j → j<h →
      (reading (p*q) j ≠ digit (p*q) j ↔ x.testBit j=true) := by
  constructor
  · intro eq j jl jh
    have bits := congrArg (fun n : ℕ => n.testBit j) eq
    simp only [Nat.testBit_mod_two_pow,decide_eq_true jh,Bool.true_and] at bits
    rw [←xor_digit pp qp ne (by omega),bits]
  · intro data
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases jh : j<h
    · rw [Nat.testBit_mod_two_pow,decide_eq_true jh,Bool.true_and]
      by_cases jl : 3≤j
      · exact Bool.eq_iff_iff.mpr ((xor_digit pp qp ne (by omega)).trans (data j jl jh))
      · have j3 : j<3 := by omega
        have px := congrArg (fun n : ℕ => n.testBit j) (PrimeFactors.DyadicPrefixSignedSum.common_three p q one)
        have xx := congrArg (fun n : ℕ => n.testBit j) low
        change (p%2^3).testBit j = (q%2^3).testBit j at px
        change (x%2^3).testBit j = (0:ℕ).testBit j at xx
        simp only [Nat.testBit_mod_two_pow,decide_eq_true j3,Bool.true_and,Nat.zero_testBit] at px xx
        simp [Nat.testBit_xor,px,xx]
    · have xb : x<2^j := small.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      simp [Nat.testBit_mod_two_pow,jh,Nat.testBit_lt_two_pow xb]

/-- With equal low words the difference is divisible by 2^h and its square by 2^(2h). -/
theorem zero_gap {p q h : ℕ} (seen : (p ^^^ q)%2^h=0) :
    ((p:ℤ)-q)^2 ≡ 0 [ZMOD (2:ℤ)^(2*h)] := by
  rw [Nat.xor_mod_two_pow,Nat.xor_eq_zero] at seen
  have eq : (q:ℤ) ≡ p [ZMOD (2:ℤ)^h] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr (show q ≡ p [MOD 2^h] from seen.symm)
  obtain ⟨u,hu⟩ := eq.dvd
  rw [Int.modEq_iff_dvd,hu,two_mul,pow_add]
  exact ⟨-u^2,by ring⟩

/-- A sole unequal bit below the cutoff leaves two signs for the truncated difference. -/
theorem single_difference {p q a h : ℕ} (lt : a<h) (seen : (p ^^^ q)%2^h=2^a) :
    (p:ℤ)-q ≡ (2:ℤ)^a [ZMOD (2:ℤ)^h] ∨ (p:ℤ)-q ≡ -(2:ℤ)^a [ZMOD (2:ℤ)^h] := by
  let f := fun j => (2:ℤ)^j*(PrimeFactors.DyadicDifferencePrecision.bit p j-
    PrimeFactors.DyadicDifferencePrecision.bit q j)
  have pattern (j : ℕ) (jh : j<h) : (p ^^^ q).testBit j = decide (a=j) := by
    have h' := congrArg (fun n : ℕ => n.testBit j) seen
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true jh,Bool.true_and,Nat.testBit_two_pow] using h'
  have restrict : ∑ j ∈ range h, f j = f a := by
    have sub : ({a} : Finset ℕ) ⊆ range h := singleton_subset_iff.mpr (mem_range.mpr lt)
    rw [←sum_subset sub, sum_singleton]
    intro j inside outside
    have ne : a≠j := by simpa [eq_comm] using outside
    have bits := pattern j (mem_range.mp inside)
    rw [Nat.testBit_xor] at bits
    cases hp : p.testBit j <;> cases hq : q.testBit j <;>
      simp [f,PrimeFactors.DyadicDifferencePrecision.bit,hp,hq,ne] at *
  have gap := PrimeFactors.DyadicDifferencePrecision.low_diff p q h
  change (p:ℤ)-q ≡ ∑ j ∈ range h, f j [ZMOD (2:ℤ)^h] at gap
  rw [restrict] at gap
  have sign := PrimeFactors.DyadicDifferencePrecision.sign_of_xor (p:=p) (q:=q) (i:=a)
    (by simpa using pattern a lt)
  rcases sign with pos|neg
  · exact Or.inl (by simpa only [f,pos,mul_one] using gap)
  · exact Or.inr (by simpa [f,neg] using gap)

private theorem odd_gain {x A : ℤ} (h : x ≡ A [ZMOD 2*A] ∨ x ≡ -A [ZMOD 2*A]) :
    x^2 ≡ A^2 [ZMOD 8*A^2] := by
  have opp : -A ≡ A [ZMOD 2*A] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
  obtain ⟨k,hk⟩ := Int.modEq_iff_add_fac.mp (h.elim id (fun neg => neg.trans opp)).symm
  obtain ⟨t,ht⟩ := k.even_mul_succ_self.two_dvd
  rw [Int.modEq_iff_dvd,hk]
  refine ⟨-t,?_⟩
  linear_combination -4*A^2*ht

/-- A lone mismatch gains a bit from the odd-square congruence at the end of a window. -/
def width (a h : ℕ) := max (2*a+1) (a+h-1)

theorem single_gap {p q a h : ℕ} (lt : a<h) (seen : (p ^^^ q)%2^h=2^a) :
    ((p:ℤ)-q)^2 ≡ (2:ℤ)^(2*a) [ZMOD (2:ℤ)^(width a h+2)] := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show a+1≤h by omega)
  have gap := single_difference lt seen
  let A := (2:ℤ)^a
  let B := (2:ℤ)^(a+d)
  have room : (2:ℤ)^h=2*B := by rw [show h=(a+d)+1 by omega,pow_succ]; dsimp [B]; ring
  have div : A ∣ B := pow_dvd_pow 2 (by omega : a≤a+d)
  have low : 2*A ∣ (2:ℤ)^h := by
    have pow := pow_dvd_pow (2:ℤ) (show a+1≤h by omega)
    simpa only [pow_succ,mul_comm ((2:ℤ)^a) 2,A] using pow
  have oddSq : ((p:ℤ)-q)^2 ≡ A^2 [ZMOD 8*A^2] :=
    odd_gain (gap.elim (fun e=>Or.inl (e.of_dvd low)) (fun e=>Or.inr (e.of_dvd low)))
  rw [room] at gap
  have farSq : ((p:ℤ)-q)^2 ≡ A^2 [ZMOD 4*A*B] := by
    rcases gap with pos|neg
    · exact PrimeFactors.DyadicDifferencePrecision.lifted_square (dvd_refl A) div pos
    · simpa only [neg_sq] using
        PrimeFactors.DyadicDifferencePrecision.lifted_square (dvd_neg.mpr (dvd_refl A)) div neg
  have square : (2:ℤ)^(2*a)=A^2 := by dsimp [A]; rw [two_mul,pow_add,pow_two]
  rw [square]
  by_cases close : a+h-1≤2*a+1
  · have exp : width a h+2=2*a+3 := by simp [width,max_eq_left close]
    rw [exp,pow_add,square]
    convert oddSq using 1
    ring
  · have exp : width a h+2=a+(a+d)+2 := by dsimp [width]; rw [max_eq_right (by omega)]; omega
    rw [exp,pow_add,pow_add]
    convert farSq using 1
    dsimp only [A,B]
    ring

private theorem from_gap {p q w : ℕ} {N c s : ℤ} (one : (p*q)%8=1) (sgn : s%8=2)
    (product : (p:ℤ)*q ≡ N [ZMOD (2:ℤ)^w]) (gap : ((p:ℤ)-q)^2 ≡ c [ZMOD (2:ℤ)^(w+2)]) :
    s^2 ≡ 4*N+c [ZMOD (2:ℤ)^(w+2)] ↔ s ≡ orient ((p:ℤ)+q) [ZMOD (2:ℤ)^w] := by
  have prod : 4*((p:ℤ)*q) ≡ 4*N [ZMOD (2:ℤ)^(w+2)] := by
    simpa only [pow_add,show (2:ℤ)^2=4 by decide,mul_comm ((2:ℤ)^w) 4] using product.mul_left' (c:=4)
  let z := orient ((p:ℤ)+q)
  have ztwo : z%8=2 := PrimeFactors.DyadicDifferencePrecision.oriented_two one
  have sz : z^2 ≡ 4*N+c [ZMOD (2:ℤ)^(w+2)] := by
    convert prod.add gap using 1
    dsimp [z,orient]
    split <;> ring
  refine ⟨fun eq => PrimeFactors.DyadicDifferencePrecision.oriented_root sgn ztwo (eq.trans sz.symm),?_⟩
  intro eq
  apply Int.ModEq.trans _ sz
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp eq.symm
  obtain ⟨v,hv⟩ := (show 4 ∣ s+z by omega)
  rw [Int.modEq_iff_dvd,pow_add]
  exact ⟨-t*v,by calc
    z^2-s^2 = -(s-z)*(s+z) := by ring
    _ = _ := by rw [hv,ht]; ring⟩

/-- With zero observed XOR bits the public product modulo 2^(2h−2) suffices. -/
theorem zero_oriented {p q h : ℕ} {N s : ℤ} (pos : 3≤h) (one : (p*q)%8=1)
    (seen : (p ^^^ q)%2^h=0) (product : (p:ℤ)*q ≡ N [ZMOD (2:ℤ)^(2*h-2)]) (sgn : s%8=2) :
    s^2 ≡ 4*N [ZMOD (2:ℤ)^(2*h)] ↔ s ≡ orient ((p:ℤ)+q) [ZMOD (2:ℤ)^(2*h-2)] := by
  have e : 2*h-2+2=2*h := by omega
  simpa only [add_zero,e] using from_gap (c:=0) one sgn product (by simpa only [e] using zero_gap seen)

/-- A single observed XOR bit yields the larger of the two precision bounds. -/
theorem single_oriented {p q a h : ℕ} {N s : ℤ} (lt : a<h) (one : (p*q)%8=1)
    (seen : (p ^^^ q)%2^h=2^a) (product : (p:ℤ)*q ≡ N [ZMOD (2:ℤ)^(width a h)]) (sgn : s%8=2) :
    s^2 ≡ 4*N+2^(2*a) [ZMOD (2:ℤ)^(width a h+2)] ↔ s ≡ orient ((p:ℤ)+q) [ZMOD (2:ℤ)^(width a h)] :=
  from_gap one sgn product (single_gap lt seen)

/-- The fourth factor digit in 1385 is the only unequal digit below 8;
extending the window from 4 to 5 upgrades the guarantee from six bits to nine. -/
theorem window_example :
    (5 ^^^ 277)%2^4=0 ∧ (5 ^^^ 277)%2^8=2^4 ∧
    [2*4-2,width 4 5,width 4 6,width 4 7,width 4 8]=[6,9,9,10,11] ∧
    (reading 1385 3,reading 1385 4,reading 1385 5,reading 1385 6,reading 1385 7) =
      (1,1,1,1,0) := by
  have bitEq (j : ℕ) (hj : 0<j) := reading_eq (p:=5) (q:=277) (by norm_num) (by norm_num)
    (by decide) hj
  change _ ∧ _ ∧ _ ∧ (reading (5*277) 3,reading (5*277) 4,reading (5*277) 5,
    reading (5*277) 6,reading (5*277) 7) = _
  rw [bitEq 3 (by decide),bitEq 4 (by decide),bitEq 5 (by decide),bitEq 6 (by decide),bitEq 7 (by decide)]
  decide +kernel

end PrimeFactors.IncompleteDyadicPrecision
