import PrimeFactors.PrimeGridSignatureClasses
import PrimeFactors.PrimeProductGridDigits
import PrimeFactors.HigherGridParityResidues
import PrimeFactors.QuadraticMomentGridRecurrence

/-! # Six signed quadratic readings constrain the prime sum modulo 512

Only the lowest 26 bits at six orders are required. The theorem accepts
integer representatives of these six measurements and returns two
opposite candidate residues for the sum. -/

namespace PrimeFactors.SixReadingsPrimeSum

open Finset PrimeGridSignatureClasses HigherGridParityResidues PrimeGridWordPacking
open PairedGridEncoding EvenMomentFactorialBounds QuadraticMomentPolynomial
open NegativeEightTamePair PeriodicMomentCongruence
open private PrimeFactors.PairedGridEncoding.row_near from PrimeFactors.PairedGridEncoding
open private PrimeFactors.PrimeProductGridDigits.encoded_row PrimeFactors.PrimeProductGridDigits.signed
  PrimeFactors.PrimeProductGridDigits.offset PrimeFactors.PrimeProductGridDigits.digitWord from
  PrimeFactors.PrimeProductGridDigits

/-- Integer polynomial numerator at degree r. Only samples zero through r occur. -/
noncomputable def numerator (samples : ℕ → ℤ) (r : Fin 6) : ℤ :=
  let P:=grid 1 16 r
  ∑ i∈P.support, P.coeff i*samples i

noncomputable def measuredBit (samples : ℕ → ℤ) (r : Fin 6) : ℕ :=
  ((numerator samples r / (2:ℤ)^(bits 4 r.val+2))%2).toNat

/-- The public remainder selects which of the three parity tests to use. -/
noncomputable def bucket (N : ℕ) : Fin 8 := ⟨N%64/8,by have := Nat.mod_lt N (by decide : 0<64); omega⟩

private theorem degree_precision (r : Fin 6) : bits 4 r.val+3≤26 := by
  simp only [bits,DifferenceLane.factorial_bits]
  fin_cases r <;> norm_num [Nat.digits_of_two_le_of_pos]

/-- Six 26-bit signed sums reproduce the actual six leading plus-grid digits. -/
theorem faithful {F G : ℕ → ℚ} {w : Word} (hw : Represents w F G) (samples : ℕ → ℤ)
    (accurate : ∀ t<6, F t+G t-(samples t:ℚ)∈multiples 26) (r : Fin 6) :
    measuredBit samples r=(w.1 (r.castLE (by decide))).val%2 := by
  let j : Fin 7:=r.castLE (by decide)
  let e:=bits 4 r.val
  let d:=((w.1 j).val:ℤ)
  have enc := PrimeFactors.PrimeProductGridDigits.encoded_row hw j true
  change row 1 (F+G) r.val-2^(e+2)*(d:ℚ)∈multiples 32 at enc
  have near := PrimeFactors.PairedGridEncoding.row_near (X:=F+G) (Y:=fun t => (samples t:ℚ)) 1
    (fun i (small : i≤r.val) => accurate i (small.trans_lt r.isLt))
  have cast_row : row 1 (fun t => (samples t:ℚ)) r.val=(numerator samples r:ℚ) := by
    simp only [row,shifted,numerator,Finset.sum_congr,Int.cast_sum,Int.cast_mul,Nat.zero_add]
  rw [cast_row] at near
  have le : e+3≤26 := degree_precision r
  have m := (multiples (e+3)).sub_mem (lower (by omega : e+3≤32) enc) (lower le near)
  have mem : (((numerator samples r-2^(e+2)*d:ℤ):ℚ))∈multiples (e+3) := by
    convert m using 1
    push_cast
    ring
  have div : (2:ℤ)^(e+3)∣numerator samples r-2^(e+2)*d := by
    have z := (NegativeEightSquareReading.delta_int (a:=numerator samples r-2^(e+2)*d) (b:=0)).mp
      (by simpa [multiples] using mem)
    simpa using z
  obtain ⟨z,hz⟩ := div
  have eq : numerator samples r=(2:ℤ)^(e+2)*(d+2*z) := by
    rw [show e+3=(e+2)+1 by rfl,pow_succ] at hz
    linear_combination hz
  unfold measuredBit
  change ((numerator samples r/(2:ℤ)^(e+2))%2).toNat=_
  rw [eq,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^(e+2)≠0)]
  dsimp [d,j]
  omega

private theorem nonsquare {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) : ¬IsSquare (p*q) := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  rintro ⟨x,eq⟩
  have unit := Nat.isUnit_iff.mp (sf x (eq ▸ dvd_refl _))
  have bound := Nat.le_mul_of_pos_right p qp.pos
  rw [unit] at eq
  have := pp.one_lt
  omega

/-- At any genuine prime product, the word's least significant coordinate
bits are a specific public-table entry once its residue class is supplied. -/
theorem word_pattern {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1)
    (n : Fin 8) (i : Fin 32) (hp : representative i=p%64) (hq : partner n i=q%64)
    {w : Word} (hw : Represents w (values 4 (p*q) c4) (values 8 (p*q) c8)) :
    pattern (le_refl 7) w=unpack (menu n (residueLabel n i)) ∧
    fromSix n (fun r => (w.1 (r.castLE (by decide))).val%2)=residueLabel n i := by
  have small (a : ℕ) (r : Fin 7) : code a r p q=code a r (representative i) (partner n i) := by
    rw [hp,hq]
    exact partial_dependence a r
  have both (r : Fin 7) := PrimeProductGridDigits.word_digits pp qp ne one hw r
  have eqs (r : Fin 7) :
      (w.1 r).val%2=code 1 r (representative i) (partner n i) ∧
      (w.2 r).val%2=code 9 r (representative i) (partner n i) :=
    ⟨((both r).1.trans (floorSum_eq_code po qo _ _ (Or.inl rfl) (by omega : r.val<8))).trans (small _ r),
     ((both r).2.trans (floorSum_eq_code po qo _ _ (Or.inr rfl) (by omega : r.val<8))).trans (small _ r)⟩
  constructor
  · apply Prod.ext
    · funext r
      apply Fin.ext
      exact (eqs r).1.trans (residue_bits n i r).1
    · funext r
      apply Fin.ext
      exact (eqs r).2.trans (residue_bits n i r).2
  · rw [←plus_selects]
    apply congrArg (fromSix n)
    funext r
    exact (eqs (r.castLE (by decide))).1

/-- The six measured signed residues suffice for the candidate prime sums
and for the fourteen-bit pattern of the 32-bit representation. -/
theorem recover {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) (samples : ℕ → ℤ)
    (accurate : ∀ t<6,values 4 (p*q) c4 t+values 8 (p*q) c8 t-(samples t:ℚ)∈multiples 26) :
    let N:=p*q
    let n:=bucket N
    let k:=fromSix n (measuredBit samples)
    let a:=anchor n k
    let R:=a^127*(a^2+N)
    ((p+q≡R [MOD 512]) ∨ (p+q+R≡0 [MOD 512])) ∧
    ∃ w : Word, Represents w (values 4 N c4) (values 8 N c8) ∧
      pattern (le_refl 7) w=unpack (menu n k) := by
  obtain ⟨n,i,hn,hp,hq⟩ := index po one
  have hn' : n=bucket (p*q) := by apply Fin.ext; dsimp [bucket]; omega
  subst n
  let n:=bucket (p*q)
  obtain ⟨w,hw⟩ := QuadraticMomentGridRecurrence.encode_235 one (nonsquare pp qp ne)
  obtain ⟨packed,key⟩ := word_pattern pp qp ne po qo one n i hp hq hw
  have same : fromSix n (measuredBit samples)=residueLabel n i := by
    rw [←key]
    exact congrArg (fromSix n) (funext (faithful hw samples accurate))
  dsimp only
  change (_ ∨ _) ∧ ∃ w, Represents w _ _ ∧ pattern _ w=unpack (menu n (fromSix n (measuredBit samples)))
  rw [same]
  exact ⟨sum_candidates n i hp hq,w,hw,packed⟩

end PrimeFactors.SixReadingsPrimeSum
