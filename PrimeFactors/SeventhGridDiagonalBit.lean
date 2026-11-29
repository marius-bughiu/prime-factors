import PrimeFactors.PrimeProductGridDigits
import PrimeFactors.HigherGridParityResidues
import PrimeFactors.PrimeGridSignatureClasses

/-! # One higher-precision Newton bit splits the equal-ending class

The seventh-degree signed Newton polynomial needs 35-bit input readings.
Its plus-grid parity distinguishes the two diagonal pairs up to simultaneous
negation, for each permitted product remainder modulo 64. -/

namespace PrimeFactors.SeventhGridDiagonalBit

open Finset HigherGridParityResidues PrimeGridSignatureClasses QuadraticMomentPolynomial
open NegativeEightTamePair EvenMomentFactorialBounds PeriodicMomentCongruence

noncomputable section

/-- The degree-seven Newton reading on the sum of the native characters. -/
noncomputable def reading (N : ℕ) := shifted (grid 1 16 7) (values 4 N c4 + values 8 N c8) 0

/-- The reported bit is at position 34 (counting from zero). -/
theorem native_bit {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : p*q%8=1) :
    reading (p*q) - (2:ℚ)^34*(code 1 7 p q:ℚ) ∈ multiples 35 := by
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare (p*q) := by
    rintro ⟨a,eq⟩
    have unit := sf a (eq ▸ dvd_refl _)
    have au := Nat.isUnit_iff.mp unit
    have large := pp.one_lt.trans_le (Nat.le_mul_of_pos_right p qp.pos)
    simp [au] at eq
    omega
  have odd : Odd (p*q) := Nat.odd_iff.mpr (by omega)
  have po := (Nat.odd_mul.mp odd).1
  have qo := (Nat.odd_mul.mp odd).2
  have e : bits 4 7=32 := by
    simp only [bits,DifferenceLane.factorial_bits]
    norm_num [Nat.digits_of_two_le_of_pos]
  have floor := PrimeProductGridDigits.native_row_digit pp qp ne one ns 7 true
  have small := floorSum_eq_code po qo 1 7 (Or.inl rfl) (by decide)
  simp only [if_true,e] at floor small
  change reading (p*q) - 2^34*(floorSum 1 7 (2^35) p q:ℚ) ∈ multiples 35 at floor
  let F:=floorSum 1 7 (2^35) p q
  let c:=code 1 7 p q
  have h : F%2=c := small
  have lift : (F:ℚ)=(c:ℚ)+2*(F/2:ℕ) := by
    exact_mod_cast (h ▸ (Nat.mod_add_div F 2).symm : F=c+2*(F/2))
  have divis : (2:ℤ)^35∣(2:ℤ)^35*(F/2:ℕ) := dvd_mul_right _ _
  change reading (p*q) - 2^34*(F:ℚ) ∈ _ at floor
  change reading (p*q) - 2^34*(c:ℚ) ∈ _
  have eq : reading (p*q)-2^34*(c:ℚ) =
      reading (p*q)-2^34*(F:ℚ)+((2:ℤ)^35*(F/2:ℕ):ℤ) := by
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]
    linear_combination (2:ℚ)^34*lift
  rw [eq]
  exact (multiples 35).add_mem floor (of_dvd divis)

private noncomputable def table : Fin 8 → ℕ :=
  ![2122317438,643025508,455709912,355839144,313945416,648820068,2014316574,1080034818]

/-- Bit for the chosen unit residue in a fixed public product class. -/
noncomputable def bit (n : Fin 8) (i : Fin 32) := (table n/2^i.val)%2

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private theorem table_agrees : ∀ (n : Fin 8) (i : Fin 32),
    code 1 7 (representative i) (partner n i)=bit n i := by decide +kernel

/-- Canonical class under factor exchange and simultaneous negation. -/
noncomputable def refined (n : Fin 8) (i : Fin 32) : ℕ :=
  let p:=representative i; let q:=partner n i
  min (min p q) (min (64-p) (64-q))

/-- Every old off-diagonal class stays intact, and the four equal pairs
divide into two classes of size two. -/
theorem classification : ∀ (n : Fin 8) (i j : Fin 32),
    orbit n i=orbit n j ∧ bit n i=bit n j ↔ refined n i=refined n j := by decide +kernel

theorem orbit_pair (n : Fin 8) (i j : Fin 32) :
    let p:=representative i; let q:=partner n i; let x:=representative j; let y:=partner n j
    refined n i=refined n j ↔
      (p=x ∧ q=y) ∨ (p=y ∧ q=x) ∨ (p+x=64 ∧ q+y=64) ∨ (p+y=64 ∧ q+x=64) := by
  revert n i j
  decide +kernel

theorem nine_classes : ∀ n : Fin 8, (Finset.univ.image (refined n)).card=9 := by decide +kernel

/-- A representative of the two remaining simultaneous signs when the
old observations have selected the diagonal. -/
noncomputable def anchor (n : Fin 8) (b : ℕ) : ℕ :=
  let pair : Fin 8 → ℕ × ℕ := ![(1,31),(3,29),(23,9),(5,27),(15,17),(19,13),(25,7),(11,21)]
  if b=0 then (pair n).1 else (pair n).2

private theorem diagonal_anchors : ∀ (n : Fin 8) (i : Fin 32), representative i=partner n i →
    representative i=anchor n (bit n i) ∨ representative i+anchor n (bit n i)=64 := by decide +kernel

private theorem unit_anchor : ∀ (n : Fin 8) (i : Fin 32),
    let a:=anchor n (bit n i)
    Nat.gcdA a 4096*(a:ℤ)≡1 [ZMOD 4096] := by
  intro n i
  let a:=anchor n (bit n i)
  have table_coprime : ∀ (n : Fin 8) (i : Fin 32),
      (anchor n (bit n i)).Coprime 4096 := by decide +kernel
  have bez := Nat.gcd_eq_gcd_ab a 4096
  rw [show a.gcd 4096=1 from table_coprime n i] at bez
  rw [Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB a 4096,?_⟩
  change 1-Nat.gcdA a 4096*(a:ℤ)=4096*Nat.gcdB a 4096
  push_cast at bez
  linarith only [bez]

private theorem lift_sum {p q a u : ℤ} (hp : p≡a [ZMOD 64]) (hq : q≡a [ZMOD 64])
    (inv : u*a≡1 [ZMOD 4096]) : p+q≡u*(a^2+p*q) [ZMOD 4096] := by
  have both := mul_dvd_mul hp.symm.dvd hq.symm.dvd
  have e : a*(p+q)≡a^2+p*q [ZMOD 4096] := by
    rw [Int.modEq_iff_dvd]
    convert both using 1
    ring
  have lifted := e.mul_left u
  rw [←mul_assoc] at lifted
  simpa using (inv.mul_right (p+q)).symm.trans lifted

/-- The measured diagonal bit gives two opposite sum candidates modulo
4096 from the public product and the indicated representative. -/
theorem diagonal_sum {p q : ℕ} (n : Fin 8) (i : Fin 32)
    (p0 : representative i=p%64) (q0 : partner n i=q%64) (diagonal : representative i=partner n i) :
    let a:=anchor n (bit n i)
    let R:=Nat.gcdA a 4096*((a:ℤ)^2+(p:ℤ)*q)
    (p:ℤ)+q≡R [ZMOD 4096] ∨ (p:ℤ)+q≡-R [ZMOD 4096] := by
  let a:=anchor n (bit n i)
  let u:=Nat.gcdA a 4096
  have inv : u*(a:ℤ) ≡ 1 [ZMOD 4096] := unit_anchor n i
  have pz : (p:ℤ)≡(representative i:ℤ) [ZMOD 64] :=
    Int.natCast_modEq_iff.mpr (p0 ▸ (Nat.mod_modEq _ _).symm)
  have qz : (q:ℤ)≡(representative i:ℤ) [ZMOD 64] :=
    Int.natCast_modEq_iff.mpr (diagonal ▸ q0 ▸ (Nat.mod_modEq _ _).symm)
  rcases diagonal_anchors n i diagonal with good|other
  · left
    rw [good] at pz qz
    exact lift_sum pz qz inv
  · right
    have sum : (representative i:ℤ)+a=64 := by exact_mod_cast other
    have rev : (representative i:ℤ)≡-(a:ℤ) [ZMOD 64] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-1,by linarith only [sum]⟩
    have negUnit : (-u)*(-(a:ℤ))≡1 [ZMOD 4096] := by simpa using inv
    simpa only [neg_sq,neg_mul] using lift_sum (pz.trans rev) (qz.trans rev) negUnit

theorem actual_bit {p q : ℕ} (n : Fin 8) (i : Fin 32)
    (p0 : representative i=p%64) (q0 : partner n i=q%64) :
    code 1 7 p q=bit n i := by
  rw [←table_agrees n i,p0,q0]
  simp [code,width,Nat.mod_mod]

end
end PrimeFactors.SeventhGridDiagonalBit
