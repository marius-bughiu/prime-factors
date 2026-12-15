import PrimeFactors.ReciprocalAdaptiveCharacter
import PrimeFactors.SquareClassProjection
import PrimeFactors.HalfPeriodWindow

/-! A positive square witness at D = r*h with both components 3 modulo 4
matches two local signs. One tag on h chooses a whole row of sums at r. -/
namespace PrimeFactors.PositiveNormRows

open Finset ReciprocalSumCharacter ReciprocalDivisorSums ReciprocalTraceHalving
  ReciprocalAdaptiveCharacter TraceFoldedRight
open scoped Classical

variable {r h : ℕ} [NeZero r] [NeZero h]

/-- Orient the cofactor reading using only indices 1 through floor(h/2).
On zero the function is unused. -/
def read (e s : ZMod h) : ℤ :=
  if s.val ≤ h/2 then tag e s else -tag e (-s)

theorem read_index {s : ZMod h} (nz : s ≠ 0) :
    let j := if s.val ≤ h/2 then s else -s
    1 ≤ j.val ∧ j.val ≤ h/2 := by
  letI : NeZero s := ⟨nz⟩
  have pos := (ZMod.val_ne_zero s).mpr nz
  have lim := s.val_lt
  dsimp only
  split
  · omega
  · rw [ZMod.val_neg_of_ne_zero]; omega

theorem read_trace (hh : h%4 = 3) (n : (ZMod h)ˣ) (e : ZMod h)
    (sq : e^2 = (n : ZMod h)) (x : (ZMod h)ˣ) :
    trace n x ≠ 0 ∧ read e (trace n x) = sign (x : ZMod h) := by
  have odd : Odd h := Nat.odd_iff.mpr (by omega)
  have plus := tag_trace odd n e sq x
  have minus := tag_trace odd n e sq (-x)
  rw [neg_local_sum, Units.val_neg, sign_neg hh] at minus
  constructor
  · intro zero
    rw [zero,neg_zero] at minus
    rw [zero] at plus
    rcases ReciprocalDivisorClasses.unit_sign x with u|u <;> omega
  · unfold read
    split
    · exact plus
    · rw [minus, neg_neg]

/-- A single short table, with the small coordinate negated when needed.
The cofactor coordinate stays fixed. -/
def orient (e : ZMod h) (z : ZMod r × ZMod h) : ZMod r × ZMod h :=
  (if read e z.2 = 1 then z.1 else -z.1, z.2)

omit [NeZero r] [NeZero h] in
private theorem involution (e : ZMod h) : Function.Involutive (orient (r:=r) e) := by
  intro z
  simp only [orient]
  by_cases cond : read e z.2 = 1 <;> simp [cond]

/-- B can be all nonzero cofactor residues, or a more selective sieve. -/
noncomputable def rows (cop : r.Coprime h) (n : (ZMod r)ˣ) (e : ZMod h)
    (B : Finset (ZMod h)) : Finset (ZMod (r*h)) :=
  ((sums n) ×ˢ B).image fun t => (ZMod.chineseRemainder cop).symm (orient e t)

omit [NeZero h] in
theorem row_count (cop : r.Coprime h) (n : (ZMod r)ˣ) (e : ZMod h)
    (B : Finset (ZMod h)) :
    (rows cop n e B).card = (sums n).card * B.card := by
  rw [rows,card_image_of_injective,card_product]
  exact (ZMod.chineseRemainder cop).symm.injective.comp (involution e).injective

theorem local_count [Fact r.Prime] (hr : r%4=3) (n : (ZMod r)ˣ)
    (sq : IsSquare (n : ZMod r)) : (sums n).card = (r+1)/4 := by
  have odd : Odd r := Nat.odd_iff.mpr (by omega)
  have two : IsUnit (2 : ZMod r) := (ZMod.isUnit_iff_coprime 2 r).mpr odd.coprime_two_left
  have eq : ordinary n = factorSumResidues r n := by
    ext s
    rw [mem_factorSumResidues_iff _ n.ne_zero, admissibleSum_iff_isSquare_of_two_unit two]
    simp [ordinary]
  have count := exact_half hr n sq
  rw [eq,card_factorSumResidues_of_square r (by omega) _ n.ne_zero sq] at count
  omega

theorem fast_count [Fact r.Prime] (cop : r.Coprime h) (hr : r%4=3)
    (n : (ZMod r)ˣ) (sq : IsSquare (n : ZMod r)) (e : ZMod h) :
    (rows cop n e (univ.erase 0)).card = ((r+1)/4)*(h-1) := by
  rw [row_count,local_count hr n sq, card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

private theorem trace_nat {m p q : ℕ} (cop : (p*q).Coprime m) :
    trace (ZMod.unitOfCoprime (p*q) cop)
      (ZMod.unitOfCoprime p (cop.of_dvd_left (dvd_mul_right ..))) = ((p+q : ℕ) : ZMod m) := by
  let x := ZMod.unitOfCoprime p (cop.of_dvd_left (dvd_mul_right ..))
  let y := ZMod.unitOfCoprime q (cop.of_dvd_left (dvd_mul_left ..))
  have prod : ZMod.unitOfCoprime (p*q) cop = x*y := Units.ext (Nat.cast_mul ..)
  rw [prod,trace]
  change (x : ZMod m)+(↑(x*y*x⁻¹) : ZMod m) = _
  rw [mul_right_comm, mul_inv_cancel, one_mul]
  exact (Nat.cast_add ..).symm

/-- Every true sum is in the rows. No prime factorization of h is used. -/
theorem covers {p q : ℕ} (hp : Odd p) (cop : r.Coprime h) (hr : r%4=3) (hh : h%4=3)
    (cp : (p*q).Coprime (r*h)) (root : IsSquare ((r*h : ℕ) : ZMod (p*q)))
    (e : ZMod h) (sq : e^2 = ((p*q : ℕ) : ZMod h))
    {B : Finset (ZMod h)} (includeSum : ((p+q : ℕ) : ZMod h) ∈ B) :
    ((p+q : ℕ) : ZMod (r*h)) ∈ rows cop (ZMod.unitOfCoprime (p*q)
      (Nat.coprime_mul_iff_right.mp cp).1) e B := by
  obtain ⟨cr,ch⟩ := Nat.coprime_mul_iff_right.mp cp
  let x := ZMod.unitOfCoprime p (cr.of_dvd_left (dvd_mul_right ..))
  let y := ZMod.unitOfCoprime p (ch.of_dvd_left (dvd_mul_right ..))
  let n := ZMod.unitOfCoprime (p*q) cr
  let m := ZMod.unitOfCoprime (p*q) ch
  have one : (r*h)%4=1 := by rw [Nat.mul_mod,hr,hh]
  have pos := SquareClassProjection.positive_divisor one hp (dvd_mul_right p q) cp.symm root
  rw [jacobiSym.mul_right] at pos
  have both : sign (x : ZMod r)*sign (y : ZMod h)=1 := by
    simpa only [← sign_cast, Int.cast_natCast] using pos
  have val := (read_trace hh m e sq y).2
  have fx := trace_nat cr
  have fy := trace_nat ch
  change trace m y = _ at fy
  rw [fy] at val
  have good : (orient e (((p+q : ℕ) : ZMod r),((p+q : ℕ) : ZMod h))).1 ∈ sums n := by
    simp only [orient,val]
    rcases ReciprocalDivisorClasses.unit_sign y with sy|sy
    · rw [if_pos sy]
      exact mem_image.mpr ⟨x,(pos_mem x).mpr (by rw [sy,mul_one] at both; exact both),fx⟩
    · rw [if_neg (by omega)]
      refine mem_image.mpr ⟨-x,(pos_mem _).mpr ?_,?_⟩
      · rw [Units.val_neg,sign_neg hr]
        rw [sy,mul_neg_one] at both
        exact both
      · rw [neg_local_sum]; exact congrArg Neg.neg fx
  let z := (((p+q : ℕ) : ZMod r),((p+q : ℕ) : ZMod h))
  refine mem_image.mpr ⟨orient e z,mem_product.mpr ⟨good,includeSum⟩,?_⟩
  rw [involution e z]
  apply (ZMod.chineseRemainder cop).injective
  rw [RingEquiv.apply_symm_apply,map_natCast]
  rfl

/-- No test of local feasibility at h is needed for this generator. -/
theorem fast_cover {p q : ℕ} (hp : Odd p) (cop : r.Coprime h) (hr : r%4=3) (hh : h%4=3)
    (cp : (p*q).Coprime (r*h)) (root : IsSquare ((r*h : ℕ) : ZMod (p*q)))
    (e : ZMod h) (sq : e^2 = ((p*q : ℕ) : ZMod h)) :
    ((p+q : ℕ) : ZMod (r*h)) ∈ rows cop (ZMod.unitOfCoprime (p*q)
      (Nat.coprime_mul_iff_right.mp cp).1) e (univ.erase 0) := by
  have ch := (Nat.coprime_mul_iff_right.mp cp).2
  have nz := (read_trace hh (ZMod.unitOfCoprime (p*q) ch) e sq
    (ZMod.unitOfCoprime p (ch.of_dvd_left (dvd_mul_right ..)))).1
  rw [trace_nat ch] at nz
  exact covers hp cop hr hh cp root e sq (mem_erase.mpr ⟨nz,mem_univ _⟩)

/-- The same cofactor screen together with every feasible short residue. -/
noncomputable def plain (cop : r.Coprime h) (n : (ZMod r)ˣ) (B : Finset (ZMod h)) :=
  ((ordinary n) ×ˢ B).image (ZMod.chineseRemainder cop).symm

omit [NeZero h] in
/-- This comparison holds for every cofactor screen, including the exact
local discriminant test and the cheap screen discarding zero alone. -/
theorem half (cop : r.Coprime h) (hr : r%4=3) (n : (ZMod r)ˣ)
    (sq : IsSquare (n : ZMod r)) (e : ZMod h) (B : Finset (ZMod h)) :
    rows cop n e B ⊆ plain cop n B ∧
    2 * (rows cop n e B).card = (plain cop n B).card := by
  constructor
  · intro s hs
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨x,_,eq⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨orient e (a,b),mem_product.mpr ⟨?_,hb⟩,rfl⟩
    rw [mem_ordinary (Nat.odd_iff.mpr (by omega))]
    change trace n x = a at eq
    simp only [orient]
    split
    · exact ⟨x,eq⟩
    · exact ⟨-x,by rw [neg_local_sum,eq]⟩
  · rw [row_count,plain,card_image_of_injective _ (ZMod.chineseRemainder cop).symm.injective,
      card_product,← mul_assoc,exact_half hr n sq]

open CharacterInterval in
theorem window (cop : r.Coprime h) (hr : r%4=3) (n : (ZMod r)ˣ)
    (sq : IsSquare (n : ZMod r)) (e : ZMod h) (B : Finset (ZMod h))
    (first step len k : ℕ) (unit : IsUnit (step : ZMod (r*h)))
    (lo : k*(r*h) ≤ len) (hi : len ≤ (k+1)*(r*h)) :
    (2*k+1)*(surviving (rows cop n e B) first step len).card ≤
    (k+1)*(surviving (plain cop n B) first step len).card :=
  HalfPeriodWindow.compare (half cop hr n sq e B).1 (half cop hr n sq e B).2
    first step len k unit lo hi

/-- A cheap cofactor screen uses only one symbol of the discriminant.
It may accept nonsquares when h is composite. -/
noncomputable def screened (m : ZMod h) : Finset (ZMod h) :=
  (univ.erase 0).filter fun s => 0 ≤ sign (s^2-4*m)

theorem screened_cover {p q : ℕ} (hp : Odd p) (cop : r.Coprime h) (hr : r%4=3) (hh : h%4=3)
    (cp : (p*q).Coprime (r*h)) (root : IsSquare ((r*h : ℕ) : ZMod (p*q)))
    (e : ZMod h) (sq : e^2 = ((p*q : ℕ) : ZMod h)) :
    ((p+q : ℕ) : ZMod (r*h)) ∈ rows cop (ZMod.unitOfCoprime (p*q)
      (Nat.coprime_mul_iff_right.mp cp).1) e (screened ((p*q : ℕ) : ZMod h)) := by
  have ch := (Nat.coprime_mul_iff_right.mp cp).2
  have nz := (read_trace hh (ZMod.unitOfCoprime (p*q) ch) e sq
    (ZMod.unitOfCoprime p (ch.of_dvd_left (dvd_mul_right ..)))).1
  rw [trace_nat ch] at nz
  apply covers hp cop hr hh cp root e sq
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨nz,mem_univ _⟩,?_⟩
  have delta : ((p+q : ℕ) : ZMod h)^2-4*((p*q : ℕ) : ZMod h) =
      ((p : ZMod h)-q)^2 := by push_cast; ring
  rw [delta,pow_two,sign_mul]
  exact mul_self_nonneg _

end PrimeFactors.PositiveNormRows
