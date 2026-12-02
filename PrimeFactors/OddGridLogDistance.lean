import PrimeFactors.OddGridLogMomentInequality
import PrimeFactors.OddGridSineSpectralMass
import PrimeFactors.OddGridSineLogMass
import PrimeFactors.OddGridSeparatingSchedules

/-! A uniform lower bound on the Hamming distance between candidate pairs
with the same product on an odd prime grid. -/

namespace PrimeFactors.OddGridLogDistance

open Finset OddPrefixSineWave OddPrefixShiftKernel

private theorem from_moments {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ)
    (prod : a*b = c*e) (distinct : ¬Equivalent a b c e)
    (spectral : ∃ M : ℝ, 0 < M ∧ M ≤ 16 ∧
      (∀ t, |16 * signal a.val b.val c.val e.val t| ≤ M) ∧
      (l:ℝ)*M ≤ ∑ t : ZMod l, (16 * signal a.val b.val c.val e.val t)^2) :
    3*(l-1) < 56*((univ : Finset (ZMod l)).filter
      (fun t => signal a.val b.val c.val e.val t < 0)).card := by
  classical
  let F (t : ZMod l) := 16 * signal a.val b.val c.val e.val t
  let S := univ.erase (0 : ZMod l)
  let C := (univ.filter fun t => signal a.val b.val c.val e.val t < 0).card
  obtain ⟨M, pos, cap, point, second⟩ := spectral
  have fzero : F 0 = 0 := by simp [F,signal,sine]
  have nonzero (t : ZMod l) (ht : t ∈ S) : F t ≠ 0 := by
    have tn := (mem_erase.mp ht).1
    simp only [F,signal,mul_ne_zero_iff]
    exact ⟨by norm_num, ⟨⟨⟨sine_ne_zero lo (mul_ne_zero tn a.ne_zero),
      sine_ne_zero lo (mul_ne_zero tn b.ne_zero)⟩,sine_ne_zero lo (mul_ne_zero tn c.ne_zero)⟩,
      sine_ne_zero lo (mul_ne_zero tn e.ne_zero)⟩⟩
  have absMoment := OddGridLogMomentInequality.absolute_moment S F nonzero
    (fun t _ => (point t).trans cap) (OddGridSineLogMass.signal_log_nonneg lo a b c e)
  have erase (f : ℝ → ℝ) (zero : f 0 = 0) : ∑ t ∈ S, f (F t) = ∑ t, f (F t) := by
    simpa only [fzero,zero,add_zero,S] using sum_erase_add univ (fun t => f (F t)) (mem_univ 0)
  rw [erase (·^2) (by norm_num),erase abs (by simp)] at absMoment
  have lp : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  simp only [S,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,Nat.cast_sub lp,
    Nat.cast_one] at absMoment
  have negMoment := OddGridLogMomentInequality.negative_mass univ F M (fun t _ => point t)
    (OddPrefixSineDistance.signed_sum a b c e prod distinct)
  have negSet : (univ.filter fun t => F t < 0).card = C := by
    have h (x : ℝ) : 16*x < 0 ↔ x < 0 := by constructor <;> intro hx <;> linarith
    simp only [F,C,h]
  rw [negSet] at negMoment
  change (l:ℝ)*M ≤ ∑ t, (F t)^2 at second
  have lp' : (1:ℝ) ≤ l := by exact_mod_cast lp
  have comparison : (3*((l:ℝ)-1))*M < (56*(C:ℝ))*M := by
    nlinarith only [absMoment,negMoment,second,pos,
      mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr lp')]
  have result := (mul_lt_mul_right pos).mp comparison
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_sub lp] at result
  exact_mod_cast result

/-- More than three sites in fifty-six distinguish the two inequivalent rows. -/
theorem fixed_product {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ)
    (prod : a*b = c*e) (distinct : ¬Equivalent a b c e) :
    3*(l/2) < 56*((Icc 1 (l/2)).filter (fun j : ℕ =>
      column a j+column b j ≠ column c j+column e j)).card := by
  have lower := from_moments lo a b c e prod distinct (OddGridSineSpectralMass.bounds lo a b c e)
  rw [OddPrefixSineSites.negative_sites lo] at lower
  obtain ⟨k,hk⟩ := lo
  omega

/-- The same bound counts actual measured prefix disagreements. -/
theorem measured {l p q c e : ℕ} [Fact l.Prime] (lo : Odd l)
    (pp : p.Prime) (qp : q.Prime) (cp : c.Prime) (ep : e.Prime) (pq : p≠q) (ce : c≠e)
    (po : Odd p) (qo : Odd q) (co : Odd c) (eo : Odd e)
    (pc : p.Coprime l) (qc : q.Coprime l) (cc : c.Coprime l) (ec : e.Coprime l)
    (prod : p*q ≡ c*e [MOD l*2]) (distinct : ¬Equivalent
      (ZMod.unitOfCoprime p pc) (ZMod.unitOfCoprime q qc)
      (ZMod.unitOfCoprime c cc) (ZMod.unitOfCoprime e ec)) :
    3*(l/2) < 56*((Icc 1 (l/2)).filter (fun j : ℕ=>
      (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit) ≠
      (JacobiEighthParity.characterSum (c*e) (j*(c*e)/l):Bit))).card := by
  classical
  have product : ZMod.unitOfCoprime p pc*ZMod.unitOfCoprime q qc =
      ZMod.unitOfCoprime c cc*ZMod.unitOfCoprime e ec := by
    apply Units.ext
    simp only [Units.val_mul,ZMod.coe_unitOfCoprime,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (prod.of_dvd (dvd_mul_right l 2))
  exact (fixed_product lo _ _ _ _ product distinct).trans_le
    (Nat.mul_le_mul_left 56 (card_le_card (OddPrefixLinearDistance.measured_subset lo pp qp cp ep pq ce po qo co eo pc qc cc ec prod)))

/-- A fixed list of at most 39m supplied sites distinguishes all products at
a prime width bounded by 2ᵐ. The list depends only on the width. -/
theorem schedule {l m : ℕ} [Fact l.Prime] (lo : Odd l) (bits : l ≤ 2^m) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 (l/2) ∧ S.card ≤ 39*m ∧
      OddGridSeparatingSchedules.Separates l S := by
  apply OddGridSeparatingSchedules.of_fraction (keep:=53) (den:=56) (block:=13)
    bits (by decide) (by decide) (by decide +kernel)
  intro a b c e prod distinct
  have := fixed_product lo a b c e prod distinct
  have := OddGridSeparatingSchedules.agreement_add_distance a b c e
  omega

/-- Full comparison of the supplied Jacobi-prefix words for the two selected
products whose public remainders modulo 514 both equal three. -/
theorem measured_example :
    ((Icc 1 128).filter (fun j : ℕ =>
      (JacobiEighthParity.characterSum 7646267 (j*7646267/257):Bit) ≠
      (JacobiEighthParity.characterSum 9885251 (j*9885251/257):Bit))).card = 42 := by
  have left := FiniteRationalPrefixAmbiguity.raw_four_floors
    (by norm_num : Nat.Prime 2699) (by norm_num : Nat.Prime 2833) (by decide : (2699:ℕ)≠2833)
  have right := FiniteRationalPrefixAmbiguity.raw_four_floors
    (by norm_num : Nat.Prime 2957) (by norm_num : Nat.Prime 3343) (by decide : (2957:ℕ)≠3343)
  change ((Icc 1 128).filter (fun j : ℕ =>
    (JacobiEighthParity.characterSum (2699*2833) _ : Bit) ≠
    (JacobiEighthParity.characterSum (2957*3343) _ : Bit))).card = 42
  simp_rw [left _ 257, right _ 257]
  decide +kernel

end PrimeFactors.OddGridLogDistance
