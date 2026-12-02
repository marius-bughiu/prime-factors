import PrimeFactors.OddPrefixSineWave
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The exact logarithmic mass of a product of four sine waves on the nonzero
residues. The cyclotomic product also applies at odd composite widths when
the four multipliers are units. -/
namespace PrimeFactors.OddGridSineLogMass

open Finset OddPrefixSineWave

private theorem character_pow {l : ℕ} [NeZero l] (j : ℕ) :
    (ZMod.stdAddChar (1 : ZMod l))^j = ZMod.stdAddChar (j : ZMod l) := by
  rw [←AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private theorem primitive (l : ℕ) [NeZero l] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod l)) l := by
  constructor
  · rw [character_pow, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · intro j h
    rw [character_pow, ←(ZMod.stdAddChar (N:=l)).map_zero_eq_one,
      ZMod.injective_stdAddChar.eq_iff] at h
    exact (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h

private theorem chord_prod_succ (n : ℕ) :
    (∏ t∈univ.erase (0:ZMod (n+1)), (1-ZMod.stdAddChar t))=(n+1:ℕ) := by
  have product := (primitive (n+1)).prod_one_sub_pow_eq_order
  rw [Nat.cast_add_one]
  apply Eq.trans _ product
  refine prod_bij (fun t _ => t.val-1) ?_ ?_ ?_ ?_
  · intro t ht
    have := t.val_lt
    have := t.val_ne_zero.mpr (mem_erase.mp ht).1
    exact mem_range.mpr (show t.val-1<n by omega)
  · intro a ha b hb eq
    change a.val-1=b.val-1 at eq
    apply ZMod.val_injective
    have := a.val_ne_zero.mpr (mem_erase.mp ha).1
    have := b.val_ne_zero.mpr (mem_erase.mp hb).1
    omega
  · intro j hj
    have lim := mem_range.mp hj
    have value := ZMod.val_natCast_of_lt (by omega : j+1<n+1)
    refine ⟨((j+1:ℕ):ZMod (n+1)),mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
    · apply (ZMod.val_ne_zero _).mp
      rw [value]
      omega
    · change ((j+1:ℕ):ZMod (n+1)).val-1=j
      rw [value]
      omega
  · intro t ht
    have := t.val_ne_zero.mpr (mem_erase.mp ht).1
    change 1-ZMod.stdAddChar t=1-(ZMod.stdAddChar (1:ZMod (n+1)))^(t.val-1+1)
    rw [character_pow,show t.val-1+1=t.val by omega,ZMod.natCast_zmod_val]

/-- Product of all nonzero chord lengths of the standard additive character. -/
theorem chord_prod (l : ℕ) [NeZero l] :
    (∏ t∈univ.erase (0:ZMod l), ‖1-ZMod.stdAddChar t‖)=(l:ℝ) := by
  cases l with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have h := congrArg (fun z : ℂ => ‖z‖) (chord_prod_succ n)
    simpa only [norm_prod, Complex.norm_natCast] using h

/-- Doubling the argument converts twice the sine magnitude into a chord. -/
private theorem sine_chord {l : ℕ} [NeZero l] (x : ZMod l) :
    |2*sine x|=‖1-ZMod.stdAddChar (2*x)‖ := by
  have h : (ZMod.stdAddChar x-ZMod.stdAddChar (-x))*ZMod.stdAddChar x =
      ZMod.stdAddChar (2*x)-1 := by
    rw [sub_mul,←AddChar.map_add_eq_mul,←AddChar.map_add_eq_mul,neg_add_cancel,
      AddChar.map_zero_eq_one,two_mul]
  rw [difference] at h
  have normed := congrArg (fun z : ℂ => ‖z‖) h
  rw [norm_sub_rev]
  simpa [abs_mul, norm_mul, ZMod.stdAddChar_apply] using normed

/-- Multiplication by a unit permutes the nonzero residues, including at a
composite modulus. -/
private theorem permute {l : ℕ} [NeZero l] (a : (ZMod l)ˣ) (f : ZMod l → ℝ) :
    (∏ t∈univ.erase (0:ZMod l), f (t*a.val))=∏ t∈univ.erase (0:ZMod l), f t := by
  apply prod_bijective (·*a.val) a.mulRight_bijective
  · intro t
    simp only [mem_erase,mem_univ,and_true]
    exact (show t*a.val=0 ↔ t=0 from a.isUnit.mul_left_eq_zero).not.symm
  · intro _ _; rfl

/-- A single unit sine wave has normalized product exactly the modulus. -/
theorem sine_prod {l : ℕ} [NeZero l] (lo : Odd l) (a : (ZMod l)ˣ) :
    (∏ t∈univ.erase (0:ZMod l), |2*sine (t*a.val)|)=(l:ℝ) := by
  have two : IsUnit (2 : ZMod l) := (ZMod.isUnit_iff_coprime 2 l).mpr lo.coprime_two_left
  calc
    _ = ∏ t∈univ.erase (0:ZMod l), ‖1-ZMod.stdAddChar (t*(a*two.unit).val)‖ := by
      apply prod_congr rfl
      intro t _
      rw [sine_chord,Units.val_mul,two.unit_spec]
      ring_nf
    _ = _ := (permute (a*two.unit) (fun u => ‖1-ZMod.stdAddChar u‖)).trans (chord_prod l)

/-- Four waves, each with a unit multiplier, have normalized product l⁴. -/
theorem signal_prod {l : ℕ} [NeZero l] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    (∏ t∈univ.erase (0:ZMod l), |16*signal a.val b.val c.val e.val t|)=(l:ℝ)^4 := by
  have point (t : ZMod l) : |16*signal a.val b.val c.val e.val t|=
      |2*sine (t*a.val)| * |2*sine (t*b.val)| * |2*sine (t*c.val)| * |2*sine (t*e.val)| := by
    simp only [signal,←abs_mul]
    congr 1
    ring
  simp_rw [point]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,sine_prod lo a,sine_prod lo b,
    sine_prod lo c,sine_prod lo e]
  ring

/-- The nonzero-site log sum of the normalized signal is exactly 4 log l. -/
theorem signal_log {l : ℕ} [NeZero l] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    (∑ t∈univ.erase (0:ZMod l), Real.log |16*signal a.val b.val c.val e.val t|)=
      4*Real.log l := by
  have ne : (∏ t∈univ.erase (0:ZMod l), |16*signal a.val b.val c.val e.val t|)≠0 := by
    rw [signal_prod lo]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne l))
  rw [←Real.log_prod _ _ (Finset.prod_ne_zero_iff.mp ne),signal_prod lo,Real.log_pow]
  norm_num

theorem signal_log_nonneg {l : ℕ} [NeZero l] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    0 ≤ ∑ t∈univ.erase (0:ZMod l), Real.log |16*signal a.val b.val c.val e.val t| := by
  rw [signal_log lo]
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)))

end PrimeFactors.OddGridSineLogMass
