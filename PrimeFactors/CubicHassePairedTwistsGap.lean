import PrimeFactors.CubicHasseWindowNeighbor
import PrimeFactors.CubicHasseWindowProduct
import PrimeFactors.CubicHasseTrinomialMixed
import PrimeFactors.CubicHasseSeparation

/-! A positive integer depending only on the gap characterizes every
exceptional ordinary prime for the single twist b=-1. -/
namespace PrimeFactors.CubicHassePairedTwistsGap
open CubicHasseWindowProduct CubicHasseWindowReflection CubicHasseWindowNeighbor
open CubicHasseTrinomial CubicHasseTrinomialMixed
open CubicHasseCoefficient CubicHasseSeparation CubicHasseSextic
open private deg survives from PrimeFactors.CubicHasseSextic

noncomputable def U (i : ℕ) : ℤ := cleared (1:ℤ) 1 i

theorem positive (i : ℕ) : 0<U i := by
  induction i using Nat.strong_induction_on with
  | h i ih=>
    rcases i with _|(_|k)
    · decide
    · decide
    · change 0<12*((k:ℤ)+1)*U (k+1)+3*(2*(k:ℤ)+1)^2*U k
      have := ih (k+1) (by omega)
      have := ih k (by omega)
      positivity

/-- An elementary size bound suffices to exclude all large primes at a
specified fixed distance. -/
theorem size (i : ℕ) : U i ≤ 15^i*(i.factorial:ℤ) := by
  induction i using Nat.strong_induction_on with
  | h i ih=>
    rcases i with _|(_|k)
    · decide
    · decide
    · change 12*((k:ℤ)+1)*U (k+1)+3*(2*(k:ℤ)+1)^2*U k≤_
      calc _ ≤ 12*((k:ℤ)+1)*(15^(k+1)*((k+1).factorial:ℤ))+
              3*(2*(k:ℤ)+1)^2*(15^k*(k.factorial:ℤ)) := by gcongr <;> apply ih <;> omega
           _ ≤ _ := by
             simp only [pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
             have w : 12*((k:ℤ)+1)^2*15+3*(2*k+1)^2≤15^2*(k+1)*(k+2):=by nlinarith
             convert mul_le_mul_of_nonneg_left w (show 0≤(15:ℤ)^k*(k.factorial:ℤ) by positivity) using 1 <;> ring

private theorem scale {R : Type*} [CommRing R] (x : R) (i : ℕ) :
    cleared x x i=(U i:R)*x := by
  induction i using Nat.strong_induction_on with
  | h i ih=>
    rcases i with _|(_|k)
    · simp [U,cleared]
    · simp [U,cleared]
    · conv_rhs => rw [U,cleared]
      rw [cleared,ih (k+1) (by omega),ih k (by omega)]
      simp only [U,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
      ring

private theorem den_nz {q i : ℕ} [Fact q.Prime] (small : 2*i<q) : (denominator i:ZMod q)≠0 := by
  induction i with
  | zero=>simp [denominator]
  | succ k ih=>
    rw [denominator,Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- On either side of the midpoint at a split prime, vanishing depends on
one positive integer at the absolute offset. -/
theorem vanishing {q h j i : ℕ} [Fact q.Prime] (hq : q=2*h+1) (room : 5≤q) (split : q%3=1)
    (fit : i≤h) (side : j=h+i ∨ j+i=h) : T (ZMod q) j=0 ↔ (q:ℤ)∣U i := by
  have nz:=(half_template hq).mpr split
  have eq := central_anchors hq i
  rw [split_neighbor hq room split,scale] at eq
  have den:=den_nz (q:=q) (i:=i) (by omega)
  have iff : T (ZMod q) (h+i)=0 ↔ (q:ℤ)∣U i := by
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
    calc _ ↔ (denominator i:ZMod q)*T (ZMod q) (h+i)=0 := by simp [den]
         _ ↔ (U i:ZMod q)*T (ZMod q) h=0 := by rw [eq]
         _ ↔ _ := by simp [nz]
  rcases side with rfl|e
  · exact iff
  · have three : (-3:ZMod q)≠0:=by
      apply neg_ne_zero.mpr
      exact_mod_cast (show ¬((3:ℕ):ZMod q)=0 by
        rw [ZMod.natCast_zmod_eq_zero_iff_dvd];exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [mirror hq i fit,show h-i=j by omega,mul_eq_zero,or_iff_right (pow_ne_zero i three)] at iff
    exact iff

/-- The actual b=-1 reading separates exactly when the split prime misses
the gap integer. The arithmetic admits either ordering of the factors. -/
theorem reading_iff {p q s h i : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*s+1) (hq : q=2*h+1)
    (inert : p%3=2) (split : q%3=1) (fit : i≤h) (gap : s=h+i ∨ s+i=h) :
    (p*q).gcd (reading (model (-1:ℤ)) (p*q) 1).natAbs=p ↔ ¬(q:ℤ)∣U i := by
  have room : 5≤q:=by have := (Fact.out : q.Prime).two_le;omega
  have reduc (n : ℕ) : reduction (model (-1:ℤ)) n=model (-1:ZMod n):=by simp [reduction,model]
  have z : ((reduction (model (-1:ℤ)) p)^s).coeff (2*s)=0 := by
    rw [reduc,coefficient,if_neg (by omega)]
  have non : ((reduction (model (-1:ℤ)) q)^h).coeff (2*h)≠0:=by
    rw [reduc,survives (by omega : h<q) (neg_ne_zero.mpr one_ne_zero)]
    omega
  rw [readout hp hq (by omega) (deg _) z non,reduc,Int.cast_one,shift_eval,root_specialization]
  exact not_congr (vanishing hq room split fit gap)

end PrimeFactors.CubicHassePairedTwistsGap
