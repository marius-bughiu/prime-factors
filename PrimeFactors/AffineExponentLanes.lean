import PrimeFactors.MixedPrefixSample
import Mathlib.Data.ZMod.Basic

/-! A common period divisor forces a unique residue lane for the second
factor under an affine public exponent kN±c. The lane is furnished by the
congruence kq ≡ ∓c even when its first factor varies. -/
namespace PrimeFactors.AffineExponentLanes

open MixedPrefixSample

/-- The Boolean selects addition when true and natural subtraction when false. -/
def affine (plus : Bool) (k c n : ℕ) := if plus then k*n+c else k*n-c

/-- Arbitrary eligible-sized first factors with the same divisor lead to a
single residue class for all admitted second factors. -/
def OneLane (E : ℕ → ℕ) : Prop :=
  ∀ {d p q p' q' : ℕ}, 0<d → X≤p → X≤q → X≤p' → X≤q' →
    d∣p-1 → d∣p'-1 → d∣E (p*q) → d∣E (p'*q') → q ≡ q' [MOD d]

/-- At the additive exponent the slope times the partner is minus c; at the
subtractive exponent it is plus c. The magnitude assumption ensures natural
subtraction has its intended integer value. -/
theorem weighted (plus : Bool) {k c d p q : ℕ} (pp : 0<p) (enough : c≤k*(p*q))
    (prior : d∣p-1) (hit : d∣affine plus k c (p*q)) :
    (k : ZMod d)*q = (if plus then -(c : ZMod d) else c) := by
  have pm : (p:ZMod d)=1 := by
    have h : (p-1:ℕ) ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr prior
    have z := (ZMod.eq_iff_modEq_nat ..).mpr h
    simpa only [Nat.cast_sub pp,Nat.cast_one,Nat.cast_zero,sub_eq_zero] using z
  have test := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr hit
  cases plus with
  | false =>
    change ((k*(p*q)-c:ℕ):ZMod d)=0 at test
    simpa only [Bool.false_eq_true,if_false,Nat.cast_sub enough,Nat.cast_mul,pm,one_mul,sub_eq_zero] using test
  | true =>
    change ((k*(p*q)+c:ℕ):ZMod d)=0 at test
    simp only [Nat.cast_add,Nat.cast_mul,pm,one_mul] at test
    exact eq_neg_of_add_eq_zero_left test

/-- A divisor admitting even one partner is coprime to k when k and c are
coprime. The reduction of the same equality modulo gcd(k,d) proves this. -/
theorem slope_unit (plus : Bool) {k c d p q : ℕ} (cop : k.Coprime c)
    (pp : 0<p) (enough : c≤k*(p*q)) (prior : d∣p-1) (hit : d∣affine plus k c (p*q)) :
    k.Coprime d := by
  let g := k.gcd d
  have gd : g∣d := Nat.gcd_dvd_right ..
  have gk : g∣k := Nat.gcd_dvd_left ..
  have h := weighted plus pp enough (gd.trans prior) (gd.trans hit)
  have z : (k:ZMod g)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr gk
  rw [z,zero_mul] at h
  have cz : (c:ZMod g)=0 := by
    cases plus <;> simpa using h.symm
  have gc := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp cz
  have divides := Nat.dvd_gcd gk gc
  rw [cop.gcd_eq_one] at divides
  exact Nat.dvd_one.mp divides

/-- The result only uses lower bounds on the factor widths. -/
theorem one_lane (plus : Bool) {k c : ℕ} (kp : 0<k) (_cp : 0<c)
    (cop : k.Coprime c) (small : c≤X) : OneLane (affine plus k c) := by
  intro d p q p' q' _ pl ql pl' ql' d1 d2 h1 h2
  have xp : 0<X := by decide +kernel
  have enough {u v : ℕ} (ul : X≤u) (vl : X≤v) : c≤k*(u*v) :=
    (small.trans vl).trans ((Nat.le_mul_of_pos_left _ (xp.trans_le ul)).trans
      (Nat.le_mul_of_pos_left _ kp))
  have a := weighted plus (xp.trans_le pl) (enough pl ql) d1 h1
  have b := weighted plus (xp.trans_le pl') (enough pl' ql') d2 h2
  have unit := (ZMod.isUnit_iff_coprime k d).mpr (slope_unit plus cop (xp.trans_le pl) (enough pl ql) d1 h1)
  exact (ZMod.eq_iff_modEq_nat ..).mp (unit.mul_left_cancel (a.trans b.symm))

end PrimeFactors.AffineExponentLanes
