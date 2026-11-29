import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! # Short representatives for modular quadratic relations

Pigeonholing pairs of bounded coordinates gives a short nonzero relation for
any supplied residue. In the reverse direction a squarefree absolute norm of
the form |x²−dy²| certifies that d is a square modulo that norm.
-/

namespace PrimeFactors.ShortQuadraticRepresentatives

/-- Every supplied residue has a nonzero relation with coordinate magnitudes
at most the integer square root of the modulus. -/
theorem short_relation {n : ℕ} (hn : 0<n) (r : ZMod n) :
    ∃ x y : ℤ, (x≠0 ∨ y≠0) ∧ x.natAbs≤n.sqrt ∧ y.natAbs≤n.sqrt ∧
      (x:ZMod n)=r*(y:ZMod n) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  let F := Fin (n.sqrt+1)
  let f (z : F×F) : ZMod n := (z.1.val:ZMod n)-r*(z.2.val:ZMod n)
  have room : Fintype.card (ZMod n) < Fintype.card (F×F) := by
    simpa only [F,ZMod.card,Fintype.card_prod,Fintype.card_fin,pow_two] using Nat.lt_succ_sqrt' n
  obtain ⟨a,b,distinct,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f room
  have size (s t : F) : ((s.val:ℤ)-t.val).natAbs≤n.sqrt := by
    have hs := s.isLt
    have ht := t.isLt
    omega
  refine ⟨(a.1.val:ℤ)-b.1.val,(a.2.val:ℤ)-b.2.val,?_,size ..,size ..,?_⟩
  · by_contra! both
    apply distinct
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · dsimp [f] at same
    push_cast
    linear_combination same

/-- In a representation of a squarefree absolute norm, the denominator is a
unit modulo the norm. The quotient x/y gives a square root of the radicand. -/
theorem of_norm {n : ℕ} (sf : Squarefree n) {d x y : ℤ}
    (norm : (x^2-d*y^2).natAbs=n) : IsUnit (y:ZMod n) ∧ IsSquare (d:ZMod n) := by
  have div : (n:ℤ)∣x^2-d*y^2 := norm ▸ Int.natAbs_dvd.mpr (dvd_refl _)
  have cop : y.natAbs.Coprime n := by
    by_contra bad
    obtain ⟨p,prime,py,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have yy : (p:ℤ)∣y := Int.natAbs_dvd_natAbs.mp (by simpa using py)
    have divides := (Int.natCast_dvd_natCast.mpr pn).trans div
    have second : (p:ℤ)∣d*y^2 := dvd_mul_of_dvd_right ((yy.mul_right y).trans (by rw [pow_two])) _
    have square : (p:ℤ)∣x^2 := by simpa only [sub_add_cancel] using dvd_add divides second
    have xx : (p:ℤ)∣x := (Nat.prime_iff_prime_int.mp prime).dvd_of_dvd_pow square
    obtain ⟨u,hu⟩ := xx
    obtain ⟨v,hv⟩ := yy
    have sqdiv : (p:ℤ)^2∣x^2-d*y^2 := ⟨u^2-d*v^2,by rw [hu,hv]; ring⟩
    have sqnat := Int.natAbs_dvd_natAbs.mpr sqdiv
    apply (Nat.squarefree_iff_prime_squarefree.mp sf) p prime
    rw [norm,Int.natAbs_pow,Int.natAbs_natCast,pow_two] at sqnat
    exact sqnat
  have unitNat := (ZMod.isUnit_iff_coprime y.natAbs n).mpr cop
  have unit : IsUnit (y:ZMod n) := by
    rcases Int.natAbs_eq y with pos|neg
    · have h := congrArg (fun z : ℤ => (z:ZMod n)) pos
      change (y:ZMod n)=((y.natAbs:ℤ):ZMod n) at h
      rw [Int.cast_natCast] at h
      exact h.symm ▸ unitNat
    · have h := congrArg (fun z : ℤ => (z:ZMod n)) neg
      change (y:ZMod n)=((-(y.natAbs:ℤ):ℤ):ZMod n) at h
      rw [Int.cast_neg,Int.cast_natCast] at h
      exact h.symm ▸ unitNat.neg
  refine ⟨unit,⟨(x:ZMod n)*(y:ZMod n)⁻¹,?_⟩⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  push_cast at zero
  have sq := sub_eq_zero.mp zero
  have cancel := ZMod.mul_inv_of_unit (y:ZMod n) unit
  calc
    (d:ZMod n) = (d:ZMod n)*((y:ZMod n)*(y:ZMod n)⁻¹)^2 := by rw [cancel]; ring
    _ = _ := by rw [mul_pow,←mul_assoc,←sq]; ring

end PrimeFactors.ShortQuadraticRepresentatives
