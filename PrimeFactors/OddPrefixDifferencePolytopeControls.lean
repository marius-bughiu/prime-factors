import PrimeFactors.OddPrefixDifferencePolytope
import PrimeFactors.OddPrefixQuarterCollision
import Mathlib.NumberTheory.LucasLehmer

/-! # An earliest separator with a 520-bit site index -/

namespace PrimeFactors.OddPrefixDifferencePolytopeControls
open OddPrefixDifferencePolytope OddPrefixQuarterCollision
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

private noncomputable def model (d : ℕ) : Rows :=
  ⟨d,(1:ZMod d).val,(4*third d).val,(4:ZMod d).val,(third d).val⟩

private theorem cast_site {d : ℕ} [NeZero d] (a b : ZMod d) (j : ℕ) :
    bit d a.val b.val j=(row a b j:ℤ) := by
  rw [natural_row]
  unfold OddPrefixFirstWrap.raw row
  simp [ZMod.val_mul,ZMod.val_natCast,Nat.mod_mul_mod]

private theorem prefix_empty {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (big : 24<d) :
    (∀ z : Point, ¬feasible (model d) 1 (last d) z) ∧
      feasible (model d) 1 (last d+1) (lift (model d) (last d+1)) := by
  have pos : 0<(model d).d := by change 0<(d:ℤ); exact_mod_cast prime.out.pos
  have op : Odd (model d).d := by change Odd (d:ℤ); exact_mod_cast odd
  obtain ⟨old,new⟩:=exact_threshold odd big
  constructor
  · intro z hz
    obtain ⟨low,high,diff,_⟩:=(fiber _ pos op _ _ _).mp hz
    let j:=z.j.toNat
    have back : (j:ℤ)=z.j := Int.toNat_of_nonneg (by omega)
    have cap : j≤last d := by exact_mod_cast (back.le.trans high)
    have s : (row 1 (4*third d) j:ℤ)=(row 4 (third d) j:ℤ) := by exact_mod_cast old j cap
    rw [←cast_site,←cast_site,back] at s
    exact diff s
  · apply (fiber _ pos op _ _ _).mpr
    change 1≤(last d:ℤ)+1 ∧ _ ∧ _ ∧ _
    refine ⟨by omega,le_rfl,?_,rfl⟩
    change bit d (1:ZMod d).val (4*third d).val ((last d+1:ℕ):ℤ)≠
      bit d (4:ZMod d).val (third d).val ((last d+1:ℕ):ℤ)
    rw [cast_site,cast_site]
    exact_mod_cast new

/-- On this selected 521-bit width, the first point projects to 2^519.
The earlier polytope is empty over the integers. -/
theorem first_at_521 :
    let r:=model (2^521-1)
    (∀ z : Point, ¬feasible r 1 (2^519-1) z) ∧ feasible r 1 (2^519) (lift r (2^519)) := by
  let d : ℕ:=2^521-1
  letI : Fact d.Prime:=⟨lucas_lehmer_sufficiency 521 (by decide) (by norm_num)⟩
  have h:=prefix_empty (d:=d) (by decide) (by decide +kernel)
  have lastval : (last d:ℤ)=2^519-1 := by decide +kernel
  rw [lastval] at h
  simpa only [sub_add_cancel] using h

end PrimeFactors.OddPrefixDifferencePolytopeControls
