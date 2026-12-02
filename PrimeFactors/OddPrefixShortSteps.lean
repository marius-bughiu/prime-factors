import PrimeFactors.OddPrimePrefixRecovery
import Mathlib.Data.Fintype.Pigeonhole

/-! # Simultaneously short representatives for four nonzero residues -/

namespace PrimeFactors.OddPrefixShortSteps

/-- A common dilation of four nonzero prime-field residues puts each one
within `(l-1)/K` of zero, provided there are fewer boxes than field elements. -/
theorem four {l K : ℕ} [Fact l.Prime] (kp : 0<K) (room : K^4<l)
    (u : Fin 4 → (ZMod l)ˣ) :
    ∃ h : (ZMod l)ˣ, ∃ s : Fin 4 → ℕ, ∀ i, 0<s i ∧ s i≤(l-1)/K ∧
      (h.val*(u i).val = (s i : ZMod l) ∨ h.val*(u i).val = -(s i : ZMod l)) := by
  classical
  let B := (l-1)/K+1
  have bp : 0<B := by exact Nat.succ_pos _
  have room' : l≤K*B := by
    have d:=Nat.div_add_mod (l-1) K
    have m:=Nat.mod_lt (l-1) kp
    dsimp [B]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  let bin (x : ZMod l) : Fin K := ⟨x.val/B, (Nat.div_lt_iff_lt_mul bp).mpr
    (x.val_lt.trans_le room')⟩
  let box (x : ZMod l) (i : Fin 4) := bin (x*(u i).val)
  have size : Fintype.card (Fin 4 → Fin K) < Fintype.card (ZMod l) := by simpa using room
  obtain ⟨a,b,ab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt box size
  let h := Units.mk0 (a-b) (sub_ne_zero.mpr ab)
  have small (i : Fin 4) : ∃ s : ℕ, 0<s ∧ s≤(l-1)/K ∧
      (h.val*(u i).val=(s : ZMod l) ∨ h.val*(u i).val= -(s : ZMod l)) := by
    let x := a*(u i).val
    let y := b*(u i).val
    have bins : x.val/B=y.val/B := congrArg Fin.val (congrFun he i)
    have diff : x≠y := fun e => ab (mul_right_cancel₀ (u i).ne_zero e)
    have vn : x.val≠y.val := fun e=>diff (ZMod.val_injective l e)
    have dx:=Nat.div_add_mod x.val B
    have dy:=Nat.div_add_mod y.val B
    have mx:=Nat.mod_lt x.val bp
    have my:=Nat.mod_lt y.val bp
    rw [bins] at dx
    have scale : h.val*(u i).val=x-y := sub_mul ..
    by_cases xy : y.val≤x.val
    · refine ⟨x.val-y.val, by omega, ?_, Or.inl ?_⟩
      · change _≤B-1; omega
      · rw [scale,Nat.cast_sub xy,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    · refine ⟨y.val-x.val, by omega, ?_, Or.inr ?_⟩
      · change _≤B-1; omega
      · rw [scale,Nat.cast_sub (by omega : x.val≤y.val),ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,neg_sub]
  choose s hs using small
  exact ⟨h,s,hs⟩

end PrimeFactors.OddPrefixShortSteps
