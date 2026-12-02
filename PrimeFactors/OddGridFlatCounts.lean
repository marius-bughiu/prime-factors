import PrimeFactors.StationaryRadixLimit

/-! # The multiplicity of the flat branches on an odd grid

For diagonal factor endings with fixed product, choosing the first ending
amounts to choosing a square root of one fixed unit square. Counting these
choices is independent of the exponent of each prime in the grid width.
The same count applies to opposite endings by changing the product sign. -/

namespace PrimeFactors.OddGridFlatCounts

open Finset StationaryRadixLimit
open private PrimeFactors.StationaryRadixLimit.roots_odd_prime_power
  from PrimeFactors.StationaryRadixLimit

private theorem product_count {A B : ℕ} [NeZero A] [NeZero B] (cop : A.Coprime B) :
    Nat.card (Roots (A*B)) = Nat.card (Roots A) * Nat.card (Roots B) := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits
  let f (z : Roots (A*B)) : Roots A × Roots B := by
    have h : (e z.val)^2=1 := by rw [←map_pow,z.property,map_one]
    exact (⟨(e z.val).1,congrArg Prod.fst h⟩,⟨(e z.val).2,congrArg Prod.snd h⟩)
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      apply Subtype.ext
      exact e.injective (Prod.ext (congrArg (fun z : Roots A × Roots B => z.1.val) eq)
        (congrArg (fun z : Roots A × Roots B => z.2.val) eq))
    · rintro ⟨x,y⟩
      have h : ((x.val,y.val) : (ZMod A)ˣ × (ZMod B)ˣ)^2=1 :=
        Prod.ext x.property y.property
      refine ⟨⟨e.symm (x.val,y.val),by rw [←map_pow,h,map_one]⟩,?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg Prod.fst (e.apply_symm_apply (x.val,y.val))
      · exact congrArg Prod.snd (e.apply_symm_apply (x.val,y.val))
  rw [←Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f bij)

private theorem at_least_two {m : ℕ} (size : 2<m) : 2 ≤ Nat.card (Roots m) := by
  letI : NeZero m := ⟨by omega⟩
  let one : Roots m := ⟨1,by simp⟩
  let neg : Roots m := ⟨-1,by norm_num⟩
  have different : one ≠ neg := by
    intro eq
    have val := congrArg (fun z : Roots m => (z.val : ZMod m)) eq
    change (1:ZMod m) = -1 at val
    have zero : ((2:ℕ):ZMod m)=0 := by
      rw [Nat.cast_ofNat,show (2:ZMod m)=1+1 by ring]
      nth_rw 1 [val]
      exact neg_add_cancel _
    have divides := (ZMod.natCast_zmod_eq_zero_iff_dvd 2 m).mp zero
    exact (Nat.not_le_of_lt size) (Nat.le_of_dvd (by decide) divides)
  classical
  have lower := Finset.card_le_card (show ({one,neg} : Finset (Roots m)) ⊆ univ from subset_univ _)
  simpa [different, Nat.card_eq_fintype_card] using lower

/-- Every odd width contributes exactly two independent square-root choices
per distinct prime, also when a prime occurs to high multiplicity. -/
theorem roots_count {m : ℕ} (odd : Odd m) :
    Nat.card (Roots m) = 2^m.primeFactors.card := by
  revert odd
  induction m using Nat.recOnPosPrimePosCoprime with
  | h0 => simp
  | h1 =>
    intro _
    simpa [Nat.card_eq_fintype_card] using
      (Fintype.card_eq_one_iff.mpr ⟨(⟨1,by simp⟩ : Roots 1),fun _ => Subsingleton.elim ..⟩)
  | hp p k hp pos =>
    intro odd
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [pow_succ] at odd
    have po : Odd p := (Nat.odd_mul.mp odd).2
    have pt : p ≠ 2 := by rintro rfl; exact (by decide : ¬Odd 2) po
    have low : 2 < p^(e+1) := (show 2<p by have := hp.two_le; omega).trans_le
      (Nat.le_self_pow (by omega) p)
    rw [Nat.primeFactors_prime_pow (by omega) hp,card_singleton,pow_one]
    exact le_antisymm (PrimeFactors.StationaryRadixLimit.roots_odd_prime_power hp pt) (at_least_two low)
  | h a b ha hb cop ihA ihB =>
    intro odd
    obtain ⟨ao,bo⟩ := Nat.odd_mul.mp odd
    letI : NeZero a := ⟨by omega⟩
    letI : NeZero b := ⟨by omega⟩
    rw [product_count cop,ihA ao,ihB bo,cop.primeFactors_mul,
      card_union_of_disjoint ((Nat.disjoint_primeFactors (by omega) (by omega)).mpr cop),pow_add]

/-- A chosen root translates the kernel of squaring onto the whole fiber. -/
theorem square_fiber {m : ℕ} (odd : Odd m) (a : (ZMod m)ˣ) :
    Nat.card {x : (ZMod m)ˣ // x^2=a^2} = 2^m.primeFactors.card := by
  let e : Roots m ≃ {x : (ZMod m)ˣ // x^2=a^2} :=
    { toFun := fun x => ⟨x.val*a,by rw [mul_pow,x.property,one_mul]⟩
      invFun := fun x => ⟨x.val/a,by rw [div_pow,x.property,div_self']⟩
      left_inv := fun _ => Subtype.ext (mul_div_cancel_right ..)
      right_inv := fun _ => Subtype.ext (div_mul_cancel ..) }
  exact (Nat.card_congr e).symm.trans (roots_count odd)

end PrimeFactors.OddGridFlatCounts
