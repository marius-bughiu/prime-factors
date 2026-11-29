import PrimeFactors.DivisorPrefixModFour

/-! # A shorter direct geometric sum for the strict disk wedge

For 0<a<b and a²+b²≤D, fixing b splits the wedge into a complete
triangle and the columns above the diagonal cutoff. Only the latter
columns require individual integer square roots. -/

namespace PrimeFactors.WedgeColumns

open Finset DivisorPrefixModFour
open private PrimeFactors.DivisorPrefixModFour.mem_wedge from PrimeFactors.DivisorPrefixModFour

private def height (D b : ℕ) : ℕ := min (b-1) (D-b^2).sqrt

private theorem column_size {D b : ℕ} (within : b≤D.sqrt) :
    ((wedge D).filter (fun t => t.2=b)).card = height D b := by
  have cap := Nat.le_sqrt'.mp within
  have eq : (wedge D).filter (fun t => t.2=b) =
      (Ioc 0 (height D b)).image (fun a => (a,b)) := by
    ext ⟨x,y⟩
    simp only [mem_filter,PrimeFactors.DivisorPrefixModFour.mem_wedge,mem_image,mem_Ioc,
      height,le_min_iff,Nat.le_sqrt',Prod.mk.injEq]
    constructor
    · rintro ⟨⟨pos,lt,budget⟩,rfl⟩
      exact ⟨x,⟨pos,by omega,by omega⟩,rfl,rfl⟩
    · rintro ⟨a,⟨pos,le,budget⟩,rfl,rfl⟩
      exact ⟨⟨pos,by omega,by omega⟩,rfl⟩
  rw [eq,card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),Nat.card_Ioc,Nat.sub_zero]

private theorem triangle (h : ℕ) : (∑ b∈Ioc 0 h, (b-1)) = h*(h-1)/2 := by
  have eq : Ioc 0 h = (range h).image Nat.succ := by
    ext b
    simp only [mem_Ioc,mem_image,mem_range]
    exact ⟨fun e => ⟨b-1,by omega,by omega⟩,fun ⟨a,lt,eq⟩ => by omega⟩
  rw [eq,sum_image (fun _ _ _ _ e => Nat.succ.inj e)]
  simpa using sum_range_id h

/-- The complete lower triangle contributes h(h−1)/2. The remaining
r−h columns require one square root apiece. This identity is geometric. -/
theorem columns (D : ℕ) :
    let h := (D/2).sqrt
    let r := D.sqrt
    (wedge D).card = h*(h-1)/2+∑ b∈Ioc h r, (D-b^2).sqrt := by
  let h := (D/2).sqrt
  let r := D.sqrt
  have hr : h≤r := Nat.sqrt_le_sqrt (Nat.div_le_self D 2)
  have maps : (wedge D).toSet.MapsTo Prod.snd (Ioc 0 r) := by
    rintro ⟨a,b⟩ hz
    obtain ⟨pos,lt,budget⟩ := PrimeFactors.DivisorPrefixModFour.mem_wedge.mp hz
    change b∈Ioc 0 D.sqrt
    exact mem_Ioc.mpr ⟨pos.trans lt,Nat.le_sqrt'.mpr (by omega)⟩
  have below (b : ℕ) (hb : b∈Ioc 0 h) : height D b=b-1 := by
    have le := (mem_Ioc.mp hb).2
    have sq := Nat.le_sqrt'.mp le
    apply min_eq_left
    apply (Nat.sub_le b 1).trans
    exact Nat.le_sqrt'.mpr (by omega)
  have above (b : ℕ) (hb : b∈Ioc h r) : height D b=(D-b^2).sqrt := by
    obtain ⟨lt,le⟩ := mem_Ioc.mp hb
    have high := Nat.sqrt_lt'.mp lt
    have low := Nat.le_sqrt'.mp le
    have cut : (D-b^2).sqrt<b := Nat.sqrt_lt'.mpr (by omega)
    exact min_eq_right (by omega)
  change (wedge D).card = h*(h-1)/2+_
  rw [card_eq_sum_card_fiberwise maps,sum_congr rfl (fun b hb => column_size (mem_Ioc.mp hb).2),
    ←sum_Ioc_consecutive (height D) (Nat.zero_le h) hr, sum_congr rfl below,triangle,sum_congr rfl above]

/-- Consecutive rational approximations 239/169 and 99/70 to √2 give
a uniform bound on the number of per-column square roots. -/
theorem root_bounds (D : ℕ) :
    let h := (D/2).sqrt
    let C := D.sqrt-h
    70*h < 169*(C+1) ∧ 70*C < 29*h+99 := by
  let h := (D/2).sqrt
  let r := D.sqrt
  have hr : h≤r := Nat.sqrt_le_sqrt (Nat.div_le_self D 2)
  have small : h^2≤D/2 := Nat.sqrt_le' _
  have large : D/2<(h+1)^2 := Nat.lt_succ_sqrt' _
  have lr : r^2≤D := Nat.sqrt_le' _
  have ur : D<(r+1)^2 := Nat.lt_succ_sqrt' _
  have low : (239*h)^2 < (169*(r+1))^2 := by
    have fs : 2*h^2 < (r+1)^2 := by omega
    nlinarith only [fs,Nat.zero_le (h^2)]
  have high : (70*r)^2 < (99*(h+1))^2 := by
    have fs : r^2 < 2*(h+1)^2 := by omega
    nlinarith only [fs,Nat.zero_le (h^2),Nat.zero_le h]
  have lo := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp low
  have hi := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp high
  change 70*h < 169*(r-h+1) ∧ 70*(r-h)<29*h+99
  omega

/-- At every sufficiently large cutoff, this baseline uses strictly
between 41.420% and 41.429% of the individual roots in the smaller-coordinate
formula. The two setup roots are separate from the per-column count. -/
theorem ratio {D : ℕ} (large : 10^6≤(D/2).sqrt) :
    let h := (D/2).sqrt
    let C := D.sqrt-h
    41420*h < 100000*C ∧ 100000*C < 41429*h := by
  obtain ⟨lo,hi⟩ := root_bounds D
  dsimp only at lo hi ⊢
  omega

theorem full_size {D : ℕ} (big : 2^2047≤D) :
    let h := (D/2).sqrt
    let C := D.sqrt-h
    41420*h < 100000*C ∧ 100000*C < 41429*h := by
  apply ratio
  apply Nat.le_sqrt'.mpr
  have bound : 2*(10^6)^2 ≤ (2:ℕ)^2047 := by decide +kernel
  omega

/-- The 62-bit timing control needs 628,983,398 per-column roots. The
triangle subtotal precedes those columns. -/
theorem control :
    let D := 2^62-17
    let h := (D/2).sqrt
    D.sqrt=2147483647 ∧ h=1518500249 ∧ D.sqrt-h=628983398 ∧
      h*(h-1)/2=1152921502347280876 := by
  let D : ℕ := 2^62-17
  have r : D.sqrt=2147483647 := (Nat.eq_sqrt'.mpr ⟨by decide +kernel,by decide +kernel⟩).symm
  have h : (D/2).sqrt=1518500249 := (Nat.eq_sqrt'.mpr ⟨by decide +kernel,by decide +kernel⟩).symm
  change D.sqrt=2147483647 ∧ (D/2).sqrt=1518500249 ∧ D.sqrt-(D/2).sqrt=628983398 ∧ _
  rw [r,h]
  decide +kernel

end PrimeFactors.WedgeColumns
