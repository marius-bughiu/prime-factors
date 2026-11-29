import PrimeFactors.DivisorPrefixModFour

/-! # Counting the strict circle sector by grouped hyperbola rows

Jacobi identifies the full quarter disk with the divisor sum of the character
modulo four. The elementary hyperbola decomposition below only needs floors
at denominators up to the square root, with periodic weights of period four.
-/

namespace PrimeFactors.WedgeCharacterHyperbola

open Finset DivisorPrefixModFour
open private PrimeFactors.DivisorPrefixModFour.character_quarter from PrimeFactors.DivisorPrefixModFour

/-- Summatory character through the endpoint. -/
def axis (x : ℕ) : ℤ := ((x+3)/4:ℕ)-((x+1)/4:ℕ)

private theorem axis_total (D : ℕ) : (∑ n∈Icc 1 D,ZMod.χ₄ n)=axis D := by
  induction D with
  | zero => decide +kernel
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega : 1≤d+1),ih,ZMod.χ₄_nat_eq_if_mod_four]
    simp only [axis]
    split_ifs <;> omega

private theorem columns (D : ℕ) :
    characterPrefix D=∑ x∈Ioc 0 D,ZMod.χ₄ x*(D/x:ℕ) := by
  have divisors (n : ℕ) (hn : n∈Icc 1 D) :
      characterSum n=∑ d∈Ioc 0 D, if d∣n then ZMod.χ₄ d else 0 := by
    obtain ⟨np,nd⟩ := mem_Icc.mp hn
    have eq : (Ioc 0 D).filter (fun d => d∣n)=n.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,by omega⟩,fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 np,(Nat.le_of_dvd np h.1).trans nd⟩,h.1⟩⟩
    rw [←sum_filter,eq,characterSum]
  rw [characterPrefix,sum_congr rfl divisors,sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [←sum_filter,Nat.Icc_succ_left 0 D,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div,mul_comm]

/-- A hyperbola row consists of a signed multiple of the quotient and one
periodic evaluation of that quotient. -/
noncomputable def row (D x : ℕ) : ℤ := ZMod.χ₄ x * (D/x:ℕ) + axis (D/x)

private theorem high_bound {D x : ℕ} (larger : D.sqrt<x) : D/x≤D.sqrt := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<x)).mpr
  exact (Nat.lt_succ_sqrt D).trans_le (Nat.mul_le_mul_left _ larger)

private theorem long_rows (D : ℕ) :
    (∑ x∈Ioc D.sqrt D,ZMod.χ₄ x*(D/x:ℕ)) =
      ∑ k∈Ioc 0 D.sqrt,(axis (D/k)-axis D.sqrt) := by
  have entry (x : ℕ) (hx : x∈Ioc D.sqrt D) :
      ZMod.χ₄ x*(D/x:ℕ)=∑ k∈Ioc 0 D.sqrt,if k≤D/x then ZMod.χ₄ x else 0 := by
    have bound := high_bound (mem_Ioc.mp hx).1
    have eq : (Ioc 0 D.sqrt).filter (fun k => k≤D/x)=Ioc 0 (D/x) := by
      ext k; simp only [mem_filter,mem_Ioc]; omega
    rw [←sum_filter,eq,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm]
  rw [sum_congr rfl entry,sum_comm]
  apply sum_congr rfl
  intro k hk
  obtain ⟨kp,small⟩ := mem_Ioc.mp hk
  have upper : D.sqrt≤D/k := (Nat.le_div_iff_mul_le kp).mpr
    ((Nat.mul_le_mul_left _ small).trans (Nat.sqrt_le D))
  have eq : (Ioc D.sqrt D).filter (fun x => k≤D/x)=Ioc D.sqrt (D/k) := by
    ext x
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨lo,_⟩,fit⟩
      exact ⟨lo,(Nat.le_div_iff_mul_le kp).mpr (by simpa only [mul_comm] using
        (Nat.le_div_iff_mul_le (by omega : 0<x)).mp fit)⟩
    · rintro ⟨lo,fit⟩
      exact ⟨⟨lo,fit.trans (Nat.div_le_self D k)⟩,(Nat.le_div_iff_mul_le (by omega : 0<x)).mpr
        (by simpa only [mul_comm] using (Nat.le_div_iff_mul_le kp).mp fit)⟩
  rw [←sum_filter,eq,←axis_total,←axis_total,Nat.Icc_succ_left 0 _,Nat.Icc_succ_left 0 _]
  exact eq_sub_of_add_eq' (sum_Ioc_consecutive (fun n => ZMod.χ₄ n) (Nat.zero_le _) upper)

/-- Exact character prefix from the two short sides, subtracting their overlap. -/
theorem short_sides (D : ℕ) :
    characterPrefix D=(∑ x∈Ioc 0 D.sqrt,row D x)-D.sqrt*axis D.sqrt := by
  have split := sum_Ioc_consecutive (fun x => ZMod.χ₄ x*(D/x:ℕ)) (Nat.zero_le _) (Nat.sqrt_le_self D)
  rw [columns,←split,long_rows]
  simp only [row,sum_add_distrib,sum_sub_distrib,sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]
  ring

/-- Recover the entire integer wedge count after two square roots and the
character-weighted hyperbola sum. The only geometric premise is Jacobi. -/
theorem entire_wedge (jacobi : JacobiTwoSquares) (D : ℕ) :
    2*((wedge D).card:ℤ)=
      (∑ x∈Ioc 0 D.sqrt,row D x)-D.sqrt*axis D.sqrt-D.sqrt-(D/2).sqrt := by
  rw [←short_sides,PrimeFactors.DivisorPrefixModFour.character_quarter jacobi,quarter_wedge]
  push_cast
  ring

end PrimeFactors.WedgeCharacterHyperbola
