import Mathlib.Data.Nat.Log
import PrimeFactors.CubicHasseNodalDegree

/-! Product-dependent orders separating the two nodal local degrees. -/
namespace PrimeFactors.CubicHasseNodalOrderMenu

open Finset
open CubicHasseNodalDegree (smaller larger)

def anchor (N : ℕ) := (N / 6).sqrt

noncomputable def menu (N : ℕ) : Finset ℕ :=
  let A := anchor N
  insert (A + 1) (insert A ((range (Nat.log 7 A + 1)).image (fun j => A - 7^j)))

/-- The order lies strictly above one local degree. At the other prime the
residual degree is strictly below one quarter of the characteristic. -/
def Separates (p q r : ℕ) :=
  (smaller p q < r ∧ r ≤ larger p q ∧ 4*(larger p q-r) < q) ∨
  (larger p q < r ∧ r ≤ smaller p q ∧ 4*(smaller p q-r) < p)

private theorem anchor_low (N : ℕ) : 6*(anchor N)^2 ≤ N := by
  have h := Nat.sqrt_le' (N/6)
  unfold anchor
  omega

private theorem anchor_high (N : ℕ) : N < 6*(anchor N+1)^2 := by
  have h := Nat.lt_succ_sqrt' (N/6)
  rw [Nat.succ_eq_add_one] at h
  unfold anchor
  omega

private lemma power_mem {N j : ℕ} (bound : 7^j ≤ anchor N) : anchor N - 7^j ∈ menu N := by
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨j, mem_range.mpr (by have := Nat.le_log_of_pow_le (by decide : 1<7) bound; omega), rfl⟩

/-- In the lower ratio band one order suffices. -/
theorem lower_band {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p < q) (side : 2*q < 3*p) :
    Separates p q (anchor (p*q)+1) := by
  obtain ⟨m, hp⟩ := po
  obtain ⟨k, hq⟩ := qo
  let A := anchor (p*q)
  have low : 6*A^2 ≤ p*q := anchor_low _
  have high : p*q < 6*(A+1)^2 := anchor_high _
  have A_le : A ≤ m := by
    by_contra! h
    have bound := Nat.mul_le_mul_left p (show 2*q ≤ 3*p from by omega)
    nlinarith [Nat.pow_le_pow_left (show m+1 ≤ A by omega) 2]
  have afterGap : q-p ≤ A := by
    have mult : 0 ≤ (3*(q:ℤ)-2*p)*(3*(p:ℤ)-2*q) := mul_nonneg (by omega) (by omega)
    have identity : 6*(q-p)^2 ≤ p*q := by
      zify [show p≤q by omega]
      nlinarith
    exact Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide : 0<6)).mpr (by nlinarith))
  have width : q < 3*(A+1) := by
    apply Nat.lt_of_not_ge
    intro opposition
    have r := Nat.mul_le_mul_left q (show 2*q ≤ 3*p by omega)
    have squares := Nat.pow_le_pow_left opposition 2
    nlinarith only [r, high, squares]
  right
  change larger p q < A+1 ∧ A+1 ≤ smaller p q ∧ 4*(smaller p q-(A+1))<p
  unfold larger smaller
  omega

/-- The gap parameters used by both the unscaled and scaled menus. -/
theorem upper_geometry {p q : ℕ} (po : Odd p) (band : q < 2*p) (side : 3*p+1 < 2*q) :
    ∃ m t n : ℕ, p=2*m+1 ∧ q=3*m+t+2 ∧ 0<t ∧ t≤m ∧
      smaller p q=m-t ∧ larger p q=m ∧ anchor (p*q)=m+n ∧ 6*n≤t+3 := by
  obtain ⟨m, hp⟩ := po
  let t := q-(3*m+2)
  have tq : q = 3*m+t+2 := by dsimp [t]; omega
  have pos : 0 < t := by omega
  have tm : t ≤ m := by omega
  have degrees : smaller p q = m-t ∧ larger p q = m := by unfold smaller larger; omega
  let A := anchor (p*q)
  have cap : 6*A^2 ≤ p*q := anchor_low _
  have le : m ≤ A := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le (by decide : 0<6)).mpr
    rw [hp,tq]; nlinarith
  let n := A-m
  have Aeq : A = m+n := by dsimp [n]; omega
  have six : 6*n ≤ t+3 := by
    by_contra! contra
    have prod := Nat.mul_le_mul_left (2*m) (show t+4 ≤ 6*n by omega)
    rw [Aeq,hp,tq] at cap
    nlinarith [Nat.mul_le_mul_left n (show 1≤n by omega)]
  exact ⟨m,t,n,hp,tq,pos,tm,degrees.1,degrees.2,Aeq,six⟩

/-- A base-seven offset catches the upper ratio band, apart from the one
integer tie. -/
theorem upper_band {p q : ℕ} (po : Odd p) (band : q < 2*p) (side : 3*p+1 < 2*q) :
    ∃ r ∈ menu (p*q), Separates p q r := by
  obtain ⟨m,t,n,hp,tq,pos,tm,left,right,Aeq,six⟩ := upper_geometry po band side
  let A:=anchor (p*q)
  change A=m+n at Aeq
  have useOffset (b : ℕ) (mem : A-b ∈ menu (p*q)) (lo : n ≤ b) (hi : b < n+t) :
      ∃ r ∈ menu (p*q), Separates p q r := by
    refine ⟨A-b,mem,Or.inl ?_⟩
    rw [left,right]
    omega
  by_cases zero : n=0
  · apply useOffset 0
    · simp [A,menu]
    · omega
    · omega
  by_cases one : n=1
  · apply useOffset 1
    · simpa only [pow_zero] using power_mem (N:=p*q) (j:=0) (by change 7^0≤A; simp only [pow_zero]; omega)
    · omega
    · omega
  let j := Nat.log 7 (n-1)+1
  have lo : n ≤ 7^j := by have := Nat.lt_pow_succ_log_self (by decide : 1<7) (n-1); dsimp [j]; omega
  have step := Nat.pow_log_le_self 7 (show n-1≠0 by omega)
  have top : 7^j ≤ 7*(n-1) := by dsimp [j];rw [pow_succ]; omega
  apply useOffset (7^j) (power_mem (by change 7^j≤A; omega)) lo
  omega

/-- The sole excluded case is detected by one weighted Fermat square. -/
theorem tie_square {p q : ℕ} (tie : 2*q=3*p+1) : 24*(p*q)+1=(3*p+2*q)^2 := by
  nlinarith [congrArg (fun x : ℕ=>x^2) tie, congrArg (fun x : ℕ=>3*p*x) tie]

/-- At every other balanced odd pair one of the public orders separates. -/
theorem covers {p q : ℕ} (po : Odd p) (qo : Odd q) (lt : p < q) (band : q < 2*p) :
    2*q=3*p+1 ∨ ∃ r ∈ menu (p*q), Separates p q r := by
  rcases lt_or_ge (2*q) (3*p) with side | side
  · exact Or.inr ⟨_,mem_insert_self ..,lower_band po qo lt side⟩
  by_cases tie : 2*q=3*p+1
  · exact Or.inl tie
  · right
    apply upper_band po band
    obtain ⟨m,hm⟩:=po
    omega

theorem size (N : ℕ) : (menu N).card ≤ Nat.log 7 (anchor N)+3 := by
  let A:=anchor N
  let S:=(range (Nat.log 7 A+1)).image (fun j=>A-7^j)
  have b:S.card≤Nat.log 7 A+1 := card_image_le.trans_eq (card_range _)
  change (insert (A+1) (insert A S)).card ≤ Nat.log 7 A+3
  have i := card_insert_le A S
  have j := card_insert_le (A+1) (insert A S)
  omega

/-- Applies to every positive 2,048-bit input and smaller widths. -/
theorem size_2048 {N : ℕ} (width : N < 2^2048) : (menu N).card ≤ 367 := by
  by_cases zero : anchor N=0
  · simpa [zero] using (size N).trans (by simp [zero])
  have sq : (anchor N)^2 ≤ N := by have := anchor_low N; omega
  have lt : anchor N < 7^365 := by
    by_contra! ge
    have power := Nat.pow_le_pow_left ge 2
    have scale : 2^2048 < (7^365)^2 := by decide +kernel
    omega
  have logr := Nat.log_lt_of_lt_pow zero lt
  exact (size N).trans (by omega)

end PrimeFactors.CubicHasseNodalOrderMenu
