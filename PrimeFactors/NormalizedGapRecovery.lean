import PrimeFactors.FloorSquareShift
import Mathlib.Data.ZMod.Basic

/-! # Recovering scales from two supplied normalized gaps

Write each positive gap below `M=2^h-1` as a power of two times an odd
shape. Different gap valuations reveal the smaller scale in `N-1`.
Equal valuations give a quadratic in their shared scale. The statements
use supplied shapes without a sparsity hypothesis or a shape search. -/

namespace PrimeFactors.NormalizedGapRecovery

/-- This evaluates by a gcd against the largest power of two at most N-1. -/
def lowScale (N : ℕ) := FloorSquareShift.twoPart (N-1)

/-- At unequal scales the larger gap contributes zero at the first differing bit. -/
theorem unequal_mod {p q h i j A B : ℕ} (ij : i<j) (width : j≤h) (odd : Odd A)
    (left : p+1+2^i*A=2^h) (right : q+1+2^j*B=2^h) :
    p*q ≡ 1+2^i [MOD 2^(i+1)] := by
  let R := ZMod (2^(i+1))
  have zero {k : ℕ} (above : i+1≤k) : (2:R)^k=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (ZMod.natCast_zmod_eq_zero_iff_dvd (2^k) (2^(i+1))).mpr (pow_dvd_pow 2 above)
  have twice : (2:R)^i*2=0 := by rw [←pow_succ]; exact zero le_rfl
  have scaled : (2:R)^i*(A:R)=(2:R)^i := by
    obtain ⟨k,eq⟩ := odd
    rw [eq]
    push_cast
    linear_combination (k:R)*twice
  have pe := congrArg (fun z : ℕ => (z:R)) left
  have qe := congrArg (fun z : ℕ => (z:R)) right
  push_cast at pe qe
  rw [zero (ij.trans_le width),scaled] at pe
  rw [zero ij,zero (ij.trans_le width),zero_mul,add_zero] at qe
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  change (((p*q:ℕ):R))=(((1+2^i:ℕ):R))
  push_cast
  rw [show (p:R)= -1-(2:R)^i by linear_combination pe,
    show (q:R)= -1 by linear_combination qe]
  ring

private theorem decompose {N i : ℕ} (positive : 0<N) (value : N ≡ 1+2^i [MOD 2^(i+1)]) :
    ∃ t, Odd t ∧ N-1=t*2^i := by
  have reduced : N-1 ≡ 2^i [MOD 2^(i+1)] :=
    Nat.ModEq.add_left_cancel' 1 (by rwa [Nat.add_comm 1 (N-1),Nat.sub_add_cancel positive])
  have lower : 2^i<2^(i+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have remainder : (N-1)%2^(i+1)=2^i :=
    (show (N-1)%2^(i+1)=(2^i)%2^(i+1) from reduced).trans (Nat.mod_eq_of_lt lower)
  let k := (N-1)/2^(i+1)
  have divided := Nat.mod_add_div (N-1) (2^(i+1))
  rw [remainder] at divided
  refine ⟨2*k+1,⟨k,by omega⟩,?_⟩
  calc
    N-1 = 2^i+2^(i+1)*k := divided.symm
    _ = _ := by rw [pow_succ]; ring

/-- The smaller valuation and its dyadic scale both have public readouts. -/
theorem unequal_scale {p q h i j A B : ℕ} (pp : 0<p) (qp : 0<q) (ij : i<j)
    (width : j≤h) (odd : Odd A) (left : p+1+2^i*A=2^h) (right : q+1+2^j*B=2^h) :
    (p*q-1).factorization 2=i ∧ lowScale (p*q)=2^i := by
  obtain ⟨t,ot,fac⟩ := decompose (Nat.mul_pos pp qp) (unequal_mod ij width odd left right)
  have oddPart := Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp ot.coprime_two_left)
  constructor
  · rw [fac,Nat.factorization_mul ot.pos.ne' (by positivity),Finsupp.add_apply,oddPart,Nat.factorization_pow]
    simp [Nat.prime_two.factorization_self]
  · rw [lowScale,fac,FloorSquareShift.twoPart_odd_mul _ ot]

/-- The absolute difference ensures the discriminant is symmetric even on naturals. -/
def discriminant (M N A B : ℕ) := M^2*((A:ℤ)-(B:ℤ)).natAbs^2+4*A*B*N

def quadraticScale (M N A B : ℕ) := (M*(A+B)-(discriminant M N A B).sqrt)/(2*A*B)

theorem quadraticScale_swap (M N A B : ℕ) : quadraticScale M N A B=quadraticScale M N B A := by
  have absEq : ((A:ℤ)-(B:ℤ)).natAbs=((B:ℤ)-(A:ℤ)).natAbs := by
    rw [←Int.natAbs_neg ((A:ℤ)-(B:ℤ)),neg_sub]
  unfold quadraticScale discriminant
  rw [absEq,Nat.add_comm A B,show 4*A*B=4*B*A by ring,show 2*A*B=2*B*A by ring]

/-- The square root is Bp+Aq. Positivity identifies the root's sign without
selecting an order on the two shapes. -/
theorem exact_root {M p q t A B : ℕ} (left : p+t*A=M) (right : q+t*B=M) :
    (discriminant M (p*q) A B).sqrt=B*p+A*q := by
  have sq : discriminant M (p*q) A B=(B*p+A*q)^2 := by
    unfold discriminant
    zify
    rw [sq_abs]
    have pe := congrArg (fun z : ℕ => (z:ℤ)) left
    have qe := congrArg (fun z : ℕ => (z:ℤ)) right
    push_cast at pe qe
    rw [show (p:ℤ)=M-t*A by linarith only [pe],show (q:ℤ)=M-t*B by linarith only [qe]]
    ring
  rw [sq,Nat.sqrt_eq']

private theorem balance {M p q t A B : ℕ} (left : p+t*A=M) (right : q+t*B=M) :
    M*(A+B)=2*A*B*t+(B*p+A*q) := by
  nlinarith only [congrArg (fun z => z*B) left,congrArg (fun z => z*A) right]

theorem signed_root {M p q t A B : ℕ} (pp : 0<p) (qp : 0<q) (ap : 0<A) (bp : 0<B)
    (left : p+t*A=M) (right : q+t*B=M) :
    (discriminant M (p*q) A B).sqrt=M*(A+B)-2*A*B*t ∧ 0<(discriminant M (p*q) A B).sqrt := by
  rw [exact_root left right]
  exact ⟨by rw [balance left right,Nat.add_sub_cancel_left],by positivity⟩

/-- For a common scale the integer square root and the division are exact. -/
theorem equal_scale {M p q t A B : ℕ} (ap : 0<A) (bp : 0<B)
    (left : p+t*A=M) (right : q+t*B=M) : quadraticScale M (p*q) A B=t := by
  unfold quadraticScale
  rw [exact_root left right]
  rw [balance left right,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by positivity)]

/-- Trying each supplied shape at the public low scale recovers a factor for
unequal valuations. A common valuation gives both factors from the quadratic. -/
theorem recovers {p q h i j A B : ℕ} (pp : 0<p) (qp : 0<q)
    (wi : i<h) (wj : j<h) (oa : Odd A) (ob : Odd B)
    (left : p+1+2^i*A=2^h) (right : q+1+2^j*B=2^h) :
    let M := 2^h-1
    let N := p*q
    (i < j ∧ M - lowScale N * A = p) ∨ (j < i ∧ M - lowScale N * B = q) ∨
      (i = j ∧ M - quadraticScale M N A B * A = p ∧ M - quadraticScale M N A B * B = q) := by
  dsimp only
  rcases lt_trichotomy i j with ij|rfl|ji
  · rw [(unequal_scale pp qp ij wj.le oa left right).2]
    exact Or.inl ⟨ij,by omega⟩
  · have s := equal_scale oa.pos ob.pos (show p+2^i*A=2^h-1 by omega)
      (show q+2^i*B=2^h-1 by omega)
    rw [s]
    exact Or.inr (Or.inr ⟨rfl,by omega,by omega⟩)
  · have s := (unequal_scale qp pp ji wi.le ob right left).2
    rw [Nat.mul_comm q p] at s
    rw [s]
    exact Or.inr (Or.inl ⟨ji,by omega⟩)

/-- The two unequal gaps are 2×13 and 4×7. The equal-scale product uses
4×11 and 4×7; its quadratic readout remains four after exchanging shapes. -/
theorem control : lowScale 51983=2 ∧ 255-lowScale 51983*13=229 ∧ 229*227=51983 ∧
    lowScale 47897=8 ∧ (discriminant 255 47897 11 7).sqrt=3974 ∧
    quadraticScale 255 47897 11 7=4 ∧ quadraticScale 255 47897 7 11=4 ∧ 211*227=47897 := by
  have first : lowScale 51983=2 := by
    rw [lowScale,show 51983-1=25991*2^1 by decide,FloorSquareShift.twoPart_odd_mul 1 (by decide : Odd 25991)]
    decide
  have second : lowScale 47897=8 := by
    rw [lowScale,show 47897-1=5987*2^3 by decide,FloorSquareShift.twoPart_odd_mul 3 (by decide : Odd 5987)]
    decide
  have left : 211+4*11=255 := by decide
  have right : 227+4*7=255 := by decide
  have root := exact_root left right
  have scale := equal_scale (by decide : 0<11) (by decide : 0<7) left right
  change (discriminant 255 47897 11 7).sqrt=3974 at root
  change quadraticScale 255 47897 11 7=4 at scale
  rw [first,second,root,quadraticScale_swap 255 47897 7 11,scale]
  decide

end PrimeFactors.NormalizedGapRecovery
