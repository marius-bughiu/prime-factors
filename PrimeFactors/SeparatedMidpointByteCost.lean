import PrimeFactors.DirectPrefixMidpointCost
import PrimeFactors.WithinResidueSearchFloor

/-! # Remaining midpoint candidates even with the true low midpoint bits

The bounds concern a filter on the midpoint residue alone in a specified
pair of separated factor intervals. The residue can be given for free. -/

namespace PrimeFactors.SeparatedMidpointByteCost

open Finset

/-- In the two separated intervals the search begins at least `t` integers
below the true midpoint. All endpoints here are integer inequalities. -/
theorem midpoint_gap {p q t : ℕ} (po : Odd p) (qo : Odd q) (left : p≤88*t)
    (right : 120*t≤q) (top : q≤128*t) :
    ceilSqrt (p*q)+t≤(p+q)/2 := by
  let m:=(p+q)/2
  let d:=(q-p)/2
  have order : p≤q := by omega
  have square : m^2=p*q+d^2 := (DirectPrefixMidpointCost.true_midpoint po qo order).2
  have large : 16*t≤d := by dsimp [d]; omega
  have small : m≤108*t := by dsimp [m]; omega
  have room : t≤m := by dsimp [m]; omega
  have add : m-t+t=m := Nat.sub_add_cancel room
  have bound : p*q≤(m-t)^2 := by
    nlinarith only [square,Nat.pow_le_pow_left large 2,Nat.mul_le_mul_right t small,
      congrArg (fun x : ℕ=>x^2) add,Nat.mul_le_mul_right t add.le]
  have start:=ceilSqrt_le_iff.mpr bound
  change ceilSqrt (p*q)+t≤m
  omega

/-- Every midpoint in this set agrees with the actual midpoint modulo 128. -/
noncomputable def survivors (p q : ℕ) : Finset ℕ :=
  let m:=(p+q)/2
  (Icc (ceilSqrt (p*q)) m).filter fun z=>z%128=m%128

/-- The surviving midpoints are exactly the progression descending by 128
from the true midpoint. Endpoints are included. -/
theorem exact_count {p q : ℕ} (start : ceilSqrt (p*q)≤(p+q)/2) :
    (survivors p q).card=((p+q)/2-ceilSqrt (p*q))/128+1 := by
  let m:=(p+q)/2
  let lo:=ceilSqrt (p*q)
  let indices:=range ((m-lo)/128+1)
  let f:=fun i : ℕ=>m-128*i
  change lo≤m at start
  have room (i : ℕ) (h : i∈indices) : 128*i≤m-lo := by
    have hi : i<(m-lo)/128+1:=mem_range.mp h
    omega
  have inj : Set.InjOn f ↑indices := by
    intro i hi j hj eq
    have a:=room i hi; have b:=room j hj
    change m-128*i=m-128*j at eq
    omega
  have allRows : indices.image f=survivors p q := by
    ext z
    change z∈indices.image f ↔ z∈(Icc lo m).filter (fun x=>x%128=m%128)
    rw [mem_image,mem_filter,mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have h:=room i hi
      dsimp [f]; omega
    · rintro ⟨⟨low,high⟩,same⟩
      refine ⟨(m-z)/128,mem_range.mpr ?_,?_⟩
      · omega
      · dsimp [f]; omega
  rw [←allRows,card_image_of_injOn inj,card_range]

/-- A lower bound on the initial gap also gives a lower bound on the
surviving conventional midpoint classes. -/
theorem surviving_count {p q t : ℕ} (gap : ceilSqrt (p*q)+t≤(p+q)/2) :
    t/128+1≤(survivors p q).card := by
  rw [exact_count (by omega)]
  omega

set_option exponentiation.threshold 4096 in
/-- With `X=2^1020`, the subintervals `(10X,11X]` and `(15X,16X)`
lie in the balanced 2,048-bit regime. Even the *unoriented* midpoint
residue supplied for free leaves more than 2^1010 candidates. -/
theorem full_width {p q : ℕ} (po : Odd p) (qo : Odd q)
    (bottom : 10*2^1020<p) (left : p≤11*2^1020)
    (right : 15*2^1020<q) (top : q<16*2^1020) :
    2^2047≤p*q ∧ p*q<2^2048 ∧ 2^1010<(survivors p q).card := by
  have raw:=midpoint_gap (t:=2^1017) po qo (by omega) (by omega) (by omega)
  have count:=surviving_count raw
  have lower:=Nat.mul_le_mul bottom.le right.le
  have upper:=Nat.mul_le_mul left top.le
  omega

set_option exponentiation.threshold 4096 in
/-- A scan that keeps all midpoints with the correct `k` low bits and has
at most `2^b` survivors on these separated intervals needs `k+b≥1018`. -/
theorem required_bits {p q k b : ℕ} (po : Odd p) (qo : Odd q)
    (left : p≤11*2^1020) (right : 15*2^1020<q) (top : q<16*2^1020)
    (visits : Finset ℕ)
    (keep : WithinResidueSearchFloor.Covers visits (2^k) (ceilSqrt (p*q)) ((p+q)/2))
    (budget : visits.card≤2^b) : 1018≤b+k := by
  have raw:=midpoint_gap (t:=2^1017) po qo (by omega) (by omega) (by omega)
  have pos : 0<2^k := by positivity
  have count:=WithinResidueSearchFloor.prefix_floor pos (by omega) keep
  have small : ((p+q)/2-ceilSqrt (p*q))/2^k<2^b := by omega
  have wide:=(Nat.div_lt_iff_lt_mul pos).mp small
  rw [←pow_add] at wide
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  exact lt_of_le_of_lt (by omega : 2^1017≤(p+q)/2-ceilSqrt (p*q)) wide

/-- An existing 30-bit certified fixture has 526 consecutive midpoint
candidates. Exactly five agree with the true midpoint modulo 128. -/
theorem example_30 : (survivors 20347 30643).card=5 := by
  have root : ceilSqrt (20347*30643)=24970 := by
    apply le_antisymm (ceilSqrt_le_iff.mpr (by decide))
    by_contra! h
    have bad:=ceilSqrt_le_iff.mp (show ceilSqrt (20347*30643)≤24969 by omega)
    omega
  rw [exact_count (by rw [root]; decide),root]

end PrimeFactors.SeparatedMidpointByteCost
