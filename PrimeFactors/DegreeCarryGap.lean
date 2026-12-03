import PrimeFactors.CubicHasseDegreeGap

/-! The leading term of a Hasse derivative of a polynomial power when
fewer than `p` degree increments remain above the derivative order. -/
namespace PrimeFactors.DegreeCarryGap

open Polynomial
open scoped Polynomial
open private edge from PrimeFactors.CubicHasseDegreeGap
open private carry_test from PrimeFactors.CubicHasseUnitTwistDegree
open private choose_unit from PrimeFactors.TranslatedHasse

/-- Last slot allowed by the remaining width and the first base-p digit. -/
def cap (p k width : ℕ) := min width (p-1-k%p)

/-- The gap at the upper edge reduces the differential equation to one term
on either side. The final index of the derivative may vanish by characteristic. -/
private theorem isolated {K : Type*} [Field K] (F : K[X]) {t h n : ℕ}
    (degree : F.natDegree=t+1) (pos : 0<n) (nonzero : (F^h).coeff n≠0)
    (gap : ∀j,n<j → j≤n+t → (F^h).coeff j=0)
    (last : (F^h).derivative.coeff (n+t)=0) : (n:K)=((t+1:ℕ):K)*(h:K) := by
  let V:=F^h
  have ode : F*V.derivative=C (h:K)*(F.derivative*V) := by
    cases h with
    | zero => simp [V]
    | succ k =>
      dsimp only [V]
      rw [derivative_pow_succ, pow_succ]
      push_cast
      simp only [map_add,map_one]
      ring
  have dg : F.derivative.natDegree≤t := by have :=natDegree_derivative_le F;omega
  have left := edge F V.derivative (k:=n-1) degree.le (by
    intro j lo hi
    by_cases atEnd : j=n+t
    · exact atEnd ▸ last
    rw [coeff_derivative,gap (j+1) (by omega) (by omega),zero_mul])
  have right := edge F.derivative V (k:=n) dg (by intro j lo hi; exact gap j lo hi)
  have eq:=congrArg (fun P : K[X]=>P.coeff (n+t)) ode
  change (F*V.derivative).coeff (n+t)=(C (h:K)*(F.derivative*V)).coeff (n+t) at eq
  rw [show n+t=n-1+(t+1) by omega,left,show n-1+(t+1)=n+t by omega,
    coeff_C_mul,right,coeff_derivative,coeff_derivative,show n-1+1=n by omega] at eq
  have nz : F.coeff (t+1)≠0 := by
    rw [←degree,coeff_natDegree,leadingCoeff_ne_zero];intro z;simp [z] at degree
  apply (mul_left_inj' (mul_ne_zero nz nonzero)).mp
  have index : ((n-1:ℕ):K)+1=(n:K) := by
    simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun m:ℕ=>(m:K)) (show n-1+1=n by omega)
  rw [index] at eq
  push_cast
  linear_combination eq

private theorem slot {p k w j : ℕ} [Fact p.Prime] (V : (ZMod p)[X]) (short : w<p)
    (le : j≤cap p k w) : (hasseDeriv k V).coeff j≠0 ↔ V.coeff (j+k)≠0 := by
  have pp := (Fact.out : p.Prime).pos
  have rem := Nat.mod_lt k pp
  have bounds := le_min_iff.mp le
  rw [hasseDeriv_coeff,mul_ne_zero_iff,and_iff_right ((carry_test (by omega : j<p)).2 (by omega))]

/-- For any order leaving fewer than p slots, the degree is within `d−2` of
the carry cap. The degree-limited edge is reached exactly. The exponent h itself
is unrestricted. -/
theorem near_top {p d h k : ℕ} [Fact p.Prime] (F : (ZMod p)[X]) (deg : F.natDegree=d)
    (two : 2≤d) (lo : k≤d*h) (short : d*h-k<p) (survives : hasseDeriv k (F^h)≠0) :
    let D:=(hasseDeriv k (F^h)).natDegree
    let C:=cap p k (d*h-k)
    D≤C ∧ C≤D+(d-2) ∧ (C=d*h-k → D=C) := by
  let D:=(hasseDeriv k (F^h)).natDegree
  let C:=cap p k (d*h-k)
  have full : (F^h).natDegree=d*h := by rw [natDegree_pow,deg,Nat.mul_comm]
  have top : (hasseDeriv k (F^h)).coeff D≠0 := by simpa [D,coeff_natDegree] using survives
  have bound := HasseShiftDegree.degree_from_carry (F^h) k (by omega)
  rw [full] at bound
  change D≤C at bound
  have highest := (slot (F^h) short bound).mp top
  have cWidth : C≤d*h-k := min_le_left ..
  have terminal (eq : C=d*h-k) : D=C := by
    have lc : (F^h).coeff (C+k)≠0 := by
      rw [show C+k=(F^h).natDegree by omega,coeff_natDegree,leadingCoeff_ne_zero]
      apply pow_ne_zero
      intro z; simp [z] at deg; omega
    exact le_antisymm bound (le_natDegree_of_ne_zero ((slot (F^h) short (j:=C) le_rfl).mpr lc))
  refine ⟨bound,?_,terminal⟩
  by_contra! beyond
  change D+(d-2)<C at beyond
  have notFull : C≠d*h-k := by intro eq;have :=terminal eq;omega
  have carry : C=p-1-k%p := by unfold C cap at notFull ⊢; omega
  have pp := (Fact.out : p.Prime).pos
  have kn : 0<k := by
    by_contra! zero
    have eq : k=0 := by omega
    simp only [eq,Nat.zero_mod, Nat.sub_zero] at carry notFull short
    omega
  have gap (j : ℕ) (low:D+k<j) (high:j≤k+C) : (F^h).coeff j=0 := by
    let i:=j-k
    have idx : i+k=j := by dsimp [i];omega
    have active:=slot (F^h) short (j:=i) (by change i≤C;dsimp [i];omega)
    by_contra nz
    rw [←idx] at nz
    exact (active.mpr nz) (coeff_eq_zero_of_natDegree_lt (by change D < i; dsimp [i]; omega))
  have eq := isolated F (t:=d-1) (by omega) (n:=D+k) (by omega) highest
    (fun j low high=>gap j low (by omega)) (by
      rw [coeff_derivative]
      by_cases enough : D+d≤C
      · rw [gap _ (by omega) (by omega),zero_mul]
      have rem := Nat.mod_lt k pp
      have div := Nat.mod_add_div k p
      have wraps : D+k+(d-1)+1=p*(k/p+1) := by rw [Nat.mul_add,Nat.mul_one];omega
      have z : ((D+k+(d-1)+1:ℕ):ZMod p)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr ⟨_,wraps⟩
      push_cast at z ⊢
      rw [z,mul_zero])
  rw [show d-1+1=d by omega] at eq
  have pos : 0<d*h-(D+k) := by omega
  have below : d*h-(D+k)<p := by omega
  have vanish : ((d*h-(D+k):ℕ):ZMod p)=0 := by
    rw [Nat.cast_sub (by omega),eq,Nat.cast_mul,sub_self]
  exact (Nat.not_dvd_of_pos_of_lt pos below) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp vanish)

/-- The natural order `(d−1)h` leaves width h, giving a gap of at most
`d−2` for every surviving polynomial. -/
theorem degree {p d h : ℕ} [Fact p.Prime] (F : (ZMod p)[X]) (deg : F.natDegree=d)
    (two : 2≤d) (short : h<p) (survives : hasseDeriv ((d-1)*h) (F^h)≠0) :
    let D:=(hasseDeriv ((d-1)*h) (F^h)).natDegree
    let C:=cap p ((d-1)*h) h
    D≤C ∧ C≤D+(d-2) ∧ (C=h → D=h) := by
  have sum : (d-1)*h+h=d*h := by rw [←Nat.succ_mul,show (d-1).succ=d by omega]
  have width : d*h-(d-1)*h=h := by omega
  have result:=near_top F deg two (k:=(d-1)*h) (by omega) (by omega) survives
  rw [width] at result
  exact ⟨result.1,result.2.1,fun e=>(result.2.2 e).trans e⟩

private theorem binomial_coeff {K : Type*} [CommRing K] {d : ℕ} (pos : 0<d) (s i : ℕ) :
    (((X^d+1 : K[X])^s).coeff i) = if d∣i then (s.choose (i/d) : K) else 0 := by
  have expansion : (X^d+1 : K[X])^s = expand K d ((X+1)^s) := by
    rw [map_pow,map_add,expand_X,map_one]
  rw [expansion,coeff_expand pos,coeff_X_add_one_pow]

/-- Sharp family at any degree for which the displayed prime is chosen. The
leading deficit of `X^d+1` is exactly `d−2` even though `s < p`. -/
theorem sharp {p d s : ℕ} [Fact p.Prime] (primeShape : p+1=d*s) (two : 2≤d) (ds : d≤s) :
    let k:=(d-1)*s
    (hasseDeriv k ((X^d+1 : (ZMod p)[X])^s)).degree=((s-d : ℕ) : WithBot ℕ) ∧
      cap p k s=s-2 := by
  classical
  let k:=(d-1)*s
  let F : (ZMod p)[X]:=X^d+1
  have low : k+s=d*s := by dsimp [k];rw [←Nat.succ_mul,show (d-1).succ=d by omega]
  have high : d*(s-1)+d=d*s := by rw [←Nat.mul_succ,show (s-1).succ=s by omega]
  have short : s<p := by nlinarith [Nat.mul_le_mul_right s two]
  have rem : k%p=k := Nat.mod_eq_of_lt (by omega)
  have c : cap p k s=s-2 := by unfold cap;rw [rem];omega
  have fd : F.natDegree=d := by simpa only [F,C_1] using (natDegree_X_pow_add_C (R:=ZMod p) (n:=d) (r:=1))
  have power : (F^s).natDegree=d*s := by rw [natDegree_pow,fd,Nat.mul_comm]
  have bound := HasseShiftDegree.degree_from_carry (F^s) k (by omega)
  rw [power,show d*s-k=s by omega] at bound
  change (hasseDeriv k (F^s)).natDegree ≤ cap p k s at bound
  refine ⟨?_,c⟩
  change (hasseDeriv k (F^s)).degree=((s-d : ℕ) : WithBot ℕ)
  have top : (hasseDeriv k (F^s)).coeff (s-d)≠0 := by
    apply (slot (F^s) short (by rw [c];omega : s-d≤cap p k s)).mpr
    rw [show s-d+k=d*(s-1) by omega]
    dsimp only [F]
    rw [binomial_coeff (by omega),if_pos (dvd_mul_right ..),Nat.mul_div_cancel_left _ (by omega)]
    exact choose_unit short (by omega)
  apply degree_eq_of_le_of_coeff_ne_zero _ top
  apply natDegree_le_iff_degree_le.mp
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases beyond : cap p k s < j
  · exact coeff_eq_zero_of_natDegree_lt (bound.trans_lt beyond)
  have carryFree := slot (F^s) short (j:=j) (k:=k) (by omega)
  by_contra active
  have nonzero := carryFree.mp active
  dsimp only [F] at nonzero
  rw [binomial_coeff (by omega)] at nonzero
  by_cases divides : d∣j+k
  · obtain ⟨v,hv⟩:=divides
    have boundLow : s-1<v := Nat.lt_of_mul_lt_mul_left (by omega : d*(s-1)<d*v)
    have boundHigh : v<s := Nat.lt_of_mul_lt_mul_left (by omega : d*v<d*s)
    omega
  · exact nonzero (if_neg divides)

/-- Quartic equality with a two-slot deficit. -/
theorem quartic : (hasseDeriv 15 ((X^4+1 : (ZMod 19)[X])^5)).degree = (1 : WithBot ℕ) ∧
    cap 19 15 5=3 := by
  letI : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact sharp (p:=19) (d:=4) (s:=5) (by decide) (by decide) (by decide)

end PrimeFactors.DegreeCarryGap
