import PrimeFactors.QuotientStripTwoHits
import Mathlib.Data.Nat.Dist

/-!
# Overlap of two allocation intervals at a fixed real product

Two distinct reduced weight pairs can pass the Lehman height test at the
same positive real factor coordinates exactly when their determinant has
absolute value one and the product of the mediant coordinates exceeds the
multiplier cap. At the mediant ratio the magnitudes of the two signed gaps
are equal. This choice realizes the overlap for every positive product.
-/

namespace PrimeFactors.QuotientStripRatioOverlap

open QuotientStripRealFirst QuotientStripTwoHits

/-- Product of the mediant numerator and denominator before reduction. -/
def mediantWeight (A B : Pair) : ℕ := (A.1+B.1)*(A.2+B.2)

private theorem unit_iff {s t : ℕ} : Nat.dist s t=1 ↔ s+1=t ∨ t+1=s := by
  rcases le_total s t with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    omega

private theorem det_abs {A B : Pair} (unit : Nat.dist (A.1*B.2) (A.2*B.1)=1) :
    |(A.1:ℝ)*B.2-(A.2:ℝ)*B.1|=1 := by
  rcases unit_iff.mp unit with neg|pos
  · have h : (A.1:ℝ)*B.2+1=A.2*B.1 := by exact_mod_cast neg
    rw [show (A.1:ℝ)*B.2-A.2*B.1 = -1 by linarith only [h]]
    norm_num
  · have h : (A.2:ℝ)*B.1+1=A.1*B.2 := by exact_mod_cast pos
    rw [show (A.1:ℝ)*B.2-A.2*B.1 = 1 by linarith only [h],abs_one]

private theorem linear_bound (w z e f : ℝ) (wp : 0≤w) (zp : 0≤z) :
    |w*e-z*f|≤(w+z)*max |e| |f| := by
  calc |w*e-z*f| = |w*e+ -(z*f)| := by rw [sub_eq_add_neg]
       _ ≤ |w*e|+|-(z*f)| := abs_add_le _ _
       _ = w*|e|+z*|f| := by rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg wp,abs_of_nonneg zp]
       _ ≤ w*max |e| |f|+z*max |e| |f| := add_le_add
         (mul_le_mul_of_nonneg_left (le_max_left ..) wp)
         (mul_le_mul_of_nonneg_left (le_max_right ..) zp)
       _ = _ := by ring

/-- For determinant one, the larger squared gap is at least the product
divided by the mediant weight whenever the mediant weight is positive.
The multiplication form includes zero coordinates. -/
theorem minimax_lower {x y : ℝ} {A B : Pair} (xp : 0≤x) (yp : 0≤y)
    (unit : Nat.dist (A.1*B.2) (A.2*B.1)=1) :
    x*y ≤ (mediantWeight A B:ℝ)*(max |gap x y A| |gap x y B|)^2 := by
  let D := (A.1:ℝ)*B.2-A.2*B.1
  let g := max |gap x y A| |gap x y B|
  have de : |D|=1 := det_abs unit
  have xo : (B.2:ℝ)*gap x y A-A.2*gap x y B=D*x := by unfold gap D; ring
  have yo : (B.1:ℝ)*gap x y A-A.1*gap x y B=D*y := by unfold gap D; ring
  have xb := linear_bound (B.2:ℝ) A.2 (gap x y A) (gap x y B) (by positivity) (by positivity)
  have yb := linear_bound (B.1:ℝ) A.1 (gap x y A) (gap x y B) (by positivity) (by positivity)
  rw [xo,abs_mul,de,one_mul,abs_of_nonneg xp] at xb
  rw [yo,abs_mul,de,one_mul,abs_of_nonneg yp] at yb
  change x≤((B.2:ℝ)+A.2)*g at xb
  change y≤((B.1:ℝ)+A.1)*g at yb
  have bound := mul_le_mul xb yb yp (xp.trans xb)
  calc x*y ≤ _ := bound
       _ = (mediantWeight A B:ℝ)*g^2 := by unfold mediantWeight; push_cast; ring

private theorem cap_exceeded {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B)
    (unit : Nat.dist (A.1*B.2) (A.2*B.1)=1) : r<mediantWeight A B := by
  have np := mul_pos xp yp
  have rp := (Nat.mul_pos okA.1 okA.2.1).trans_le okA.2.2.1
  have bound (C : Pair) (ok : Accept x y r C) : |gap x y C|^2<x*y/r := by
    rw [sq_abs]
    exact ok.2.2.2.trans_lt (gap_lt_div np rp (Nat.mul_pos ok.1 ok.2.1))
  let g := max |gap x y A| |gap x y B|
  have small : g^2<x*y/r := by
    rcases le_total |gap x y A| |gap x y B| with h|h
    · simpa only [g,max_eq_right h] using bound B okB
    · simpa only [g,max_eq_left h] using bound A okA
  have sharp := (lt_div_iff₀ (by exact_mod_cast rp : (0:ℝ)<r)).mp small
  have lower := minimax_lower xp.le yp.le unit
  by_contra! fits
  have no := mul_le_mul_of_nonneg_right (show (mediantWeight A B:ℝ)≤r by exact_mod_cast fits) (sq_nonneg g)
  exact (not_lt_of_ge (lower.trans no)) (by simpa only [mul_comm (g^2)] using sharp)

private theorem base_strict {N : ℝ} {r h : ℕ} (np : 0<N) (hp : 0<h) :
    N/((r:ℝ)+1)<gapLimit N r h := by
  have hpos : 0<(h:ℝ) := by exact_mod_cast hp
  have sp : 0<(r:ℝ)+1 := by positivity
  unfold gapLimit
  apply (div_lt_div_iff₀ sp (by positivity)).mpr
  nlinarith only [mul_pos np sp]

/-- At the mediant the gaps have equal magnitude. Both lie strictly within
their exact allowances, including at the smallest permitted mediant weight
`r+1`. The explicit ratio also locates this witness between the two slopes. -/
theorem mediant_witness {N : ℝ} {r : ℕ} {A B : Pair} (np : 0<N)
    (ap : 0<A.1) (bp : 0<A.2) (up : 0<B.1) (vp : 0<B.2)
    (unit : Nat.dist (A.1*B.2) (A.2*B.1)=1) (over : r<mediantWeight A B) :
    let c := Real.sqrt (N/(mediantWeight A B:ℝ))
    let x := ((A.2:ℝ)+B.2)*c
    let y := ((A.1:ℝ)+B.1)*c
    0<x ∧ 0<y ∧ x*y=N ∧ y/x=((A.1:ℝ)+B.1)/((A.2:ℝ)+B.2) ∧
      |gap x y A|=c ∧ |gap x y B|=c ∧
      (gap x y A)^2<gapLimit N r (A.1*A.2) ∧ (gap x y B)^2<gapLimit N r (B.1*B.2) := by
  let M := mediantWeight A B
  let c := Real.sqrt (N/(M:ℝ))
  let x := ((A.2:ℝ)+B.2)*c
  let y := ((A.1:ℝ)+B.1)*c
  have mp : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_le r).trans_lt over
  have cp : 0<c := Real.sqrt_pos.mpr (div_pos np mp)
  have sq : c^2=N/M := Real.sq_sqrt (div_nonneg np.le mp.le)
  have den : 0<(A.2:ℝ)+B.2 := by positivity
  have xp : 0<x := mul_pos den cp
  have yp : 0<y := by dsimp [y]; positivity
  have prod : x*y=N := calc
    x*y=(M:ℝ)*c^2 := by dsimp [x,y,M,mediantWeight]; push_cast; ring
    _=N := by rw [sq]; exact mul_div_cancel₀ _ mp.ne'
  have rat : y/x=((A.1:ℝ)+B.1)/((A.2:ℝ)+B.2) :=
    (div_eq_div_iff xp.ne' den.ne').mpr (by dsimp [x,y]; ring)
  let D := (A.1:ℝ)*B.2-A.2*B.1
  have de : |D|=1 := det_abs unit
  have ga : gap x y A = D*c := by dsimp [gap,x,y,D]; ring
  have gb : gap x y B = -(D*c) := by dsimp [gap,x,y,D]; ring
  have atA : |gap x y A|=c := by rw [ga,abs_mul,de,one_mul,abs_of_nonneg cp.le]
  have atB : |gap x y B|=c := by rw [gb,abs_neg,abs_mul,de,one_mul,abs_of_nonneg cp.le]
  have le : (r:ℝ)+1 ≤ M := by exact_mod_cast over
  have base := div_le_div_of_nonneg_left np.le (show (0:ℝ)<r+1 by positivity) le
  refine ⟨xp,yp,prod,rat,atA,atB,?_,?_⟩
  · rw [←sq_abs,atA,sq]
    exact base.trans_lt (base_strict np (Nat.mul_pos ap bp))
  · rw [←sq_abs,atB,sq]
    exact base.trans_lt (base_strict np (Nat.mul_pos up vp))

private theorem accept_of_gap {N x y : ℝ} {r : ℕ} {A : Pair} (prod : x*y=N)
    (ap : 0<A.1) (bp : 0<A.2) (cap : A.1*A.2≤r) (ok : (gap x y A)^2<gapLimit N r (A.1*A.2)) :
    Accept x y r A := by
  refine ⟨ap,bp,cap,?_⟩
  rw [prod]
  exact ok.le

private theorem at_ratio {N : ℝ} {r : ℕ} {A B : Pair} (np : 0<N)
    (ap : 0<A.1) (bp : 0<A.2) (up : 0<B.1) (vp : 0<B.2)
    (capA : A.1*A.2≤r) (capB : B.1*B.2≤r)
    (unit : Nat.dist (A.1*B.2) (A.2*B.1)=1) (over : r<mediantWeight A B) :
    ∃ x y : ℝ, 0<x ∧ 0<y ∧ x*y=N ∧ y/x=((A.1:ℝ)+B.1)/((A.2:ℝ)+B.2) ∧
      Accept x y r A ∧ Accept x y r B := by
  obtain ⟨xp,yp,prod,rat,_,_,gotA,gotB⟩ := mediant_witness np ap bp up vp unit over
  exact ⟨_,_,xp,yp,prod,rat,accept_of_gap prod ap bp capA gotA,accept_of_gap prod up vp capB gotB⟩

/-- Exact fixed-product overlap criterion for two distinct reduced pairs.
The natural distance between the two cross-products is the absolute determinant. -/
theorem overlap_iff {N : ℝ} {r : ℕ} {A B : Pair} (np : 0<N)
    (ap : 0<A.1) (bp : 0<A.2) (up : 0<B.1) (vp : 0<B.2)
    (capA : A.1*A.2≤r) (capB : B.1*B.2≤r)
    (copA : A.1.Coprime A.2) (copB : B.1.Coprime B.2) (ne : A≠B) :
    (∃ x y : ℝ, 0<x ∧ 0<y ∧ x*y=N ∧ Accept x y r A ∧ Accept x y r B) ↔
      Nat.dist (A.1*B.2) (A.2*B.1)=1 ∧ r<mediantWeight A B := by
  constructor
  · rintro ⟨x,y,xp,yp,_,okA,okB⟩
    have one := unit_iff.mpr (primitive_neighbors xp yp okA okB copA copB ne).1
    exact ⟨one,cap_exceeded xp yp okA okB one⟩
  · rintro ⟨one,over⟩
    obtain ⟨x,y,xp,yp,prod,_,okA,okB⟩ := at_ratio np ap bp up vp capA capB one over
    exact ⟨x,y,xp,yp,prod,okA,okB⟩

/-- When both slopes lie in the balanced interval, the overlap criterion
also supplies balanced real factor coordinates for the same product. -/
theorem balanced_overlap_iff {N : ℝ} {r : ℕ} {A B : Pair} (np : 0<N)
    (ap : 0<A.1) (bp : 0<A.2) (up : 0<B.1) (vp : 0<B.2)
    (capA : A.1*A.2≤r) (capB : B.1*B.2≤r)
    (copA : A.1.Coprime A.2) (copB : B.1.Coprime B.2) (ne : A≠B)
    (loA : A.2≤A.1) (hiA : A.1≤2*A.2) (loB : B.2≤B.1) (hiB : B.1≤2*B.2) :
    (∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧ Accept x y r A ∧ Accept x y r B) ↔
      Nat.dist (A.1*B.2) (A.2*B.1)=1 ∧ r<mediantWeight A B := by
  constructor
  · rintro ⟨x,y,xp,xy,_,prod,okA,okB⟩
    exact (overlap_iff np ap bp up vp capA capB copA copB ne).mp
      ⟨x,y,xp,xp.trans_le xy,prod,okA,okB⟩
  · rintro ⟨unit,over⟩
    obtain ⟨x,y,xp,_,prod,rat,okA,okB⟩ := at_ratio np ap bp up vp capA capB unit over
    have den : 0<(A.2:ℝ)+B.2 := by positivity
    have lower : (1:ℝ)≤y/x := by
      rw [rat,le_div_iff₀ den,one_mul]
      exact_mod_cast Nat.add_le_add loA loB
    have upper : y/x≤2 := by
      rw [rat,div_le_iff₀ den,mul_add]
      exact_mod_cast Nat.add_le_add hiA hiB
    exact ⟨x,y,xp,by simpa only [one_mul] using (le_div_iff₀ xp).mp lower,
      (div_le_iff₀ xp).mp upper,prod,okA,okB⟩

/-- For slopes 1 and 2 the mediant weight is 6. Every positive product has
overlap at cap 5 and has disjoint accepted intervals at cap 6. -/
theorem boundary_control {N : ℝ} (np : 0<N) :
    (∃ x y : ℝ, 0<x ∧ 0<y ∧ x*y=N ∧ Accept x y 5 (1,1) ∧ Accept x y 5 (2,1)) ∧
    ¬(∃ x y : ℝ, 0<x ∧ 0<y ∧ x*y=N ∧ Accept x y 6 (1,1) ∧ Accept x y 6 (2,1)) := by
  have at_cap (r : ℕ) (large : 2≤r) := overlap_iff (A:=(1,1)) (B:=(2,1)) (r:=r) np
    (by decide) (by decide) (by decide) (by decide) (by exact (by decide : 1*1≤2).trans large)
    (by exact large) (by decide) (by decide) (by decide)
  exact ⟨(at_cap 5 (by decide)).mpr (by decide),fun hit => (by decide : ¬6<mediantWeight (1,1) (2,1))
    ((at_cap 6 (by decide)).mp hit).2⟩

end PrimeFactors.QuotientStripRatioOverlap
