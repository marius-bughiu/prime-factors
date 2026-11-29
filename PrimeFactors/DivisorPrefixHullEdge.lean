import PrimeFactors.GroupedDivisorPrefix

/-!
# Weighted divisor rows on an edge of the integer hull

A supporting segment of the integer points with xy ≥ D+1 gives one rational
line whose rounded height recovers every floor D/x between the contacts.
The signed affine-floor moments then evaluate the doubled folded mass of the
whole segment, charging one evaluation for all its integer rows.

David Alcántara, Mónica Blanco, Francisco Criado and Francisco Santos study
this hull in *On the convex hull of integer points above the hyperbola* (2025).
Their Theorem 1.3 gives a next-vertex algorithm. The proofs below start with
two supplied contacts and a supporting line. [Paper](https://arxiv.org/abs/2501.19193)
-/

namespace PrimeFactors.DivisorPrefixHullEdge
open Finset ReciprocalFloorMoments

/-- The least lattice ordinate above the cutoff is one more than the quotient. -/
theorem ceil_boundary {D x : ℕ} (pos : 0<x) : ⌈((D:ℚ)+1)/x⌉ = (D/x:ℕ)+1 := by
  have xp : (0:ℚ)<x := by exact_mod_cast pos
  have lo := Nat.div_mul_le_self D x
  have hi : D+1 ≤ (D/x+1)*x := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  apply Int.ceil_eq_iff.mpr
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_cancel_right]
  constructor
  · apply (lt_div_iff₀ xp).mpr
    exact_mod_cast (show D/x*x < D+1 by omega)
  · exact (div_le_iff₀ xp).mpr (by exact_mod_cast hi)

/-- Any rational height between the hyperbola and its first lattice ordinate
recovers the exact floor, including when the height itself is integral. -/
theorem ceiling_reads {D x : ℕ} {h : ℚ} (pos : 0<x)
    (above : ((D:ℚ)+1)/x ≤ h) (below : h ≤ ⌈((D:ℚ)+1)/x⌉) :
    ⌈h⌉-1 = (D/x:ℕ) := by
  have a := Int.ceil_mono above
  have b := Int.ceil_le.mpr below
  rw [ceil_boundary pos] at a b
  omega

/-- A supporting inequality on the integer points above the hyperbola.
The outward normal components are p and q, and c is the intercept. -/
def Supports (D p q c : ℕ) : Prop := ∀ x y : ℕ, D < x*y → c≤p*x+q*y

/-- A sufficient support certificate requiring only a fixed number of integer
operations, even for very long segments. The normal and intercept are supplied. -/
theorem supports_of_square {D p q c : ℕ} (gap : (c-1)^2 < 4*p*q*(D+1)) :
    Supports D p q c := by
  intro x y above
  by_contra! low
  have tooSmall := Nat.pow_le_pow_left (show p*x+q*y ≤ c-1 by omega) 2
  have enough := Nat.mul_le_mul_left (4*p*q) (show D+1≤x*y by omega)
  have amgm : 4*p*q*(x*y) ≤ (p*x+q*y)^2 := by
    have sqr := sq_nonneg ((p:ℤ)*x-(q:ℤ)*y)
    exact_mod_cast (show 4*(p:ℤ)*q*(x*y) ≤ (p*x+q*y)^2 by nlinarith only [sqr])
  omega

/-- The scaled product on the last integer level below the candidate edge.
Negative values outside the first quadrant cause no boundary cases. -/
def lastProduct (p t x : ℕ) : ℤ := (x:ℤ)*((t:ℤ)-p*x)

/-- On integer abscissas, the maximum of x(t−px) occurs at one of the two
integers around the real maximizer t/(2p). -/
private theorem peak {p t : ℕ} (pos : 0<p) (x : ℕ) :
    let k := t/(2*p)
    lastProduct p t x ≤ max (lastProduct p t k) (lastProduct p t (k+1)) := by
  intro k
  have low : (2*p)*k ≤ t := Nat.mul_div_le t (2*p)
  have high : t < (2*p)*(k+1) := Nat.lt_mul_div_succ t (by omega)
  have lower : (2:ℤ)*p*k ≤ t := by exact_mod_cast low
  have upper : (t:ℤ) < 2*p*(k+1) := by exact_mod_cast high
  by_cases le : x≤k
  · apply le_trans _ (le_max_left ..)
    have nonneg : (0:ℤ)≤(k:ℤ)-x := by omega
    have delta := mul_nonneg (Int.natCast_nonneg p) nonneg
    have step := mul_nonneg nonneg (show (0:ℤ)≤(t:ℤ)-p*(k+x) by linarith only [lower,delta])
    unfold lastProduct
    linarith only [step]
  · apply le_trans _ (le_max_right ..)
    have nonneg : (0:ℤ)≤(x:ℤ)-(k+1) := by omega
    have delta := mul_nonneg (Int.natCast_nonneg p) nonneg
    have step := mul_nonneg nonneg (show (0:ℤ)≤(p:ℤ)*(x+(k+1))-t by linarith only [upper,delta])
    unfold lastProduct
    push_cast
    linarith only [step]

/-- Two integer product comparisons certify support, independently of edge
length. They also apply when the continuous tangent bound falls short. -/
theorem supports_of_peaks {D p q t : ℕ} (pos : 0<p)
    (check : let k := t/(2*p)
      max (lastProduct p t k) (lastProduct p t (k+1)) < (q:ℤ)*(D+1)) :
    Supports D p q (t+1) := by
  intro x y above
  by_contra! low
  have height : (p:ℤ)*x+q*y ≤ t := by exact_mod_cast (show p*x+q*y≤t by omega)
  have cap := mul_le_mul_of_nonneg_left height (Int.natCast_nonneg x)
  have minProd : (q:ℤ)*(D+1) ≤ q*(x*y) := by
    exact_mod_cast Nat.mul_le_mul_left q (show D+1≤x*y by omega)
  have small := (peak pos x).trans_lt check
  unfold lastProduct at small
  linarith only [small,cap,minProd]

/-- For integer slopes the two-point support test is also necessary. At each
admissible abscissa the last possible ordinate is the integer t−px itself. -/
theorem supports_integer_slope {D p t : ℕ} (pos : 0<p) :
    Supports D p 1 (t+1) ↔
      let k := t/(2*p)
      max (lastProduct p t k) (lastProduct p t (k+1)) < (D:ℤ)+1 := by
  constructor
  · intro support k
    have allPoints (x : ℕ) : lastProduct p t x < (D:ℤ)+1 := by
      by_cases cap : p*x≤t
      · have bounded : x*(t-p*x) ≤ D := by
          by_contra! over
          have h := support x (t-p*x) over
          omega
        have cast : (x:ℤ)*(t-p*x) ≤ D := by
          have h := (Int.ofNat_le.mpr bounded)
          simpa only [Nat.cast_mul,Nat.cast_sub cap] using h
        unfold lastProduct
        omega
      · have neg : (t:ℤ)-p*x≤0 := by
          have h : (t:ℤ) ≤ p*x := by exact_mod_cast Nat.le_of_not_ge cap
          omega
        exact (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg x) neg).trans_lt (by positivity)
    exact max_lt (allPoints k) (allPoints (k+1))
  · intro check
    apply supports_of_peaks pos
    simpa only [Nat.cast_one,one_mul] using check

/-- An exact divisor pair (a,b) is the unique minimizer of bx+ay above
xy=ab. A complete hull vertex stream therefore already contains that pair. -/
theorem divisor_contact {a b x y : ℕ} (ap : 0<a) (bp : 0<b) (above : a*b≤x*y) :
    2*(a*b) ≤ b*x+a*y ∧ (b*x+a*y=2*(a*b) ↔ x=a ∧ y=b) := by
  have prod := Nat.mul_le_mul_left (4*a*b) above
  have product : (4:ℤ)*a*b*(a*b) ≤ 4*a*b*(x*y) := by exact_mod_cast prod
  have identity : ((b:ℤ)*x-a*y)^2 + 4*a*b*(x*y) = (b*x+a*y)^2 := by ring
  have sqr := sq_nonneg ((b:ℤ)*x-a*y)
  have orderSq : (2*(a*b))^2 ≤ (b*x+a*y)^2 := by
    exact_mod_cast (show ((2:ℤ)*(a*b))^2 ≤ (b*x+a*y)^2 by linarith only [product,identity,sqr])
  refine ⟨(Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp orderSq,?_,?_⟩
  · intro hit
    have hit' : (b:ℤ)*x+a*y = 2*(a*b) := by exact_mod_cast hit
    rw [hit'] at identity
    have zero : ((b:ℤ)*x-a*y)^2 = 0 := by linarith only [product,identity,sqr]
    have eq : (b:ℤ)*x-a*y=0 := (sq_eq_zero_iff.mp zero)
    have left : b*x=b*a := by exact_mod_cast (show (b:ℤ)*x=b*a by linarith only [eq,hit'])
    have right : a*y=a*b := by exact_mod_cast (show (a:ℤ)*y=a*b by linarith only [eq,hit'])
    exact ⟨Nat.eq_of_mul_eq_mul_left bp left,Nat.eq_of_mul_eq_mul_left ap right⟩
  · rintro ⟨rfl,rfl⟩
    ring

/-- Two distinct integer contacts on a supporting line for the hyperbola.
A segment may also contain other collinear lattice points. -/
structure Edge (D : ℕ) where
  p : ℕ
  q : ℕ
  c : ℕ
  left : ℕ
  right : ℕ
  leftY : ℕ
  rightY : ℕ
  left_pos : 0<left
  left_lt : left<right
  q_pos : 0<q
  left_on : c=p*left+q*leftY
  right_on : c=p*right+q*rightY
  left_inside : D<left*leftY
  right_inside : D<right*rightY
  support : Supports D p q c

noncomputable def Edge.height {D : ℕ} (e : Edge D) (x : ℕ) : ℚ := ((e.c:ℚ)-e.p*x)/e.q

/-- Concavity of x(c−px) puts the segment above the hyperbola. -/
private theorem chord {p c k l r x : ℚ} (hp : 0≤p) (span : l<r) (a : l≤x) (b : x≤r)
    (low : k ≤ l*(c-p*l)) (high : k ≤ r*(c-p*r)) : k ≤ x*(c-p*x) := by
  have eq : (r-l)*(x*(c-p*x)-k) =
      (r-x)*(l*(c-p*l)-k) + (x-l)*(r*(c-p*r)-k) + p*(r-l)*(x-l)*(r-x) := by ring
  have ge : 0 ≤ (r-l)*(x*(c-p*x)-k) := by
    rw [eq]
    exact add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr low))
      (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr high)))
      (mul_nonneg (mul_nonneg (mul_nonneg hp (sub_nonneg.mpr span.le)) (sub_nonneg.mpr a))
        (sub_nonneg.mpr b))
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr span)).mp ge)

/-- The lower inequality follows from the two contacts. For the upper one,
apply support to the first integer point above D in this particular row. -/
theorem Edge.bounds {D : ℕ} (e : Edge D) {x : ℕ} (l : e.left≤x) (r : x≤e.right) :
    ((D:ℚ)+1)/x ≤ e.height x ∧ e.height x ≤ ⌈((D:ℚ)+1)/x⌉ := by
  have pos := e.left_pos.trans_le l
  have xp : (0:ℚ)<x := by exact_mod_cast pos
  have qp : (0:ℚ)<e.q := by exact_mod_cast e.q_pos
  have contact {v y : ℕ} (onLine : e.c=e.p*v+e.q*y) (within : D<v*y) :
      (e.q:ℚ)*(D+1) ≤ v*((e.c:ℚ)-e.p*v) := by
    have bound := Nat.mul_le_mul_left e.q (show D+1≤v*y by omega)
    have val : (e.c:ℚ)=e.p*v+e.q*y := by exact_mod_cast onLine
    rw [val]
    have h : (e.q:ℚ)*(D+1) ≤ e.q*(v*y) := by exact_mod_cast bound
    linarith only [h]
  have bottom := chord (p:=(e.p:ℚ)) (x:=(x:ℚ)) (by positivity)
    (by exact_mod_cast e.left_lt) (by exact_mod_cast l) (by exact_mod_cast r)
    (contact e.left_on e.left_inside) (contact e.right_on e.right_inside)
  constructor
  · rw [Edge.height,div_le_div_iff₀ xp qp]
    linarith only [bottom]
  · rw [ceil_boundary pos,Edge.height,div_le_iff₀ qp]
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
    have h := e.support x (D/x+1) (Nat.lt_mul_div_succ D pos)
    have val : (e.c:ℚ) ≤ e.p*x+e.q*((D/x:ℕ)+1) := by exact_mod_cast h
    linarith only [val]

private theorem ceil_ratio {q : ℕ} (qp : 0<q) (k : ℤ) :
    (k-1)/q = ⌈(k:ℚ)/q⌉-1 := by
  let z := ⌈(k:ℚ)/q⌉
  have h := Int.ceil_eq_iff.mp (rfl : ⌈(k:ℚ)/q⌉=z)
  have qr : (0:ℚ)<q := by exact_mod_cast qp
  have qi : (0:ℤ)<q := by exact_mod_cast qp
  have lo : (z-1)*q < k := by
    apply (Int.cast_lt (R:=ℚ)).mp
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_one,Int.cast_natCast] using (lt_div_iff₀ qr).mp h.1
  have hi : k ≤ z*q := by
    apply (Int.cast_le (R:=ℚ)).mp
    simpa only [Int.cast_mul,Int.cast_natCast] using (div_le_iff₀ qr).mp h.2
  have a := (Int.le_ediv_iff_mul_le qi).mpr (show (z-1)*q≤k-1 by omega)
  have b := (Int.ediv_lt_iff_lt_mul qi).mpr (show k-1<z*q by omega)
  change _ = z-1
  omega

/-- Subtract one in the integer numerator before taking the affine floor. -/
theorem Edge.quotient {D : ℕ} (e : Edge D) {x : ℕ} (l : e.left≤x) (r : x≤e.right) :
    ((e.c:ℤ)-e.p*x-1)/e.q = (D/x:ℕ) := by
  obtain ⟨low,high⟩ := e.bounds l r
  have exact := ceiling_reads (e.left_pos.trans_le l) low high
  rw [ceil_ratio e.q_pos]
  simpa only [Edge.height,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using exact

/-- One Euclidean floor-moment evaluation for any consecutive subinterval
of the edge. The interval can exclude its last vertex to avoid double counting. -/
theorem Edge.mass {D : ℕ} (e : Edge D) {start n : ℕ}
    (inside : e.left≤start) (stop : start+n≤e.right+1) :
    blockMass start n (evaluate n (-(e.p:ℤ)) ((e.c:ℤ)-e.p*start-1) e.q) =
      ∑ j ∈ range n, twiceRow ((start:ℤ)+j) (D/(start+j) : ℕ) := by
  rw [folded_evaluation]
  apply sum_congr rfl
  intro j hj
  apply congrArg (twiceRow _)
  have eq := e.quotient (x:=start+j) (by omega) (by have := mem_range.mp hj; omega)
  rw [Nat.cast_add] at eq
  rw [show -(e.p:ℤ)*j+((e.c:ℤ)-e.p*start-1) = e.c-e.p*((start:ℤ)+j)-1 by ring,eq]

/-- On the folded side, the mass computed is twice the ordinary divisor-row
contribution appearing in the integer prefix. -/
theorem Edge.divisor_rows {D : ℕ} (e : Edge D) {start n : ℕ} (start2 : 2≤start)
    (inside : e.left≤start) (stop : start+n≤e.right+1) (folded : start+n≤D.sqrt+1) :
    blockMass start n (evaluate n (-(e.p:ℤ)) ((e.c:ℤ)-e.p*start-1) e.q) =
    2 * ∑ j ∈ range n, (DivisorGridCutoff.row D 1 0 (start+j) : ℤ) := by
  rw [e.mass inside stop,mul_sum]
  apply sum_congr rfl
  intro j hj
  have cap := mem_range.mp hj
  simpa only [Nat.cast_add] using (GroupedDivisorPrefix.row_formula (D:=D) (x:=start+j)
    (by omega) (by omega)).symm

private noncomputable def exampleEdge : Edge 54 where
  p := 3
  q := 2
  c := 37
  left := 5
  right := 7
  leftY := 11
  rightY := 8
  left_pos := by decide
  left_lt := by decide
  q_pos := by decide
  left_on := by decide
  right_on := by decide
  left_inside := by decide
  right_inside := by decide
  support := supports_of_square (by decide)

/-- The contacts (5,11) and (7,8) enclose an interior row with strict gaps
on both sides of height 19/2. The three quotients are 10, 9 and 7. -/
theorem example54 :
    (55:ℚ)/6 < (37-3*6)/2 ∧ (37-3*6:ℚ)/2 < 10 ∧
    ((37-3*6-1:ℤ)/2 = (54/6:ℕ)) ∧ blockMass 5 3 (evaluate 3 (-3) 21 2)=250 := by
  have m := exampleEdge.mass (start:=5) (n:=3) (by decide) (by decide)
  change blockMass 5 3 (evaluate 3 (-3) 21 2)=_ at m
  refine ⟨by norm_num,by norm_num,by decide,m.trans ?_⟩
  decide +kernel

/-- At D=30 the two integer peak values both equal 30, while the
continuous maximum is 125/4. The line 5x+y=26 supports (2,16) and (3,11). -/
theorem example30 :
    Supports 30 5 1 26 ∧ 5*2+16=26 ∧ 5*3+11=26 ∧ 30<2*16 ∧ 30<3*11 ∧
    4*5*1*(30+1)<(26-1)^2 := by
  exact ⟨(supports_integer_slope (D:=30) (p:=5) (t:=25) (by decide)).2 (by decide +kernel),
    by decide,by decide,by decide,by decide,by decide⟩

end PrimeFactors.DivisorPrefixHullEdge
