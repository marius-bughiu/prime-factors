import PrimeFactors.QuotientStripFirstCrossing
import PrimeFactors.FareyParentNecessary

/-!
# A covering by fractions of bounded numerator-denominator product

This is the balanced interval of the Farey dissection in §3 of R. Sherman
Lehman's *Factoring large integers* (1974). The two integer remainders
in a unimodular bracket give a short proof of the required gap bound.
-/

namespace PrimeFactors.QuotientStripMediantCover

/-- The left and right fractions bracket q/p and the mediant is over budget. -/
structure Bracket (p q r a b u v : ℕ) : Prop where
  a_pos : 0<a
  b_pos : 0<b
  u_pos : 0<u
  v_pos : 0<v
  det : u*b=a*v+1
  left_weight : a*b≤r
  right_weight : u*v≤r
  left_order : a*p≤b*q
  right_order : v*q≤u*p
  stop : r<(a+u)*(b+v)

private theorem subdivide {p q r a b u v : ℕ}
    (ap : 0<a) (bp : 0<b) (up : 0<u) (vp : 0<v)
    (det : u*b=a*v+1) (lw : a*b≤r) (rw : u*v≤r)
    (lo : a*p≤b*q) (hi : v*q≤u*p) :
    ∃ A B U V, Bracket p q r A B U V := by
  by_cases stop : r<(a+u)*(b+v)
  · exact ⟨a,b,u,v,ap,bp,up,vp,det,lw,rw,lo,hi,stop⟩
  have fits := le_of_not_gt stop
  by_cases left : (b+v)*q≤(a+u)*p
  · exact subdivide ap bp (by omega : 0<a+u) (by omega : 0<b+v)
      (by nlinarith only [det] : (a+u)*b=a*(b+v)+1) lw fits lo left
  · exact subdivide (by omega : 0<a+u) (by omega : 0<b+v) up vp
      (by nlinarith only [det] : u*(b+v)=(a+u)*v+1) fits rw (le_of_not_ge left) hi
termination_by 2*r-(a*b+u*v)
decreasing_by
  all_goals
    have linc : a*b<(a+u)*(b+v) := Nat.mul_lt_mul_of_lt_of_le
      (by omega) (by omega) (by omega)
    have rinc : u*v<(a+u)*(b+v) := Nat.mul_lt_mul_of_lt_of_le
      (by omega) (by omega) (by omega)
    omega

theorem bracket_exists {p q r : ℕ} (lo : p≤q) (hi : q≤2*p) (rp : 2≤r) :
    ∃ a b u v, Bracket p q r a b u v :=
  subdivide (a:=1) (b:=1) (u:=2) (v:=1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by omega) (by omega)
    (by simpa using lo) (by simpa using hi)

/-- The smaller absolute remainder at the two endpoints always fits the base
height. This includes a ratio exactly equal to a bracket endpoint. -/
theorem bracket_gap {p q r a b u v : ℕ} (h : Bracket p q r a b u v) :
    let d := min (Nat.dist (a*p) (b*q)) (Nat.dist (u*p) (v*q))
    (r+1)*d^2≤p*q := by
  let e := b*q-a*p
  let f := u*p-v*q
  have el : e+a*p=b*q := Nat.sub_add_cancel h.left_order
  have fr : f+v*q=u*p := Nat.sub_add_cancel h.right_order
  let d := min e f
  have ep : v*e+b*f=p := by
    nlinarith only [congrArg (v*·) el,congrArg (b*·) fr,congrArg (·*p) h.det]
  have eq : u*e+a*f=q := by
    nlinarith only [congrArg (u*·) el,congrArg (a*·) fr,congrArg (·*q) h.det]
  have lower : (b+v)*d≤p := by
    nlinarith only [Nat.mul_le_mul_left v (min_le_left e f),
      Nat.mul_le_mul_left b (min_le_right e f),ep,show min e f=d from rfl]
  have upper : (a+u)*d≤q := by
    nlinarith only [Nat.mul_le_mul_left u (min_le_left e f),
      Nat.mul_le_mul_left a (min_le_right e f),eq,show min e f=d from rfl]
  simp only [Nat.dist_eq_sub_of_le h.left_order, Nat.dist_eq_sub_of_le_right h.right_order]
  change (r+1)*d^2≤p*q
  calc (r+1)*d^2 ≤ ((a+u)*(b+v))*d^2 := Nat.mul_le_mul_right _ h.stop
       _ = ((b+v)*d)*((a+u)*d) := by ring
       _ ≤ p*q := Nat.mul_le_mul lower upper

/-- At least one primitive weight in the balanced interval's dissection
meets the base height, without assuming any square has already been found. -/
theorem small_gap_exists {p q r : ℕ} (lo : p≤q) (hi : q≤2*p) (rp : 2≤r) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a.Coprime b ∧ a*b≤r ∧
      (r+1)*(Nat.dist (a*p) (b*q))^2≤p*q := by
  obtain ⟨a,b,u,v,h⟩ := bracket_exists lo hi rp
  have bound := bracket_gap h
  have left : a.Coprime b := by
    exact (Nat.coprime_of_mul_modEq_one u
      (FareyParentNecessary.parent_mod (a:=b) (b:=a) (c:=v) (d:=u)
        (by simpa only [Nat.mul_comm b u] using h.det))).symm
  have right : u.Coprime v := Nat.coprime_of_mul_modEq_one b
    (FareyParentNecessary.parent_mod (a:=u) (b:=v) (c:=a) (d:=b)
      (by simpa only [Nat.mul_comm v a] using h.det))
  rcases le_total (Nat.dist (a*p) (b*q)) (Nat.dist (u*p) (v*q)) with l|g
  · exact ⟨a,b,h.a_pos,h.b_pos,left,h.left_weight,by simpa only [min_eq_left l] using bound⟩
  · exact ⟨u,v,h.u_pos,h.v_pos,right,h.right_weight,by simpa only [min_eq_right g] using bound⟩

open QuotientStripIntegerRadius QuotientStripMultiplierSupport QuotientStripBestApproximation
open QuotientStripFirstCrossing QuotientStripEuclideanRows

set_option exponentiation.threshold 4096

/-- The exact integer scan has a proper hit at the floor cube root. -/
theorem hit_exists {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (balanced : q≤2*p) (rp : 5≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3) :
    ∃ k z d, Hit (p*q) r k z d ∧ 1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q := by
  have sizeable : 2<p := by
    by_contra! small
    have cap := Nat.mul_le_mul small (show q≤4 by omega)
    have lower := (Nat.pow_le_pow_left rp 3).trans cube
    omega
  have odd := Nat.odd_iff.mp ((pp.odd_of_ne_two sizeable.ne').mul
    (qp.odd_of_ne_two (sizeable.trans ord).ne'))
  obtain ⟨a,b,ap,bp,co,fits,small⟩ := small_gap_exists ord.le balanced (by omega : 2≤r)
  let d := Nat.dist (a*p) (b*q)
  change (r+1)*d^2≤p*q at small
  have gap : d≤radius (p*q) r (a*b) := by
    apply (gap_iff (by omega) cube top (Nat.mul_pos ap bp)).mp
    nlinarith only [Nat.mul_le_mul_left (16*(a*b)*(r+1)) small,Nat.zero_le (p*q)]
  exact ⟨a*b,a*p+b*q,d,hit_of_radius pp qp ord balanced rp cube top odd ap bp co fits gap⟩

/-- The threshold crossing on the Euclidean rows always gives the actual
first square, with its positive gap and both proper divisors. -/
theorem first_crossing {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (balanced : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3) :
    let w := conv p q (predicted p q r pp.pos ord.le)
    let k := weight w
    let z := sum p q w
    let d := error p q w
    Hit (p*q) r k z d ∧ NoEarlier (p*q) r k ∧ 0<d ∧
      1<(z-d).gcd (p*q) ∧ (z-d).gcd (p*q)<p*q ∧
      1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q := by
  obtain ⟨k,z,d,hit,_⟩ := hit_exists pp qp ord balanced (by omega) cube top
  exact first_of_any_hit pp qp ord balanced rp cube top ⟨k,z,d,hit⟩

/-- At full width the unconditional crossing occurs at index 0 through 491. -/
theorem full_width_index {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (balanced : q≤2*p) (lo : 2^2047≤p*q) (hi : p*q<2^2048)
    (cube : r^3≤p*q) (top : p*q<(r+1)^3) :
    predicted p q r pp.pos ord.le≤491 := by
  have enough : 5^3≤(2:ℕ)^2047 :=
    (by decide : 5^3≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by decide : 7≤2047))
  have rp : 5≤r := by
    by_contra! small
    have upper := Nat.pow_le_pow_left (show r+1≤5 by omega) 3
    omega
  obtain ⟨k,z,d,hit,_⟩ := hit_exists pp qp ord balanced rp cube top
  exact predicted_le_491 pp qp ord balanced lo hi cube top ⟨k,z,d,hit⟩

end PrimeFactors.QuotientStripMediantCover
