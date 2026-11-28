import PrimeFactors.QuotientStripMultiplierSupport
import PrimeFactors.RationalRecordConvergent
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum.NatFib

/-!
# The first Lehman hit approximates the hidden factor ratio

Suppose a narrow square at multiplier `k=a*b` has trace `a*p+b*q`.
Its gap is the absolute cross-product error for approximating `q/p` by
`a/b`. A smaller denominator attaining the same or smaller error would
supply an earlier square with a proper gcd. For a 2,048-bit balanced
prime product, the first hit therefore yields a reduced best approximation
of the second kind. Computing the ratio itself requires the unknown factors.
-/

namespace PrimeFactors.QuotientStripBestApproximation

open QuotientStripMultiplierSupport QuotientStripGlobalSquare

set_option exponentiation.threshold 4096

/-- On an actual square row the upper height bound is an exact test on its gap. -/
theorem window_gap_iff {N r k z d : ℕ} (kp : 0<k) (kr : k≤r) (row : Row N k z d) :
    Window N r k z ↔ 16*k*(r+1)^2*d^2≤N*(16*k*(r+1)+1) := by
  refine ⟨fun h => gap_cap h row,fun cap => ⟨kp,kr,?_,?_⟩⟩
  · change z^2=d^2+4*k*N at row
    omega
  · change z^2=d^2+4*k*N at row
    unfold denominator
    rw [mul_pow,row]
    nlinarith only [Nat.mul_le_mul_left (4*k) cap]

private theorem affine_mono {a b c h k : ℕ} (orig : k*a≤k*b+c) (hk : h≤k) :
    h*a≤h*b+c := by
  rcases le_total a b with le|le
  · exact (Nat.mul_le_mul_left h le).trans (Nat.le_add_right ..)
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
    nlinarith only [orig,Nat.mul_le_mul_right t hk]

/-- Decreasing both the multiplier and the absolute error preserves the gap bound. -/
theorem gap_descends {N r h k e d : ℕ}
    (cap : 16*k*(r+1)^2*d^2≤N*(16*k*(r+1)+1)) (hk : h≤k) (ed : e≤d) :
    16*h*(r+1)^2*e^2≤N*(16*h*(r+1)+1) := by
  have step : k*(16*(r+1)^2*d^2)≤k*(16*N*(r+1))+N := by nlinarith only [cap]
  have smaller := affine_mono step hk
  have ds := Nat.mul_le_mul_left (16*h*(r+1)^2) (Nat.pow_le_pow_left ed 2)
  nlinarith only [smaller,ds]

private theorem distance_pair (x y : ℕ) :
    (x+y)^2=(Nat.dist x y)^2+4*(x*y) ∧ x≤y+Nat.dist x y ∧ y≤x+Nat.dist x y := by
  rcases le_total x y with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    have sum := Nat.sub_add_cancel h
    constructor
    · conv_lhs => rw [←sum]
      conv_rhs => arg 2; rw [←sum]
      ring
    omega
  · rw [Nat.dist_eq_sub_of_le_right h]
    have sum := Nat.sub_add_cancel h
    constructor
    · conv_lhs => rw [←sum]
      conv_rhs => arg 2; rw [←sum]
      ring
    omega

/-- Any competing pair with smaller denominator and at most the given error
fits an earlier square window. -/
theorem competitor_window {p q r k z d a b u v : ℕ} (hp : 0<p) (order : p≤q)
    (ratio : q≤2*p) (rp : 2≤r) (win : Window (p*q) r k z) (row : Row (p*q) k z d)
    (wt : a*b=k) (trace : z=a*p+b*q) (vp : 0<v) (vb : v<b)
    (best : Nat.dist (u*p) (v*q)≤d) :
    u≤a ∧ u*v<k ∧ Window (p*q) r (u*v) (u*p+v*q) ∧
      Row (p*q) (u*v) (u*p+v*q) (Nat.dist (u*p) (v*q)) := by
  have few := balanced_gap (Nat.mul_pos hp (hp.trans_le order)) ratio rp win row
  obtain ⟨x,y⟩ := allocation_gap wt trace row
  obtain ⟨sq,uq,vq⟩ := distance_pair (u*p) (v*q)
  have up : 0<u := by
    by_contra! zero
    have u0 : u=0 := by omega
    have qv := Nat.le_mul_of_pos_left q vp
    rw [u0,zero_mul,zero_add] at vq
    rw [u0,zero_mul] at best
    omega
  have ua : u≤a := by
    apply le_of_not_gt
    intro big
    have more := Nat.mul_le_mul_right p (show a+1≤u from big)
    have less := Nat.mul_le_mul_right q (show v+1≤b from vb)
    nlinarith only [more,less,uq,y,best,few,order]
  have earlier : u*v<k := calc
    u*v < u*b := Nat.mul_lt_mul_of_pos_left vb up
    _ ≤ a*b := Nat.mul_le_mul_right b ua
    _ = k := wt
  have newrow : Row (p*q) (u*v) (u*p+v*q) (Nat.dist (u*p) (v*q)) := by
    unfold Row
    rw [sq]
    ring
  exact ⟨ua,earlier,(window_gap_iff (Nat.mul_pos up vp) (earlier.le.trans win.2.1) newrow).mpr
    (gap_descends (gap_cap win row) earlier.le best),newrow⟩

private theorem primitive_sum {p q u v : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≤q)
    (up : 0<u) (vp : 0<v) (small : u*v<p) (cop : u.Coprime v) :
    ((u*p+v*q)^2).Coprime (u*v) := by
  have ucap := (Nat.le_mul_of_pos_right u vp).trans_lt (small.trans_le pq)
  have vcap := (Nat.le_mul_of_pos_left v up).trans_lt small
  have uq := (qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt up ucap)).symm
  have vp' := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt vp vcap)).symm
  have unitU : u.Coprime (u*p+v*q) := (Nat.coprime_mul_left_add_right ..).mpr (cop.mul_right uq)
  have unitV : v.Coprime (u*p+v*q) := (Nat.coprime_add_mul_left_right ..).mpr (cop.symm.mul_right vp')
  exact (unitU.symm.mul_right unitV.symm).pow_left 2

/-- A reduced competitor in that window passes the scan congruence and
produces a proper gcd on the upper linear factor. -/
theorem reduced_competitor_hit {p q r k z d a b u v : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (rp : 5≤r) (cube : r^3≤p*q) (odd : (p*q)%2=1)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d)
    (wt : a*b=k) (trace : z=a*p+b*q) (vp : 0<v) (vb : v<b)
    (best : Nat.dist (u*p) (v*q)≤d) (cop : u.Coprime v) :
    u≤a ∧ u*v<k ∧
    Hit (p*q) r (u*v) (u*p+v*q) (Nat.dist (u*p) (v*q)) ∧
    1<((u*p+v*q)+Nat.dist (u*p) (v*q)).gcd (p*q) ∧
      ((u*p+v*q)+Nat.dist (u*p) (v*q)).gcd (p*q)<p*q := by
  obtain ⟨ua,earlier,w,s⟩ := competitor_window pp.pos order.le ratio (by omega) win row wt trace vp vb best
  obtain ⟨small,tiny⟩ := small_coordinates pp.pos order.le ratio rp cube w s
  have up := Nat.pos_of_mul_pos_right w.1
  have pr := primitive_sum pp qp order.le up vp small cop
  obtain ⟨_,_,_,gl,gh,_⟩ := proper_gcds w.1 tiny s
  exact ⟨ua,earlier,⟨w,primitive_congruence odd pr s,s⟩,gl,gh⟩

/-- No smaller multiplier in the scan has a hit with a proper upper gcd. -/
def NoEarlier (N r k : ℕ) : Prop :=
  ∀ h s e : ℕ, h<k → Hit N r h s e → 1<(s+e).gcd N → (s+e).gcd N<N → False

/-- Every smaller positive denominator has strictly larger absolute error,
including for an unreduced numerator and denominator. -/
theorem strict_record {p q r k z d a b : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (rp : 5≤r) (cube : r^3≤p*q) (odd : (p*q)%2=1)
    (hit : Hit (p*q) r k z d) (wt : a*b=k) (trace : z=a*p+b*q)
    (first : NoEarlier (p*q) r k)
    {u v : ℕ} (vp : 0<v) (vb : v<b) : d<Nat.dist (u*p) (v*q) := by
  by_contra! best
  obtain ⟨_,early,w,s⟩ := competitor_window pp.pos order.le ratio (by omega) hit.1 hit.2.2 wt trace vp vb best
  have small := (small_coordinates pp.pos order.le ratio rp cube w s).1
  have unit {x : ℕ} (pr : x.Prime) (less : u*v<x) : (u*v).Coprime x :=
    (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt w.1 less)).symm
  have co := Nat.coprime_mul_iff_right.mpr ⟨unit pp small,unit qp (small.trans order)⟩
  obtain ⟨c,h,t,e,cp,scaled,_,_,_,newHit,_⟩ := primitive_descent odd co w s
  have hle : h≤u*v := scaled ▸ Nat.le_mul_of_pos_left h (pow_pos cp 2)
  have tiny := (small_coordinates pp.pos order.le ratio rp cube newHit.1 newHit.2.2).2
  obtain ⟨_,_,_,gl,gh,_⟩ := proper_gcds newHit.1.1 tiny newHit.2.2
  exact first h t e (hle.trans_lt early) newHit gl gh

/-- The observed gap is exactly the absolute cross-product error. -/
theorem allocation_error {p q a b k z d : ℕ} (wt : a*b=k) (tr : z=a*p+b*q)
    (row : Row (p*q) k z d) : Nat.dist (a*p) (b*q)=d := by
  have diff := (distance_pair (a*p) (b*q)).1
  change z^2=d^2+4*k*(p*q) at row
  rw [tr,←wt] at row
  exact (Nat.pow_left_inj (by decide : 2≠0)).mp (by nlinarith only [diff,row])

theorem half_gap {p q r k z d : ℕ} (np : 0<p*q) (ratio : q≤2*p) (rp : 11≤r)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) : 2*d<p := by
  have cap := gap_cap win row
  have kp := win.1
  have height : 1<8*k*(r+1) := by nlinarith only [Nat.mul_le_mul (show 1≤k from kp) (show 12≤r+1 by omega)]
  have bound : 2*(r+1)*d^2<3*(p*q) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=8*k*(r+1))
    have strict := Nat.mul_lt_mul_of_pos_left (show 16*k*(r+1)+1<24*k*(r+1) by nlinarith only [height]) np
    nlinarith only [cap,strict]
  apply lt_of_not_ge
  intro tooBig
  have sq := Nat.pow_le_pow_left tooBig 2
  have lhs := Nat.mul_le_mul_right (d^2) (show 24≤2*(r+1) by omega)
  nlinarith only [bound,sq,lhs,Nat.mul_le_mul_left p ratio]

/-- Strict second-kind optimality, including competing numerators at the
same denominator. The additional small bound on r is automatic at full width. -/
theorem all_competitors {p q r k z d a b : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (odd : (p*q)%2=1)
    (hit : Hit (p*q) r k z d) (wt : a*b=k) (trace : z=a*p+b*q)
    (first : NoEarlier (p*q) r k)
    {u v : ℕ} (vp : 0<v) (vb : v≤b) (diff : (u,v)≠(a,b)) :
    Nat.dist (a*p) (b*q)<Nat.dist (u*p) (v*q) := by
  rw [allocation_error wt trace hit.2.2]
  rcases lt_or_eq_of_le vb with early|rfl
  · exact strict_record pp qp order ratio (by omega) cube odd hit wt trace first vp early
  · have ne : u≠a := by rintro rfl; exact diff rfl
    have half := half_gap (Nat.mul_pos pp.pos qp.pos) ratio rp hit.1 hit.2.2
    obtain ⟨al,ar⟩ := allocation_gap wt trace hit.2.2
    obtain ⟨_,ul,ur⟩ := distance_pair (u*p) (v*q)
    apply lt_of_not_ge
    intro le
    rcases lt_or_gt_of_ne ne with less|more
    · have step := Nat.mul_le_mul_right p (show u+1≤a from less)
      nlinarith only [step,ur,al,le,half]
    · have step := Nat.mul_le_mul_right p (show a+1≤u from more)
      nlinarith only [step,ul,ar,le,half]

private theorem int_distance (x y : ℕ) : (Nat.dist x y : ℤ)=|(x:ℤ)-y| := by
  rcases le_total x y with le|le
  · rw [Nat.dist_eq_sub_of_le le,Nat.cast_sub le,abs_of_nonpos (sub_nonpos.mpr (show (x:ℤ)≤y by exact_mod_cast le))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right le,Nat.cast_sub le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]

/-- The exact floor cube root of a balanced 2,048-bit prime product supplies
the height conditions automatically. The first successful multiplier admits a
reduced allocation that beats every other integer numerator with a positive
denominator no greater than its own. -/
theorem first_hit_full_width_record {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (bits : 2^2047≤p*q) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (hit : Hit (p*q) r k z d) (first : NoEarlier (p*q) r k) :
    ∃ a b : ℕ, 0<b ∧ b≤a ∧ a≤2*b ∧ a*b=k ∧ z=a*p+b*q ∧ a.Coprime b ∧
      (d:ℤ)=|(a:ℤ)*p-(b:ℤ)*q| ∧ ∀ (u : ℤ) (v : ℕ), 0<v → v≤b →
        (u,v)≠((a:ℤ),b) → (d:ℤ) < |u*p-(v:ℤ)*q| := by
  have huge : 11^3≤(2:ℕ)^2047 := (by decide : 11^3≤(2:ℕ)^11).trans (Nat.pow_le_pow_right (by decide) (by decide))
  have rlo : 11≤r := by
    by_contra! small
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (show r+1≤11 by omega) 3).trans (huge.trans bits))) top
  have pbig : 2<p := by
    apply lt_of_not_ge
    intro small
    have bound := Nat.mul_le_mul small (show q≤4 by omega)
    omega
  have odd := Nat.odd_iff.mp ((pp.odd_of_ne_two pbig.ne').mul (qp.odd_of_ne_two (pbig.trans order).ne'))
  have coord := small_coordinates pp.pos order.le ratio (by omega) cube hit.1 hit.2.2
  have gap := balanced_gap (Nat.mul_pos pp.pos qp.pos) ratio (by omega) hit.1 hit.2.2
  obtain ⟨a,b,wt,tr,ba,ab⟩ := narrow_allocation pp qp order ratio hit.1.1 (by omega) gap hit.2.2
  have primitive := (first_hit_full_width pp qp order ratio bits cube top hit first).1
  have co := QuotientStripAllocationRange.primitive_allocation primitive wt.symm tr
  have error := (congrArg (fun n : ℕ => (n:ℤ)) (allocation_error wt tr hit.2.2)).symm
  rw [int_distance] at error
  push_cast at error
  refine ⟨a,b,Nat.pos_of_mul_pos_left (wt ▸ hit.1.1),ba,ab,wt,tr,co,error,?_⟩
  intro u v vp vb ne
  rcases le_or_gt 0 u with pos|neg
  · lift u to ℕ using pos
    have diff : (u,v)≠(a,b) := by intro eqn; exact ne (congrArg (fun t : ℕ × ℕ => ((t.1:ℤ),t.2)) eqn)
    have best := all_competitors pp qp order ratio rlo cube odd hit wt tr first vp vb diff
    rw [allocation_error wt tr hit.2.2] at best
    have cast : (d:ℤ)<Nat.dist (u*p) (v*q) := by exact_mod_cast best
    rw [int_distance] at cast
    push_cast at cast
    exact cast
  · have up := mul_nonpos_of_nonpos_of_nonneg neg.le (Nat.cast_nonneg p)
    have qv : (q:ℤ)≤(v:ℤ)*q := by exact_mod_cast Nat.le_mul_of_pos_left q vp
    have dq : (d:ℤ)<q := by exact_mod_cast gap.trans order
    rw [abs_of_nonpos (by linarith only [up,qv,(Nat.cast_nonneg q : (0:ℤ)≤q)])]
    linarith only [dq,qv,up]

/-- The first successful allocation is an ordinary continued-fraction
convergent of the true prime ratio. The same fraction occurs in the finite
Euclidean calculation on the two primes. -/
theorem first_hit_full_width_convergent {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (bits : 2^2047≤p*q) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (hit : Hit (p*q) r k z d) (first : NoEarlier (p*q) r k) :
    ∃ a b : ℕ, 0<b ∧ b≤a ∧ a≤2*b ∧ a*b=k ∧ z=a*p+b*q ∧ a.Coprime b ∧
      (d:ℤ)=|(a:ℤ)*p-(b:ℤ)*q| ∧
      (∃ i, (a:ℚ)/b=((q:ℝ)/p).convergent i) ∧
      ∃ j≤p, let t := UpperConvergentDeficit.indexed j q p ⟨0,1⟩ ⟨1,0⟩
             (a:ℚ)/b=(t.a:ℚ)/t.b := by
  obtain ⟨a,b,bp,ba,ab,wt,tr,co,err,record⟩ := first_hit_full_width_record pp qp order ratio bits cube top hit first
  have convergent := RationalRecordConvergent.of_integer_record pp.pos (bp.trans_le ba) bp co (by
    rw [←err]
    exact record)
  exact ⟨a,b,bp,ba,ab,wt,tr,co,err,convergent,RationalRecordConvergent.euclidean_witness pp.pos convergent⟩

open UpperConvergentDeficit (indexed step agreement)

/-- Consecutive rows have determinant of absolute value one. The Fibonacci
bounds retain the different starting indices of the two coordinates. -/
private structure RowBounds (t : ℕ) (y z : UpperConvergentDeficit.Row) : Prop where
  det : y.a*z.b=z.a*y.b+1 ∨ z.a*y.b=y.a*z.b+1
  prevA : Nat.fib (t+1)≤y.a
  prevB : Nat.fib t≤y.b
  currA : Nat.fib (t+2)≤z.a
  currB : Nat.fib (t+1)≤z.b

private theorem RowBounds.primitive {t : ℕ} {y z : UpperConvergentDeficit.Row} (h : RowBounds t y z) : z.a.Coprime z.b := by
  have numerator := dvd_mul_of_dvd_left (Nat.gcd_dvd_left z.a z.b) y.b
  have denominator := dvd_mul_of_dvd_right (Nat.gcd_dvd_right z.a z.b) y.a
  apply Nat.eq_one_of_dvd_one
  rcases h.det with det|det
  · exact (Nat.dvd_add_iff_right numerator).mpr (det ▸ denominator)
  · exact (Nat.dvd_add_iff_right denominator).mpr (det ▸ numerator)

private theorem RowBounds.advance {t c : ℕ} {y z : UpperConvergentDeficit.Row} (h : RowBounds t y z) (cp : 0<c) :
    RowBounds (t+1) z (step y z c) := by
  refine ⟨?_,h.currA,h.currB,?_,?_⟩
  · rcases h.det with left|right
    · right
      dsimp only [step]
      nlinarith only [left]
    · left
      dsimp only [step]
      nlinarith only [right]
  · rw [Nat.fib_add_two (n:=t+1)]
    exact Nat.add_le_add h.prevA (h.currA.trans (Nat.le_mul_of_pos_left _ cp))
  · rw [show t+1+1=t+2 by omega,Nat.fib_add_two (n:=t)]
    exact Nat.add_le_add h.prevB (h.currB.trans (Nat.le_mul_of_pos_left _ cp))

/-- Once division ends, use the first index of the final row. Through that
index, every next quotient is positive, giving Fibonacci growth. -/
private theorem row_growth (i : ℕ) {u v t : ℕ} {x y : UpperConvergentDeficit.Row} (vp : 0<v)
    (h : RowBounds t y (step x y (u/v))) :
    let z := indexed i u v x y
    ∃ j ≤ i, z=indexed j u v x y ∧ z.a.Coprime z.b ∧ Nat.fib (t+j+2)≤z.a ∧ Nat.fib (t+j+1)≤z.b := by
  induction i generalizing u v t x y with
  | zero =>
    exact ⟨0,le_rfl,rfl,by simpa only [indexed,if_neg vp.ne'] using h.primitive,
      by simpa only [Nat.add_zero,indexed,if_neg vp.ne'] using h.currA,
      by simpa only [Nat.add_zero,indexed,if_neg vp.ne'] using h.currB⟩
  | succ i ih =>
    by_cases stop : u%v=0
    · have repeated : indexed (i+1) u v x y=step x y (u/v) := by
        rw [indexed,if_neg vp.ne',stop]
        cases i <;> simp [indexed]
      exact ⟨0,Nat.zero_le _,by simpa only [indexed,if_neg vp.ne'] using repeated,
        repeated ▸ h.primitive,by simpa only [Nat.add_zero,repeated] using h.currA,
        by simpa only [Nat.add_zero,repeated] using h.currB⟩
    · have rp := Nat.pos_of_ne_zero stop
      have cp := Nat.div_pos (Nat.mod_lt u vp).le rp
      obtain ⟨j,bound,same,co,anum,bden⟩ := ih rp (h.advance cp)
      refine ⟨j+1,Nat.succ_le_succ bound,?_,?_,?_,?_⟩
      · simpa only [indexed,if_neg vp.ne'] using same
      · simpa only [indexed,if_neg vp.ne'] using co
      · simpa only [indexed,if_neg vp.ne',show t+1+j=t+(j+1) by omega] using anum
      · simpa only [indexed,if_neg vp.ne',show t+1+j=t+(j+1) by omega] using bden

private theorem growth_from_start (i q p : ℕ) (pp : 0<p) (order : p≤q) :
    let z := indexed i q p ⟨0,1⟩ ⟨1,0⟩
    ∃ j ≤ i, z=indexed j q p ⟨0,1⟩ ⟨1,0⟩ ∧ z.a.Coprime z.b ∧ Nat.fib (j+2)≤z.a ∧ Nat.fib (j+1)≤z.b := by
  have bounds : RowBounds 0 ⟨1,0⟩ (step ⟨0,1⟩ ⟨1,0⟩ (q/p)) := by
    refine ⟨Or.inl ?_,by decide,by decide,?_,?_⟩
    · simp [step]
    · simpa only [step,Nat.zero_add,Nat.mul_one,Nat.fib_two] using Nat.div_pos order pp
    · simp [step]
  simpa only [Nat.zero_add] using row_growth i pp bounds

/-- An actual 2,048-bit product bounds the winning Euclidean row by index
491 (492 positions counting row zero). Both coordinates are those of the
reduced allocation. Enumerating these rows uses the two hidden primes. -/
theorem first_hit_index_491 {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (ratio : q≤2*p) (bits : 2^2047≤p*q) (hi : p*q<2^2048)
    (cube : r^3≤p*q) (top : p*q<(r+1)^3) (hit : Hit (p*q) r k z d) (first : NoEarlier (p*q) r k) :
    ∃ a b j : ℕ, j≤491 ∧ a*b=k ∧ z=a*p+b*q ∧ a.Coprime b ∧
      (d:ℤ)=|(a:ℤ)*p-(b:ℤ)*q| ∧ indexed j q p ⟨0,1⟩ ⟨1,0⟩=⟨a,b⟩ ∧
      (a:ℚ)/b=((q:ℝ)/p).convergent j := by
  obtain ⟨a,b,bp,ba,ab,wt,tr,co,err,_,i,_,frac⟩ :=
    first_hit_full_width_convergent pp qp order ratio bits cube top hit first
  let w := indexed i q p ⟨0,1⟩ ⟨1,0⟩
  change (a:ℚ)/b=(w.a:ℚ)/w.b at frac
  obtain ⟨j,_,same,coprime,num,den⟩ := growth_from_start i q p pp.pos order.le
  change w=indexed j q p ⟨0,1⟩ ⟨1,0⟩ at same
  change w.a.Coprime w.b at coprime
  change Nat.fib (j+2)≤w.a at num
  change Nat.fib (j+1)≤w.b at den
  have wb := (Nat.fib_pos.mpr (by omega : 0<j+1)).trans_le den
  have coordinates := Rat.div_int_inj (by exact_mod_cast bp : 0<(b:ℤ)) (by exact_mod_cast wb : 0<(w.b:ℤ))
    (by simpa using co : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs)
    (by simpa using coprime : (w.a:ℤ).natAbs.Coprime (w.b:ℤ).natAbs) (by simpa using frac)
  have ac : a=w.a := by exact_mod_cast coordinates.1
  have bc : b=w.b := by exact_mod_cast coordinates.2
  have index : j≤491 := by
    apply le_of_not_gt
    intro far
    have lower := Nat.mul_le_mul ((Nat.fib_mono (show 494≤j+2 by omega)).trans num)
      ((Nat.fib_mono (show 493≤j+1 by omega)).trans den)
    rw [←ac,←bc,wt] at lower
    have threshold : (2:ℕ)^2048≤(Nat.fib 494*Nat.fib 493)^3 := by norm_num
    exact (not_lt_of_ge (threshold.trans ((Nat.pow_le_pow_left (lower.trans hit.1.2.1) 3).trans cube))) hi
  have equal : w=⟨a,b⟩ := by rw [ac,bc]
  refine ⟨a,b,j,index,wt,tr,co,err,same.symm.trans equal,?_⟩
  simpa only [←same,←ac,←bc] using agreement q p j pp.pos

/-- The first proper hit at 2257 has allocation 3/2 and violates the
sufficient Legendre threshold 2*b*d<p. -/
theorem first_outside_legendre :
    37*61=2257 ∧ Nat.Prime 37 ∧ Nat.Prime 61 ∧ 13^3≤2257 ∧ 2257<14^3 ∧
    Hit 2257 13 6 233 11 ∧ (233+11).gcd 2257=61 ∧ NoEarlier 2257 13 6 ∧
    3*37+2*61=233 ∧ 37<2*2*11 := by
  have genuine : Hit 2257 13 6 233 11 := by unfold Hit Window Congruence Row denominator; decide
  have no : NoEarlier 2257 13 6 := by
    intro h s e small earlier _ _
    have lo := earlier.1.2.2.1
    have hi := earlier.1.2.2.2
    have kp := earlier.1.1
    have congr := earlier.2.1
    have exclude (H s t : ℕ) (range : 4*H*2257≤s^2)
        (upper : (s*denominator 13 H)^2≤4*H*2257*(denominator 13 H+1)^2)
        (flo : t^2<4*H*2257)
        (ceil : 4*H*2257*(denominator 13 H+1)^2<((t+1)*denominator 13 H)^2) : False := by
      have sgt := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (flo.trans_le range)
      have below := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (upper.trans_lt ceil)
      exact (not_lt_of_ge (Nat.mul_le_mul_right _ sgt)) below
    have cases : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact exclude 1 s 95 lo hi (by decide) (by decide)
    · exact exclude 2 s 134 lo hi (by decide) (by decide)
    · have left : 164<s := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp ((by decide : 164^2<4*3*2257).trans_le lo)
      have right := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (hi.trans_lt
        (by decide : 4*3*2257*(denominator 13 3+1)^2<(166*denominator 13 3)^2))
      have bound := Nat.lt_of_mul_lt_mul_right right
      have eq : s=165 := by omega
      subst s
      exact (by unfold Congruence; decide : ¬Congruence 2257 3 165) congr
    · exact exclude 4 s 190 lo hi (by decide) (by decide)
    · exact exclude 5 s 212 lo hi (by decide) (by decide)
  exact ⟨by decide,by decide,by decide,by decide,by decide,genuine,by decide,no,by decide,by decide⟩

/-- The later proper hit at 493 has a worse approximation than the earlier
2/1. The strict record conclusion uses the first successful multiplier. -/
theorem later_without_record :
    17*29=493 ∧ Nat.Prime 17 ∧ Nat.Prime 29 ∧ 7^3≤493 ∧ 493<8^3 ∧
    Hit 493 7 2 63 5 ∧ (63+5).gcd 493=17 ∧ Hit 493 7 6 109 7 ∧ (109+7).gcd 493=29 ∧
    Nat.dist (2*17) (1*29)<Nat.dist (3*17) (2*29) := by
  unfold Hit Window Congruence Row denominator Nat.dist
  decide +kernel

end PrimeFactors.QuotientStripBestApproximation
