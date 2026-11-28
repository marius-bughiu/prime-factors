import PrimeFactors.QuotientStripGlobalSquare
import PrimeFactors.ShiftedEndpointPopulation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Excluding weighted traces by the possible divisors of their multiplier

Write a candidate square as `z² = d² + 4kN`, where `N = pq` is a product
of distinct primes. For `z < N`, the two positive roots of the associated
quadratic must contain opposite primes. Their sum has the form `ap + bq`
for some `ab = k`. A public bound `L ≤ p ≤ U` constrains all such allocations
even when the weights which produced the candidate differ from `(a,b)`.

At fixed `a`, the continuous range of the sum is the image of `[aL,aU]`
under `x ↦ x + kN/x`. For a content-normalized multiplier, only coprime
allocations can occur. A cap on the discriminant then places the coefficient
`a` in an integer interval using only products and comparisons.
-/

namespace PrimeFactors.QuotientStripAllocationRange

/-- t=√(kN) and x=a*p, where a|k is the hidden allocation. -/
noncomputable def f (t x : ℝ) := x+t^2/x

theorem excess {t x : ℝ} (xp : 0<x) : f t x - 2*t = (x-t)^2/x := by
  unfold f; field_simp; ring

theorem difference {t x y : ℝ} (xp : 0<x) (yp : 0<y) :
    f t y-f t x = (y-x)*(x*y-t^2)/(x*y) := by
  unfold f; field_simp; ring

private theorem falling {t x y : ℝ} (xp : 0<x) (xy : x≤y) (yt : y≤t) :
    f t y ≤ f t x := by
  apply sub_nonpos.mp
  rw [difference xp (xp.trans_le xy)]
  apply div_nonpos_of_nonpos_of_nonneg _ (mul_nonneg xp.le (xp.le.trans xy))
  apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr xy)
  exact sub_nonpos.mpr ((mul_le_mul (xy.trans yt) yt (xp.le.trans xy) (xp.le.trans (xy.trans yt))).trans_eq (pow_two t).symm)

private theorem rising {t x y : ℝ} (tp : 0<t) (tx : t≤x) (xy : x≤y) :
    f t x ≤ f t y := by
  apply sub_nonneg.mp
  rw [difference (tp.trans_le tx) (tp.trans_le (tx.trans xy))]
  apply div_nonneg _ (mul_nonneg (tp.le.trans tx) (tp.le.trans (tx.trans xy)))
  apply mul_nonneg (sub_nonneg.mpr xy)
  apply sub_nonneg.mpr
  rw [pow_two]
  exact mul_le_mul tx (tx.trans xy) tp.le (tp.le.trans tx)

/-- The closest point to the stationary center in the scaled factor interval. -/
def closest (t l u : ℝ) := max l (min t u)

theorem extremal {t l u : ℝ} (tp : 0<t) (lp : 0<l) (lu : l≤u) {x : ℝ}
    (lx : l≤x) (xu : x≤u) :
    f t (closest t l u) ≤ f t x ∧ f t x ≤ max (f t l) (f t u) := by
  have xp := lp.trans_le lx
  by_cases lt : t<l
  · rw [closest,min_eq_left (lt.le.trans lu),max_eq_left lt.le]
    exact ⟨rising tp lt.le lx,(rising tp (lt.le.trans lx) xu).trans (le_max_right ..)⟩
  by_cases ut : u<t
  · rw [closest,min_eq_right ut.le,max_eq_right lu]
    exact ⟨falling xp xu ut.le,(falling lp lx (xu.trans ut.le)).trans (le_max_left ..)⟩
  have ltc : l≤t := le_of_not_gt lt
  have tcu : t≤u := le_of_not_gt ut
  rw [closest,min_eq_left tcu,max_eq_right ltc]
  constructor
  · rcases le_total x t with xt|tx
    · exact falling xp xt le_rfl
    · exact rising tp le_rfl tx
  · rcases le_total x t with xt|tx
    · exact (falling lp lx xt).trans (le_max_left ..)
    · exact (rising tp tx xu).trans (le_max_right ..)

/-- Exact criterion for a trace interval to intersect the real relaxation
at one allocation. It covers both branches, including the stationary point. -/
theorem window {t l u s h : ℝ} (tp : 0<t) (lp : 0<l) (lu : l≤u) (sh : s≤h) :
    (∃ x : ℝ, l≤x ∧ x≤u ∧ s≤f t x ∧ f t x≤h) ↔
      f t (closest t l u)≤h ∧ s≤max (f t l) (f t u) := by
  constructor
  · rintro ⟨x,lx,xu,lo,hi⟩
    obtain ⟨lb,ub⟩ := extremal tp lp lu lx xu
    exact ⟨lb.trans hi,lo.trans ub⟩
  · rintro ⟨below,above⟩
    let v := closest t l u
    have lv : l≤v := le_max_left _ _
    have vu : v≤u := max_le lu (min_le_right _ _)
    let w := max s (f t v)
    have sw : s≤w := le_max_left _ _
    have wh : w≤h := max_le sh below
    have fw : f t v≤w := le_max_right _ _
    have cf {a b : ℝ} (ap : 0<a) : ContinuousOn (f t) (Set.Icc a b) := by
      intro x mem
      exact (continuousAt_id.add (continuousAt_const.div continuousAt_id (ap.trans_le mem.1).ne')).continuousWithinAt
    rcases le_total (f t l) (f t u) with hu|hl
    · rw [max_eq_right hu] at above
      have up : w≤f t u := max_le above ((extremal tp lp lu lv vu).2.trans_eq (max_eq_right hu))
      obtain ⟨x,hx,fx⟩ := intermediate_value_Icc vu (cf (lp.trans_le lv)) (show w∈Set.Icc (f t v) (f t u) from ⟨fw,up⟩)
      exact ⟨x,lv.trans hx.1,hx.2,fx ▸ sw,fx ▸ wh⟩
    · rw [max_eq_left hl] at above
      have up : w≤f t l := max_le above ((extremal tp lp lu lv vu).2.trans_eq (max_eq_left hl))
      obtain ⟨x,hx,fx⟩ := intermediate_value_Icc' lv (cf lp) (show w∈Set.Icc (f t v) (f t l) from ⟨fw,up⟩)
      exact ⟨x,hx.1,hx.2.trans vu,fx ▸ sw,fx ▸ wh⟩

/-- On a content-normalized square, an allocation must be a pair of unitary
divisors, ruling out all noncoprime allocations. -/
theorem primitive_allocation {a b p q z k : ℕ} (cop : (z^2).Coprime k)
    (weight : k=a*b) (trace : z=a*p+b*q) : a.Coprime b := by
  have da := Nat.gcd_dvd_left a b
  have db := Nat.gcd_dvd_right a b
  have dz : a.gcd b∣z := trace ▸ dvd_add (dvd_mul_of_dvd_left da p) (dvd_mul_of_dvd_left db q)
  have dk : a.gcd b∣k := weight ▸ dvd_mul_of_dvd_left da b
  exact Nat.dvd_one.mp (cop ▸ Nat.dvd_gcd (dz.trans (dvd_pow_self _ (by decide : 2≠0))) dk)

/-- A square trace in the entire query interval [s,h] supplies an
allocation with s-C ≤ 2*a*U and 2*a*L ≤ h+C. Any integral upper
bound C for the largest possible square root suffices. -/
theorem divisor_window {k n p q a b z s h L U C : ℤ}
    (a0 : 0≤a) (c0 : 0≤C) (z0 : 0≤z) (lp : L≤p) (pu : p≤U)
    (sz : s≤z) (zh : z≤h) (wt : k=a*b) (prod : n=p*q)
    (trace : z=a*p+b*q) (bound : h^2-4*k*n≤C^2) :
    s-C≤2*a*U ∧ 2*a*L≤h+C := by
  have hz : z^2≤h^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr zh) (show 0≤h+z by omega)]
  have d : (2*a*p-z)^2=z^2-4*k*n := by rw [wt,prod,trace]; ring
  have sq : (2*a*p-z)^2≤C^2 := by linarith
  have mag : -C≤2*a*p-z ∧ 2*a*p-z≤C := by
    rw [← abs_le]
    exact (sq_le_sq.mp sq).trans_eq (abs_of_nonneg c0)
  have left := mul_le_mul_of_nonneg_left lp (by omega : 0≤2*a)
  have right := mul_le_mul_of_nonneg_left pu (by omega : 0≤2*a)
  constructor <;> linarith

/-- A true primitive global square must supply one of the eligible unitary
divisors of k. Inputs are integer trace bounds and a public bound on p.
For an unnormalized row, first use QuotientStripGlobalSquare.normalize. -/
theorem eligible_allocation {p q k z d L U s h C : ℕ}
    (pp : p.Prime) (qp : q.Prime) (distinct : p≠q) (kp : 0<k)
    (small : z<p*q) (primitive : (z^2).Coprime k)
    (lp : L≤p) (pu : p≤U) (sz : s≤z) (zh : z≤h)
    (cap : h^2≤C^2+4*k*(p*q)) (row : QuotientStripGlobalSquare.Row (p*q) k z d) :
    ∃ a b : ℕ, k=a*b ∧ a.Coprime b ∧ z=a*p+b*q ∧
      s≤2*a*U+C ∧ 2*a*L≤h+C := by
  obtain ⟨A,B,ap,bp,sum,prod⟩ :=
    QuotientStripGlobalSquare.positive_pair (Nat.mul_pos pp.pos qp.pos) kp row
  have smallA : A<p*q := by omega
  have smallB : B<p*q := by omega
  have gcdLow : 1<(p*q).gcd A := by
    have gp := Nat.gcd_pos_of_pos_right (p*q) ap
    by_contra! one
    have cop : (p*q).Coprime A := by change (p*q).gcd A=1; omega
    have divides : p*q∣A*B := prod ▸ dvd_mul_left _ _
    exact (Nat.not_dvd_of_pos_of_lt bp smallB) (cop.dvd_of_dvd_mul_left divides)
  have gcdHigh := (Nat.le_of_dvd ap (Nat.gcd_dvd_right (p*q) A)).trans_lt smallA
  obtain ⟨b,a,wt,trace⟩ := ShiftedEndpointPopulation.allocation pp qp distinct prod gcdLow gcdHigh
  rw [sum] at trace
  have w : k=a*b := wt.trans (Nat.mul_comm b a)
  have bd : (h:ℤ)^2-4*k*(p*q)≤(C:ℤ)^2 := by
    have hz : (h:ℤ)^2≤(C:ℤ)^2+4*k*(p*q) := by exact_mod_cast cap
    linarith
  obtain ⟨left,right⟩ := divisor_window (n:=(p:ℤ)*q) (p:=(p:ℤ)) (q:=(q:ℤ))
    (a:=a) (b:=b) (C:=C) (z:=z) (s:=s) (h:=h) (k:=k) (L:=L) (U:=U)
    (by positivity) (by positivity) (by positivity) (by exact_mod_cast lp)
    (by exact_mod_cast pu) (by exact_mod_cast sz) (by exact_mod_cast zh)
    (by exact_mod_cast w) rfl (by exact_mod_cast trace) bd
  exact ⟨a,b,w,primitive_allocation primitive w trace,trace,
    by exact_mod_cast (show (s:ℤ)≤2*a*U+C by linarith), by exact_mod_cast right⟩

/-- Integer endpoint comparisons for an allocation which survives the
coefficient window. These are the three comparisons in the bounded scan.
They apply to the actual sum without evaluating a square root. -/
theorem endpoint_tests {N a b p q z L U : ℤ}
    (ap : 0 ≤ a) (bp : 0 ≤ b) (qp : 0 ≤ q) (Lpos : 0 < L)
    (lp : L ≤ p) (pu : p ≤ U) (prod : N = p*q) (trace : z = a*p + b*q) :
    (b*N ≤ a*L^2 → a*L^2 + b*N ≤ z*L) ∧
    (a*U^2 ≤ b*N → a*U^2 + b*N ≤ z*U) ∧
    (z*L ≤ a*L^2 + b*N ∨ z*U ≤ a*U^2 + b*N) := by
  have factor (x : ℤ) : a*x^2 + b*N - z*x = (x-p)*(a*x-b*q) := by
    rw [prod,trace]; ring
  have bq := mul_nonneg bp qp
  have Upos := Lpos.trans_le (lp.trans pu)
  constructor
  · intro bound
    have y : b*q ≤ a*L := by
      by_contra! bad
      rw [prod] at bound
      nlinarith only [bound,mul_pos Lpos (sub_pos.mpr bad),
        mul_nonneg bq (sub_nonneg.mpr lp)]
    have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lp) (sub_nonneg.mpr y)
    linarith only [this,factor L]
  constructor
  · intro bound
    have y : a*U ≤ b*q := by
      by_contra! bad
      rw [prod] at bound
      nlinarith only [bound,mul_pos Upos (sub_pos.mpr bad),
        mul_nonneg bq (sub_nonneg.mpr pu)]
    have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr pu) (sub_nonpos.mpr y)
    linarith only [this,factor U]
  · rcases le_total (a*L) (b*q) with left | right
    · left
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lp) (sub_nonpos.mpr left)
      linarith only [this,factor L]
    · right
      have up := right.trans (mul_le_mul_of_nonneg_left (lp.trans pu) ap)
      have := mul_nonneg (sub_nonneg.mpr pu) (sub_nonneg.mpr up)
      linarith only [this,factor U]

/-- If a complete interval at one multiplier contains no eligible unitary
allocation, every primitive trace in it fails the global square test. Both
bounds on the hidden factor must hold for the same prime. -/
theorem excludes_interval {p q k L U s h C : ℕ}
    (pp : p.Prime) (qp : q.Prime) (distinct : p ≠ q) (kp : 0 < k)
    (small : h < p*q) (lp : L ≤ p) (pu : p ≤ U)
    (cap : h^2 ≤ C^2 + 4*k*(p*q))
    (empty : ∀ a b : ℕ, k = a*b → a.Coprime b →
      s ≤ 2*a*U + C → 2*a*L ≤ h + C → False) :
    ∀ z d, s ≤ z → z ≤ h → (z^2).Coprime k →
      ¬ QuotientStripGlobalSquare.Row (p*q) k z d := by
  intro z d sz zh prim row
  obtain ⟨a,b,wt,cop,_,lo,hi⟩ :=
    eligible_allocation pp qp distinct kp (zh.trans_lt small) prim lp pu sz zh cap row
  exact empty a b wt cop lo hi

/-- The scan computes the gcd against the full product. Whenever it divides
the multiplier, the published weight-normalization theorem applies to the same
gcd. This guard also works for a multiplier sharing a prime with N. -/
theorem full_gcd_eq_weight {N k z : ℕ} (within : (z^2).gcd (k*N) ∣ k) :
    (z^2).gcd (k*N) = (z^2).gcd k := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) within
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left ..)
      ((Nat.gcd_dvd_right ..).trans (dvd_mul_right k N))

/-- Checked integer certificate for the normalized 24-bit trace. The two
bounds force a = 2. That coefficient cannot divide the reduced weight 3. -/
theorem control_empty {a b : ℕ} (weight : 3 = a*b)
    (lower : 11836 ≤ 2*a*3416 + 128) (upper : 2*a*2851 ≤ 11836 + 128) : False := by
  have only : a = 2 := by omega
  rw [only] at weight
  exact (by decide : ¬ (2 : ℕ) ∣ 3) ⟨b,weight⟩

/-- The upper bound on the larger prime gives both endpoints used by the
24-bit control. The exclusion proof needs only that published bound and N.
It transports the result back to the original unnormalized trace. -/
theorem control_under_partner_bound {p q : ℕ}
    (pp : p.Prime) (qp : q.Prime) (order : p < q) (product : p*q = 11673331)
    (partner : q ≤ 4095) (d : ℕ) :
    ¬ QuotientStripGlobalSquare.Row 11673331 12 23672 d := by
  have lo : 2851 ≤ p := by
    by_contra! short
    have := Nat.mul_le_mul (show p ≤ 2850 by omega) partner
    omega
  have hi : p ≤ 3416 := by
    by_contra! large
    have lower : 3417 ≤ p := by omega
    have := Nat.mul_le_mul lower (lower.trans order.le)
    omega
  have empty := excludes_interval (k := 3) (L := 2851) (U := 3416)
    (s := 11836) (h := 11836) (C := 128) pp qp order.ne (by decide)
    (by rw [product]; decide) lo hi (by rw [product]; decide)
    (fun _ _ wt _ low high => control_empty wt low high)
  rw [product] at empty
  intro row
  obtain ⟨e,_,reduced⟩ := (QuotientStripGlobalSquare.normalize (N := 11673331)
    (k := 12) (z := 23672) (c := 2) (by decide) (by decide)).2.2.2 d |>.mp row
  exact empty 11836 e (by decide) (by decide) (by decide) reduced

/-- The public control satisfies the hypotheses used to reject its trace. -/
theorem control_reject (d : ℕ) : ¬ QuotientStripGlobalSquare.Row 11673331 12 23672 d :=
  control_under_partner_bound (p := 3089) (q := 3779)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) d

end PrimeFactors.QuotientStripAllocationRange
