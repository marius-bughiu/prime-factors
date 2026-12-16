import PrimeFactors.TiltedPhases

/-! Scale the search interval by the visible shortfall P² - N. -/
namespace PrimeFactors.TiltedExtent

/-- The two numerics use the same boundary argument. -/
private theorem bilinear {u v P A B C : ℤ} (up : 0 ≤ u) (vp : 0 ≤ v)
    (pp : 0 < P) (uc : 2*u ≤ P) (region : 2*(P*u+P*v-u*v) ≤ P^2)
    (bp : 0 ≤ B)
    (poly : 0 ≤ 2*(A-B)*u^2+(2*B-A-2*C)*P*u+C*P^2) :
    A*u*v ≤ B*P*u+C*P*v := by
  by_cases small : A*u ≤ C*P
  · have h := mul_le_mul_of_nonneg_right small vp
    linarith only [h, show 0 ≤ B*P*u by positivity]
  have h := mul_le_mul_of_nonneg_left region (sub_nonneg.mpr (le_of_not_ge small))
  apply le_of_mul_le_mul_left _ (show 0 < 2*(P-u) by omega)
  linear_combination h + P*poly

/-- K=1 always works. A larger K permits a wider range of nearly equal
weights when the product is closer to the top of its interval. -/
theorem vertices {p q P K : ℤ} (pp : 0 < p) (pc : p ≤ P) (qc : q ≤ P)
    (kp : 1 ≤ K) (size : 2*K*(P^2-p*q) ≤ P^2) :
    600*K*(P-p)*(P-q) ≤ 103*(P^2-p*q) ∧
    25*(8*K*(P-p)*(P-q)+2*(P-p)*(P+q)) ≤ 103*(P^2-p*q) := by
  let u := K*(P-p)
  let v := K*(P-q)
  have pos := pp.trans_le pc
  have k : 0 < K := by omega
  have ul : 0 ≤ u := mul_nonneg k.le (sub_nonneg.mpr pc)
  have vl : 0 ≤ v := mul_nonneg k.le (sub_nonneg.mpr qc)
  have uc : 2*u ≤ P := by
    apply le_of_mul_le_mul_left _ pos
    dsimp [u]
    linear_combination size + 2*K*p*qc
  have smaller : P*u+P*v-u*v ≤ K*(P^2-p*q) := by
    dsimp [u,v]
    have h := mul_nonneg (mul_nonneg k.le (sub_nonneg.mpr kp))
      (mul_nonneg (sub_nonneg.mpr pc) (sub_nonneg.mpr qc))
    linear_combination h
  have region : 2*(P*u+P*v-u*v) ≤ P^2 := by linarith only [size,smaller]
  have h := bilinear (A:=703) (B:=103) (C:=103) ul vl pos uc region (by decide)
    (by nlinarith only [sq_nonneg (2400*u-703*P),sq_nonneg P])
  have t := bilinear (A:=253) (B:=3) (C:=103) ul vl pos uc region (by decide)
    (by nlinarith only [sq_nonneg (1000*u-453*P),sq_nonneg P])
  constructor
  · apply le_of_mul_le_mul_left _ k
    dsimp [u,v] at h smaller
    linear_combination h + 103*smaller
  · apply le_of_mul_le_mul_left _ k
    dsimp [u,v] at t smaller
    linear_combination t + 53*smaller

private theorem mix {p q P K c d R : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (kp : 1 ≤ K) (size : 2*K*(P^2-p*q) ≤ P^2)
    (endcap : K*|d| ≤ 2*R) (slope : |c|+8*K*|d| ≤ 24*R) :
    25*K*((P-p)*(P*(c+d)-(c-d)*q)) ≤ 103*R*(P^2-p*q) := by
  obtain ⟨straight,corner⟩ := vertices pp pc qc kp size
  have h := mul_le_mul_of_nonneg_left straight (sub_nonneg.mpr endcap)
  have b := mul_le_mul_of_nonneg_left corner (show 0 ≤ K*|d| from mul_nonneg (by omega) (abs_nonneg d))
  have c' := mul_le_mul_of_nonneg_right
    (show c+8*K*|d| ≤ 24*R from (add_le_add_right (le_abs_self c) _).trans slope)
    (mul_nonneg (sub_nonneg.mpr pc) (sub_nonneg.mpr qc))
  have d' := mul_le_mul_of_nonneg_right (le_abs_self d)
    (mul_nonneg (sub_nonneg.mpr pc) (show 0 ≤ P+q by omega))
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 2)
  linear_combination h + b + 50*K*c' + 50*K*d'

/-- The same public maximum of the two endpoints works in either order. -/
theorem envelope {p q P K c d R : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (kp : 1 ≤ K) (size : 2*K*(P^2-p*q) ≤ P^2)
    (ap : 0 < c+d) (endcap : K*|d| ≤ 2*R) (slope : |c|+8*K*|d| ≤ 24*R) :
    0 ≤ TiltedUnordered.top P (p*q) (c+d) (c-d) - P*((c+d)*p+(c-d)*q) ∧
    25*K*(TiltedUnordered.top P (p*q) (c+d) (c-d) - P*((c+d)*p+(c-d)*q)) ≤ 103*R*(P^2-p*q) := by
  have right : (c+d)*(p*q)+(c-d)*P^2-P*((c+d)*p+(c-d)*q) =
      (P-q)*(P*(c-d)-(c+d)*p) := by ring
  have left : (c+d)*P^2+(c-d)*(p*q)-P*((c+d)*p+(c-d)*q) =
      (P-p)*(P*(c+d)-(c-d)*q) := by ring
  rw [TiltedUnordered.top, ← max_sub_sub_right, right, left]
  constructor
  · rcases le_total (c+d) (c-d) with h|h
    · apply le_max_of_le_left
      apply mul_nonneg (sub_nonneg.mpr qc)
      nlinarith only [mul_le_mul_of_nonneg_left h (pp.le.trans pc),
        mul_le_mul_of_nonneg_left pc ap.le]
    · apply le_max_of_le_right
      apply mul_nonneg (sub_nonneg.mpr pc)
      nlinarith only [mul_le_mul_of_nonneg_right h qp.le, mul_le_mul_of_nonneg_left qc ap.le]
  · rw [mul_max_of_nonneg _ _ (show (0:ℤ) ≤ 25*K by omega)]
    refine max_le ?_ (mix pp qp pc qc kp size endcap slope)
    have h := mix (c:=c) (d:=-d) qp pp qc pc kp (by rwa [mul_comm q p])
      (by rwa [abs_neg]) (by rwa [abs_neg])
    rw [mul_comm q p] at h
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using h

/-- Recenter an already stationary trace. No new direction, residues
or guesses about either prime are required when K=1. -/
theorem interval {p q P K c d R L H r : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (kp : 1 ≤ K) (size : 2*K*(P^2-p*q) ≤ P^2)
    (ap : 0 < c+d) (endcap : K*|d| ≤ 2*R) (slope : |c|+8*K*|d| ≤ 24*R)
    (lp : 0 < L) (res : L ∣ (c+d)*p+(c-d)*q-r)
    (price : 103*R*(P^2-p*q) < 25*K*P*L*(2*H-1)) :
    ∃ i : ℤ, |i| < H ∧ (c+d)*p+(c-d)*q =
      TiltedTraceBand.center P (TiltedUnordered.top P (p*q) (c+d) (c-d)) r L H + L*i := by
  obtain ⟨lo,hi⟩ := envelope pp qp pc qc kp size ap endcap slope
  refine TiltedTraceBand.index (K:=25*K) (pp.trans_le pc) lp (by omega) res lo ?_
  linear_combination 4*hi + 4*price

open private PrimeFactors.TiltedHexagon.Samples PrimeFactors.TiltedHexagon.point
  PrimeFactors.TiltedHexagon.inside PrimeFactors.TiltedHexagon.unique from PrimeFactors.TiltedHexagon

/-- Label one more residue in the half-hexagon. Equal labels force
the vertical difference to be divisible by K before rescaling. -/
theorem exists_weights {K R m : ℕ} (kp : 0 < K) (mp : 0 < m)
    (area : K*(6*m) < R*(32*R+2)) (thin : 4*R < 12*m) {s : ℤ} (odd : Odd s) :
    ∃ c d : ℤ, 0 < c+d ∧ 12*(m:ℤ) ∣ (c-d)-s*(c+d) ∧
      (K:ℤ)*|d| ≤ 2*(R:ℤ) ∧ |c|+8*(K:ℤ)*|d| ≤ 24*(R:ℤ) := by
  obtain ⟨h,hs⟩ := odd
  letI : NeZero K := ⟨kp.ne'⟩
  letI : NeZero (6*m) := ⟨by omega⟩
  let pt := @PrimeFactors.TiltedHexagon.point R
  let z (p : PrimeFactors.TiltedHexagon.Samples R) := (pt p).2 / (K:ℤ)
  let score (p : PrimeFactors.TiltedHexagon.Samples R) := h*(pt p).1+(h+1)*z p
  let label (p : PrimeFactors.TiltedHexagon.Samples R) : ZMod K × ZMod (6*m) := ((pt p).2,score p)
  have size : Fintype.card (ZMod K × ZMod (6*m)) < Fintype.card (PrimeFactors.TiltedHexagon.Samples R) := by
    simpa only [PrimeFactors.TiltedHexagon.Samples,Fintype.card_prod,Fintype.card_fin,ZMod.card] using area
  obtain ⟨p,q,diff,same⟩ := Fintype.exists_ne_map_eq_of_card_lt label size
  have e : ((pt p).2 : ZMod K) = ((pt q).2 : ZMod K) := congrArg Prod.fst same
  have f : (score p : ZMod (6*m)) = (score q : ZMod (6*m)) := congrArg Prod.snd same
  have modK := (ZMod.intCast_eq_intCast_iff _ _ _).mp e
  have modM := (ZMod.intCast_eq_intCast_iff _ _ _).mp f
  let c := (pt p).1-(pt q).1
  let d := z p-z q
  have vert : (K:ℤ)*d = (pt p).2-(pt q).2 := by
    change (pt p).2 % (K:ℤ) = (pt q).2 % (K:ℤ) at modK
    dsimp only [d,z]
    linear_combination Int.emod_add_ediv (pt p).2 (K:ℤ) -
      Int.emod_add_ediv (pt q).2 (K:ℤ) - modK
  have line : 12*(m:ℤ) ∣ (c-d)-s*(c+d) := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp modM
    push_cast at hk
    refine ⟨k,?_⟩
    rw [hs]
    dsimp only [c,d,score] at *
    linear_combination 2*hk
  have v : (K:ℤ)*|d| = |(pt p).2-(pt q).2| := by
    rw [← vert,abs_mul,abs_of_nonneg (Int.natCast_nonneg K)]
  have left := PrimeFactors.TiltedHexagon.inside p
  have right := PrimeFactors.TiltedHexagon.inside q
  change |(pt p).2| ≤ (R:ℤ) ∧ |(pt p).1| + 8*|(pt p).2| ≤ 12*(R:ℤ) at left
  change |(pt q).2| ≤ (R:ℤ) ∧ |(pt q).1| + 8*|(pt q).2| ≤ 12*(R:ℤ) at right
  have cap : (K:ℤ)*|d| ≤ 2*(R:ℤ) := by
    linarith only [v,left.1,right.1,abs_sub (pt p).2 (pt q).2]
  have box : |c|+8*(K:ℤ)*|d| ≤ 24*(R:ℤ) := by
    dsimp only [c]
    linarith only [v,abs_sub (pt p).1 (pt q).1,abs_sub (pt p).2 (pt q).2,
      left.2,right.2]
  rcases lt_trichotomy 0 (c+d) with pos|zero|neg
  · exact ⟨c,d,pos,line,cap,box⟩
  · rw [←zero,mul_zero,sub_zero] at line
    have dd : |d| ≤ 2*(R:ℤ) := by
      have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ K by omega) (abs_nonneg d)
      linarith only [h,cap]
    have eq : c-d = 0 := by
      by_cases zc : c-d = 0
      · exact zc
      have bound := Int.le_of_dvd (abs_pos.mpr zc) ((dvd_abs _ _).mpr line)
      rw [abs_le] at dd
      rw [abs_eq_max_neg] at bound
      omega
    have dz : d = 0 := by omega
    rw [dz,mul_zero] at vert
    apply False.elim
    apply diff
    apply PrimeFactors.TiltedHexagon.unique
    change pt p = pt q
    apply Prod.ext <;> dsimp only [c] at zero eq <;> omega
  · refine ⟨-c,-d,by omega,?_,by rwa [abs_neg],by rwa [abs_neg,abs_neg]⟩
    convert dvd_neg.mpr line using 1
    ring

/-- A slice of first weights of length 24R/b covers a vertical
interval of length 24R/b+8R/K. No rounding of the slopes is needed. -/
theorem slice {K R c d b i : ℤ} (kp : 1 ≤ K) (bp : 0 < b)
    (cap : K*|d| ≤ 2*R) (slope : |c|+8*K*|d| ≤ 24*R)
    (lo : 24*R*i < b*(c+d)) (hi : b*(c+d) ≤ 24*R*(i+1)) :
    c+d ≤ 24*R ∧
    24*K*R*i-4*R*b ≤ K*b*(c-d) ∧ K*b*(c-d) ≤ 24*K*R*(i+1)+4*R*b := by
  have k : 0 < K := by omega
  have top := mul_le_mul_of_nonneg_left (le_abs_self d) k.le
  have bot := mul_le_mul_of_nonneg_left (neg_le_abs d) k.le
  refine ⟨?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ 8*K by omega) (abs_nonneg d)
    linarith only [slope,h,le_abs_self d,le_abs_self c]
  · linear_combination K*lo.le + 2*b*top + 2*b*cap
  · linear_combination K*hi + 2*b*bot + 2*b*cap

end PrimeFactors.TiltedExtent
