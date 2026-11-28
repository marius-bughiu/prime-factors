import PrimeFactors.QuotientStripBestApproximation
import PrimeFactors.QuotientStripIntegerRadius
import PrimeFactors.QuotientStripEuclideanRows

/-!
# Locating the first Lehman square from the hidden factor ratio

Fix distinct primes `p < q ≤ 2*p` and the integer cube root `r` of their product.
Follow the canonical convergents of `q/p` until the first row whose weighted
factor difference is at most `base + 1`. This row wins unless its difference
equals `base + 1` and its multiplier exceeds the exceptional cutoff. In that
case the next row wins. The theorem assumes the search contains a hit.

The radii and cutoff use the product. The Euclidean rows and their differences
use both primes. A winning error is positive even though the Euclidean sequence
eventually reaches zero and repeats its terminal row.
-/

namespace PrimeFactors.QuotientStripFirstCrossing

open QuotientStripGlobalSquare QuotientStripMultiplierSupport QuotientStripBestApproximation QuotientStripIntegerRadius

private theorem dist_square (x y : ℕ) : (x+y)^2=(Nat.dist x y)^2+4*x*y := by
  rcases le_total x y with le|le
  · rw [Nat.dist_eq_sub_of_le le]
    generalize h : y-x=d
    have sum : d+x=y := h ▸ Nat.sub_add_cancel le
    rw [←sum]
    ring
  · rw [Nat.dist_eq_sub_of_le_right le]
    generalize h : x-y=d
    have sum : d+y=x := h ▸ Nat.sub_add_cancel le
    rw [←sum]
    ring

/-- Any positive reduced weighting in range whose actual error meets the
two-radius cutoff is a proper hit in the original congruence-filtered scan. -/
theorem hit_of_radius {p q r a b : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 5≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (odd : (p*q)%2=1) (ap : 0<a) (bp : 0<b) (cop : a.Coprime b) (within : a*b≤r)
    (bound : Nat.dist (a*p) (b*q)≤radius (p*q) r (a*b)) :
    let z := a*p+b*q
    let d := Nat.dist (a*p) (b*q)
    Hit (p*q) r (a*b) z d ∧ 1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q := by
  let z := a*p+b*q
  let d := Nat.dist (a*p) (b*q)
  have row : Row (p*q) (a*b) z d := by
    change (a*p+b*q)^2=(Nat.dist (a*p) (b*q))^2+4*(a*b)*(p*q)
    rw [dist_square]
    ring
  have win := (window_iff (by omega) cube top (Nat.mul_pos ap bp) within row).mpr bound
  obtain ⟨small,tiny⟩ := small_coordinates pp.pos ord.le ratio rp cube win row
  have aq := (qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ap
    ((Nat.le_mul_of_pos_right a bp).trans_lt (small.trans ord)))).symm
  have pb := (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp
    ((Nat.le_mul_of_pos_left b ap).trans_lt small))).symm
  have left : a.Coprime z := (Nat.coprime_mul_left_add_right ..).mpr (cop.mul_right aq)
  have right : b.Coprime z := (Nat.coprime_add_mul_left_right ..).mpr (cop.symm.mul_right pb)
  have cong := primitive_congruence odd ((left.symm.mul_right right.symm).pow_left 2) row
  obtain ⟨_,_,_,gl,gh,_⟩ := proper_gcds win.1 tiny row
  exact ⟨⟨win,cong,row⟩,gl,gh⟩

/-- Advance one row exactly when the upper radius expires before this multiplier. -/
def selection (W E : ℕ → ℕ) (t K i : ℕ) :=
  if E i=t+1 ∧ K<W i then i+1 else i

private theorem abstract_crossing {N r j : ℕ} (W E : ℕ → ℕ)
    (weight : Monotone W) (err : Antitone E)
    (step : ∀ i, 0<E i → W i<W (i+1) ∧ E (i+1)<E i)
    (positive : 0<E j) (winning : E j≤radius N r (W j))
    (first : ∀ i, W i<W j → E i≤radius N r (W i) → False) :
    ∃ i≤j, E i≤base N r+1 ∧ (∀ u < i, base N r+1<E u) ∧
      selection W E (base N r) (cutoff N r) i=j := by
  classical
  have below : ∃ i, E i≤base N r+1 := by
    refine ⟨j,winning.trans ?_⟩
    unfold radius
    split <;> omega
  let i := Nat.find below
  have cross : E i≤base N r+1 := Nat.find_spec below
  have before (u : ℕ) (ui : u < i) : base N r+1<E u := not_le.mp (Nat.find_min below ui)
  have ij : i≤j := Nat.find_min' below (by
    apply winning.trans
    unfold radius
    split <;> omega)
  refine ⟨i,ij,cross,before,?_⟩
  have smaller {n : ℕ} (lt : n<j) : W n<W j :=
    (step n (positive.trans_le (err lt.le))).1.trans_le (weight lt)
  have forces {n : ℕ} (nj : n≤j) (ok : E n≤radius N r (W n)) : n=j :=
    le_antisymm nj (le_of_not_gt (fun early => first n (smaller early) ok))
  unfold selection
  split_ifs with exceptional
  · obtain ⟨eqn,late⟩ := exceptional
    have strictly : i<j := lt_of_le_of_ne ij (by
      rintro rfl
      rw [radius,if_neg (not_le_of_gt late),eqn] at winning
      omega)
    have decrease := (step i (by omega)).2
    apply forces (n:=i+1) strictly
    unfold radius
    split <;> omega
  · apply forces ij
    unfold radius
    split <;> omega

private theorem positive_winner {p q a b r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 5≤r) (cube : r^3≤p*q)
    (win : Window (p*q) r k z) (row : Row (p*q) k z d) (wt : a*b=k) (trace : z=a*p+b*q) : 0<d := by
  have eqn := allocation_error wt trace row
  have small := (small_coordinates pp.pos ord.le ratio rp cube win row).1
  have ap : 0<a := Nat.pos_of_mul_pos_right (wt ▸ win.1)
  have bp : 0<b := Nat.pos_of_mul_pos_left (wt ▸ win.1)
  have tiny := (Nat.le_mul_of_pos_left b ap).trans_lt (wt ▸ small)
  apply Nat.pos_of_ne_zero
  intro zero
  have same := Nat.eq_of_dist_eq_zero (eqn.trans zero)
  have divides : p∣b*q := same ▸ dvd_mul_left p a
  rcases pp.dvd_mul.mp divides with pb|pq
  · exact Nat.not_dvd_of_pos_of_lt bp tiny pb
  · exact ord.ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp pq)

open QuotientStripEuclideanRows

/-- Sum of the two weighted factors represented by a convergent. -/
def sum (p q : ℕ) (x : UpperConvergentDeficit.Row) := x.a*p+x.b*q

private theorem int_distance (x y : ℕ) : (Nat.dist x y : ℤ)=|(x:ℤ)-y| := by
  rcases le_total x y with le|le
  · rw [Nat.dist_eq_sub_of_le le,Nat.cast_sub le,abs_of_nonpos (sub_nonpos.mpr (show (x:ℤ)≤y by exact_mod_cast le))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right le,Nat.cast_sub le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]

private theorem primitive_winner_row {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (odd : (p*q)%2=1)
    (hit : Hit (p*q) r k z d) (first : NoEarlier (p*q) r k) :
    ∃ j, weight (conv p q j)=k ∧ sum p q (conv p q j)=z ∧ error p q (conv p q j)=d ∧ 0<d := by
  have small := (small_coordinates pp.pos ord.le ratio (by omega) cube hit.1 hit.2.2).2
  have gap := balanced_gap (Nat.mul_pos pp.pos qp.pos) ratio (by omega) hit.1 hit.2.2
  obtain ⟨a,b,wt,tr,_,_⟩ := narrow_allocation pp qp ord ratio hit.1.1 (by omega) gap hit.2.2
  have co := QuotientStripAllocationRange.primitive_allocation
    (first_hit pp qp ord ratio (by omega) cube odd hit first).1 wt.symm tr
  have ap := Nat.pos_of_mul_pos_right (wt ▸ hit.1.1)
  have bp := Nat.pos_of_mul_pos_left (wt ▸ hit.1.1)
  have record := RationalRecordConvergent.record_convergent (q:=q) pp.pos ap bp co (by
    intro u v vp vb diff
    have best := all_competitors pp qp ord ratio rp cube odd hit wt tr first vp vb diff
    have ints : (Nat.dist (a*p) (b*q):ℤ)<Nat.dist (u*p) (v*q) := by exact_mod_cast best
    rw [int_distance,int_distance] at ints
    push_cast at ints
    simpa only [mul_comm] using ints)
  obtain ⟨j,_,frac⟩ := RationalRecordConvergent.euclidean_witness pp.pos record
  let w := conv p q j
  obtain ⟨_,wb,coprime,_,_,_⟩ := profile p q pp.pos ord.le j
  change (a:ℚ)/b=(w.a:ℚ)/w.b at frac
  change w.a.Coprime w.b at coprime
  change 0<w.b at wb
  have coords := Rat.div_int_inj (by exact_mod_cast bp : 0<(b:ℤ)) (by exact_mod_cast wb : 0<(w.b:ℤ))
    (by simpa using co : (a:ℤ).natAbs.Coprime (b:ℤ).natAbs)
    (by simpa using coprime : (w.a:ℤ).natAbs.Coprime (w.b:ℤ).natAbs) (by simpa using frac)
  have ac : a=w.a := by exact_mod_cast coords.1
  have bc : b=w.b := by exact_mod_cast coords.2
  refine ⟨j,?_,?_,?_,positive_winner pp qp ord ratio (by omega) cube hit.1 hit.2.2 wt tr⟩
  · change w.a*w.b=k
    rwa [←ac,←bc]
  · change w.a*p+w.b*q=z
    rw [←ac,←bc,←tr]
  · change Nat.dist (w.a*p) (w.b*q)=d
    rw [←ac,←bc]
    exact allocation_error wt tr hit.2.2

/-- First Euclidean index at which the error is at most the larger radius. -/
noncomputable def initial (p q r : ℕ) (pp : 0<p) (pq : p≤q) : ℕ := Nat.find (show
    ∃ i, error p q (conv p q i) ≤ base (p*q) r+1 from ⟨p,by rw [error_terminal pp pq]; omega⟩)

/-- The initial index meets the larger radius and every preceding error exceeds it. -/
theorem initial_spec (p q r : ℕ) (pp : 0<p) (pq : p≤q) :
    let i := initial p q r pp pq
    error p q (conv p q i)≤base (p*q) r+1 ∧ ∀ j < i, base (p*q) r+1<error p q (conv p q j) := by
  have crossing : ∃ i, error p q (conv p q i)≤base (p*q) r+1 :=
    ⟨p,by rw [error_terminal pp pq]; omega⟩
  exact ⟨Nat.find_spec crossing,fun _ lt => not_le.mp (Nat.find_min crossing lt)⟩

/-- Zero-based index selected using the hidden ratio and the public cutoff. -/
noncomputable def predicted (p q r : ℕ) (pp : 0<p) (pq : p≤q) : ℕ :=
  selection (fun i => weight (conv p q i)) (fun i => error p q (conv p q i))
    (base (p*q) r) (cutoff (p*q) r) (initial p q r pp pq)

/-- The selected row gives the exact multiplier, sum and error of every
successful label at the first proper multiplier. -/
theorem agrees {p q r k z d : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (odd : (p*q)%2=1) (hit : Hit (p*q) r k z d) (first : NoEarlier (p*q) r k) :
    let w := conv p q (predicted p q r pp.pos ord.le)
    weight w=k ∧ sum p q w=z ∧ error p q w=d := by
  obtain ⟨j,wt,tr,err,dp⟩ := primitive_winner_row pp qp ord ratio rp cube odd hit first
  let W := fun i => weight (conv p q i)
  let E := fun i => error p q (conv p q i)
  have won : E j≤radius (p*q) r (W j) := by
    dsimp only [E,W]
    rw [err,wt]
    exact (window_iff (by omega) cube top hit.1.1 hit.1.2.1 hit.2.2).mp hit.1
  have first_cross (i : ℕ) (smaller : W i<W j) (ok : E i≤radius (p*q) r (W i)) : False := by
    obtain ⟨ap,bp,co,_,_,_⟩ := profile p q pp.pos ord.le i
    have low : W i<k := smaller.trans_eq wt
    obtain ⟨actual,gl,gh⟩ := hit_of_radius pp qp ord ratio (by omega) cube top odd ap bp co
      (low.le.trans hit.1.2.1) ok
    exact first (W i) _ _ low actual gl gh
  obtain ⟨i,_,cross,before,selected⟩ := abstract_crossing W E (weight_mono pp.pos ord.le) (error_anti pp.pos ord.le)
    (fun i => (profile p q pp.pos ord.le i).2.2.2.2.1) (by dsimp [E]; rwa [err]) won first_cross
  have found : initial p q r pp.pos ord.le=i := by
    rw [initial,Nat.find_eq_iff]
    exact ⟨cross,fun n lt => not_le_of_gt (before n lt)⟩
  change weight (conv p q (predicted p q r pp.pos ord.le))=k ∧ _
  have idx : predicted p q r pp.pos ord.le=j := by unfold predicted; rw [found]; exact selected
  rw [idx]
  exact ⟨wt,tr,err⟩

/-- The existence of any proper hit suffices. The two-row prediction produces
a proper hit and excludes every smaller multiplier's proper hits. -/
theorem first_if_exists {p q r : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (odd : (p*q)%2=1)
    (someHit : ∃ k z d : ℕ, Hit (p*q) r k z d ∧ 1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q) :
    let w := conv p q (predicted p q r pp.pos ord.le)
    let k := weight w
    let z := sum p q w
    let d := error p q w
    Hit (p*q) r k z d ∧ 1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q ∧ NoEarlier (p*q) r k := by
  classical
  obtain ⟨z,d,hit,gl,gh⟩ := Nat.find_spec someHit
  have first : NoEarlier (p*q) r (Nat.find someHit) := fun h s e lt pass low high =>
    Nat.find_min someHit lt ⟨s,e,pass,low,high⟩
  obtain ⟨wt,tr,err⟩ := agrees pp qp ord ratio rp cube top odd hit first
  dsimp only at wt tr err ⊢
  rw [wt,tr,err]
  exact ⟨hit,gl,gh,first⟩

/-- Each hit in the balanced window has a proper gcd. Existence of a square
row passing the scan therefore suffices to identify the first multiplier. The
winning error is positive and both gcds give proper divisors. -/
theorem first_of_any_hit {p q r : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ord : p<q) (ratio : q≤2*p) (rp : 11≤r) (cube : r^3≤p*q) (top : p*q<(r+1)^3)
    (someHit : ∃ k z d : ℕ, Hit (p*q) r k z d) :
    let w := conv p q (predicted p q r pp.pos ord.le)
    let k := weight w
    let z := sum p q w
    let d := error p q w
    Hit (p*q) r k z d ∧ NoEarlier (p*q) r k ∧ 0<d ∧
      1<(z-d).gcd (p*q) ∧ (z-d).gcd (p*q)<p*q ∧
      1<(z+d).gcd (p*q) ∧ (z+d).gcd (p*q)<p*q := by
  have sizeable : 2<p := by
    by_contra! small
    have cap := Nat.mul_le_mul small (show q≤4 by omega)
    have lower := (Nat.pow_le_pow_left rp 3).trans cube
    omega
  have odd := Nat.odd_iff.mp ((pp.odd_of_ne_two sizeable.ne').mul
    (qp.odd_of_ne_two (sizeable.trans ord).ne'))
  obtain ⟨k,z,d,hit⟩ := someHit
  have small := (small_coordinates pp.pos ord.le ratio (by omega) cube hit.1 hit.2.2).2
  obtain ⟨_,_,_,lo,hi,_⟩ := proper_gcds hit.1.1 small hit.2.2
  obtain ⟨win,gl,gh,first⟩ := first_if_exists pp qp ord ratio rp cube top odd ⟨k,z,d,hit,lo,hi⟩
  have size := (small_coordinates pp.pos ord.le ratio (by omega) cube win.1 win.2.2).2
  obtain ⟨ml,mh,_⟩ := proper_gcds win.1.1 size win.2.2
  have nonzero := positive_winner pp qp ord ratio (by omega) cube win.1 win.2.2 rfl rfl
  exact ⟨win,first,nonzero,ml,mh,gl,gh⟩

set_option exponentiation.threshold 2048 in
/-- For a balanced 2,048-bit product with a hit, the selected index lies among
the first 492 Euclidean rows. Computing the index uses the prime ratio. -/
theorem predicted_le_491 {p q r : ℕ} (pp : p.Prime) (qp : q.Prime) (ord : p<q)
    (ratio : q≤2*p) (lo : 2^2047≤p*q) (hi : p*q<2^2048)
    (cube : r^3≤p*q) (top : p*q<(r+1)^3) (someHit : ∃ k z d : ℕ, Hit (p*q) r k z d) :
    predicted p q r pp.pos ord.le ≤ 491 := by
  have enough : 11^3≤(2:ℕ)^2047 := by
    apply le_trans (by decide : 11^3≤(2:ℕ)^11)
    exact Nat.pow_le_pow_right (by decide : 0<2) (by decide : 11≤2047)
  have rp : 11≤r := by
    by_contra! small
    exact (not_lt_of_ge ((Nat.pow_le_pow_left (show r+1≤11 by omega) 3).trans (enough.trans lo))) top
  obtain ⟨hit,first,positive,_⟩ := first_of_any_hit pp qp ord ratio rp cube top someHit
  obtain ⟨a,b,j,bound,wt,tr,_,_,row,_⟩ := first_hit_index_491 pp qp ord ratio lo hi cube top hit first
  let i := predicted p q r pp.pos ord.le
  change conv p q j=⟨a,b⟩ at row
  have same : weight (conv p q j)=weight (conv p q i) := by rw [row]; exact wt
  apply le_trans _ bound
  by_contra! earlier
  have pos : 0<error p q (conv p q j) := positive.trans_le (error_anti pp.pos ord.le earlier.le)
  have increase := ((profile p q pp.pos ord.le j).2.2.2.2.1 pos).1
  exact (ne_of_lt (increase.trans_le (weight_mono pp.pos ord.le earlier))) same

/-- This odd balanced example actually advances one row after the first
large-radius crossing. The smaller multiplier 2 has error 11, while the
integer cutoff is zero and the base radius is 10. -/
theorem advances_control :
    29*47=1363 ∧ initial 29 47 11 (by decide) (by decide)=1 ∧
    predicted 29 47 11 (by decide) (by decide)=2 ∧
    weight (conv 29 47 1)=2 ∧ error 29 47 (conv 29 47 1)=11 ∧
    base 1363 11=10 ∧ cutoff 1363 11=0 ∧
    Hit 1363 11 6 181 7 ∧ (181+7).gcd 1363=47 ∧ NoEarlier 1363 11 6 := by
  have start : initial 29 47 11 (by decide) (by decide)=1 := by
    rw [initial,Nat.find_eq_iff]
    refine ⟨by decide,fun n lt => ?_⟩
    have eq : n=0 := by omega
    subst n
    decide
  have which : predicted 29 47 11 (by decide) (by decide)=2 := by
    unfold predicted
    rw [start]
    decide
  have trueHit : Hit 1363 11 6 181 7 := by unfold Hit Window Congruence Row denominator; decide
  have first := first_if_exists (p:=29) (q:=47) (r:=11) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ⟨6,181,7,trueHit,by decide,by decide⟩
  dsimp only at first
  rw [which] at first
  exact ⟨by decide,start,which,by decide,by decide,by decide,by decide,trueHit,by decide,first.2.2.2⟩

/-- At the final multiplier of the exceptional prefix the larger radius still
applies. This first crossing has error exactly `base + 1` and gives a split. -/
theorem keeps_cutoff_control :
    initial 7069 13679 458 (by decide) (by decide)=1 ∧
    predicted 7069 13679 458 (by decide) (by decide)=1 ∧
    weight (conv 7069 13679 1)=cutoff 96696851 458 ∧
    error 7069 13679 (conv 7069 13679 1)=base 96696851 458+1 ∧
    Hit 96696851 458 2 27817 459 ∧ (27817+459).gcd 96696851=7069 ∧
    NoEarlier 96696851 458 2 := by
  have start : initial 7069 13679 458 (by decide) (by decide)=1 := by
    rw [initial,Nat.find_eq_iff]
    refine ⟨by decide,fun n lt => ?_⟩
    have eq : n=0 := by omega
    subst n
    decide
  have which : predicted 7069 13679 458 (by decide) (by decide)=1 := by
    unfold predicted
    rw [start]
    decide
  obtain ⟨pp,qp,prod,ord,balanced,lo,hi,_,_,_,_,hit,factor⟩ := semiprime_control
  rw [←prod] at lo hi hit
  have first := first_of_any_hit pp qp ord balanced.le (by decide) lo hi ⟨2,27817,459,hit⟩
  dsimp only at first
  rw [which] at first
  exact ⟨start,which,by decide,by decide,prod ▸ hit,factor,first.2.1⟩

end PrimeFactors.QuotientStripFirstCrossing
