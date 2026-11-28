import PrimeFactors.QuotientStripSurvivingBlocks

/-!
# The initial run of direction 2/1

The ordinary balanced schedule starts at the ceiling of sqrt(N/2). The chord
slope remains so near two that every certified direction is 2/1 throughout
the first 2^333 full blocks. A gap of at least 2^679 between q and 2p keeps both endpoints strictly
between q/2 and p. A public product threshold supplies this gap when the
partner has at most 1,024 bits.
-/

namespace PrimeFactors.QuotientStripInitialDirection

open QuotientStripScheduleCost QuotientStripSlopeRestart QuotientStripForcedLabels

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

noncomputable def center (n : ℕ) : ℝ := Real.sqrt ((n:ℝ)/2)

theorem center_sq (n : ℕ) : 2*(center n)^2=n := by
  unfold center
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem start_bounds {n : ℕ} (np : 0<n) :
    center n ≤ (first n:ℝ) ∧ (first n:ℝ) ≤ center n+1 := by
  let t := ((n-1)/2).sqrt
  have R := Nat.sqrt_le' ((n-1)/2)
  have S := Nat.lt_succ_sqrt' ((n-1)/2)
  change t^2≤_ at R
  change _<(t+1)^2 at S
  have left : n ≤ 2*(t+1)^2 := by omega
  have right : 2*t^2 ≤ n := by omega
  have l : (n:ℝ)≤2*((t:ℝ)+1)^2 := by exact_mod_cast left
  have r : 2*(t:ℝ)^2 ≤ n := by exact_mod_cast right
  have eq : (first n:ℝ)=(t:ℝ)+1 := by simp [first,t]
  have pos := Real.sqrt_nonneg ((n:ℝ)/2)
  change 0≤center n at pos
  rw [eq]
  constructor
  · apply (sq_le_sq₀ pos (by positivity)).mp
    linarith only [center_sq n,l]
  · have : (t:ℝ) ≤ center n := by
      apply (sq_le_sq₀ (by positivity) pos).mp
      linarith only [center_sq n,r]
    linarith

theorem prefix_bounds {n j : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) (early : j<2^333) :
    let c := center n
    let a := startAt n (first n) j
    let b := stopAt n (first n) j
    (2:ℝ)^1023≤c ∧ c≤a ∧ a≤b ∧ (b:ℝ)≤c+2^676+1 ∧ 2^346*((b:ℝ)-c)≤c := by
  dsimp only
  have siz : (2:ℝ)^1023≤center n := by
    apply Real.le_sqrt_of_sq_le
    have lb : ((2:ℝ)^2047)≤n := by exact_mod_cast lo
    norm_num1 at lb ⊢
    linarith only [lb]
  obtain ⟨_,_,low,high⟩ := QuotientStripTailCost.root_bounds lo hi
  obtain ⟨left,right⟩ := start_bounds (n:=n) (by omega)
  have w : width n ≤ 2^343 := by unfold width; omega
  have wp : 0<width n := by unfold width; omega
  have span := Nat.mul_le_mul (Nat.succ_le_of_lt early) w
  have last : stopAt n (first n) j ≤ first n+2^676 := by
    unfold stopAt startAt
    rw [Nat.succ_mul] at span
    omega
  have realLast : (stopAt n (first n) j:ℝ)≤(first n:ℝ)+2^676 := by exact_mod_cast last
  have firstj : first n≤startAt n (first n) j := Nat.le_add_right ..
  have ab : startAt n (first n) j≤stopAt n (first n) j := by unfold stopAt; omega
  refine ⟨siz,left.trans (by exact_mod_cast firstj),ab,by linarith only [right,realLast],?_⟩
  norm_num1 at siz realLast ⊢
  linarith only [right,realLast,siz]

private theorem slope {n : ℕ} {c a b : ℝ} (sq : 2*c^2=n)
    (cl : 2^1023≤c) (ca : c≤a) (ab : a≤b) (band : 2^346*(b-c)≤c) :
    0≤2-(n:ℝ)/(a*b) ∧ 2-(n:ℝ)/(a*b)≤1/2^343 := by
  have cp : 0<c := lt_of_lt_of_le (by norm_num) cl
  have ap := cp.trans_le ca
  have bp := ap.trans_le ab
  have abp := mul_pos ap bp
  have low := mul_le_mul ca (ca.trans ab) cp.le ap.le
  have l : 0≤2-(n:ℝ)/(a*b) := sub_nonneg.mpr ((div_le_iff₀ abp).mpr (by nlinarith only [low,sq]))
  refine ⟨l,?_⟩
  have upper : b≤2*c := by norm_num1 at band; linarith only [band,cp.le]
  have diff := mul_le_mul_of_nonneg_right band (show 0≤b+c by linarith only [bp.le,cp.le])
  have den := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ab bp.le) (by norm_num : (0:ℝ)≤2^346)
  have cb := mul_le_mul_of_nonneg_left upper cp.le
  rw [sub_le_iff_le_add,←sub_le_iff_le_add',le_div_iff₀ abp]
  norm_num1 at diff den ⊢
  nlinarith only [diff,den,cb,low,sq]

/-- The production direction contract uniquely determines the Farey or CF choice. -/
theorem forced {n j : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) (early : j<2^333) :
    QuotientStripSurvivingBlocks.owner n (first n) j=(2,1) := by
  obtain ⟨big,ca,ab,_,band⟩ := prefix_bounds lo hi early
  have ab' : (startAt n (first n) j : ℝ) ≤ stopAt n (first n) j := by exact_mod_cast ab
  obtain ⟨l,h⟩ := slope (center_sq n) big ca ab' band
  let a := startAt n (first n) j
  let b := stopAt n (first n) j
  let r := roundedSixth n
  let t : ℝ := n/((a:ℝ)*b)
  change 0≤2-t at l
  change 2-t≤1/2^343 at h
  obtain ⟨_,_,rl,rh⟩ := QuotientStripTailCost.root_bounds lo hi
  change 2^341≤r at rl
  change r≤2^342 at rh
  have rp : (4:ℝ)≤r := by exact_mod_cast (show 4≤r by omega)
  have rh' : (r:ℝ)≤2^342 := by exact_mod_cast rh
  have small : (1:ℝ)/r ≤ 1/4 := by apply one_div_le_one_div_of_le (by norm_num) rp
  have cert : Certified n r a b (2,1) := by
    refine ⟨by decide,by decide,by dsimp; omega,?_⟩
    simp only [Nat.cast_ofNat,Nat.cast_one,one_mul]
    change |(2:ℝ)-t|≤1/r
    rw [abs_of_nonneg l]
    exact h.trans (one_div_le_one_div_of_le (by positivity) (rh'.trans (by norm_num)))
  let d := assigned n r a b
  obtain ⟨cop,vp,cap,close⟩ := Classical.epsilon_spec (p:=Certified n r a b) ⟨(2,1),cert⟩
  change |(d.1:ℝ)-d.2*t|≤1/r at close
  change d.2<r at cap
  change d.1.Coprime d.2 at cop
  have v : (d.2:ℝ)≤2^342 := by exact_mod_cast cap.le.trans rh
  have vl : 0≤(d.2:ℝ) := by positivity
  have p1 := mul_le_mul_of_nonneg_left h vl
  have p2 := mul_nonneg vl l
  obtain ⟨e₁,e₂⟩ := abs_le.mp (close.trans small)
  have L : (d.1:ℝ)<2*d.2+1 := by nlinarith only [e₂,p2]
  have U : 2*(d.2:ℝ)<d.1+1 := by norm_num1 at p1 v; nlinarith only [p1,v,e₁]
  have low : d.1<2*d.2+1 := by exact_mod_cast L
  have high : 2*d.2<d.1+1 := by exact_mod_cast U
  have equal : d.1=2*d.2 := by omega
  have one : d.2=1 := by simpa [equal,Nat.Coprime] using cop
  change d=(2,1)
  exact Prod.ext (by simp [equal,one]) one

theorem before_factor {p q j : ℕ} (lo : 2^2047≤p*q) (hi : p*q<2^2048)
    (pp : 0<p) (qp : 0<q) (ratio : 4*q≤5*p) (early : j<2^333) :
    let n := p*q
    let a := startAt n (first n) j
    let b := stopAt n (first n) j
    q<2*a ∧ b<p := by
  dsimp only
  obtain ⟨cl,ca,ab,_,band⟩ := prefix_bounds lo hi early
  let c := center (p*q)
  let a := startAt (p*q) (first (p*q)) j
  let b := stopAt (p*q) (first (p*q)) j
  have sq : 2*c^2=(p:ℝ)*q := by simpa [c] using center_sq (p*q)
  have cp : 0<c := lt_of_lt_of_le (by norm_num) cl
  have pq : 4*(q:ℝ)≤5*p := by exact_mod_cast ratio
  have P : (0:ℝ)<p := by exact_mod_cast pp
  have Q : (0:ℝ)<q := by exact_mod_cast qp
  have small : (q:ℝ)<2*c := by
    apply (sq_lt_sq₀ Q.le (by linarith only [cp.le] : 0≤2*c)).mp
    nlinarith only [sq,mul_le_mul_of_nonneg_right pq Q.le,mul_pos P Q]
  have top : 5*c≤4*p := by
    apply (sq_le_sq₀ (by linarith only [cp.le] : 0≤5*c) (by positivity : (0:ℝ)≤4*p)).mp
    nlinarith only [sq,mul_le_mul_of_nonneg_right pq P.le,sq_nonneg (p:ℝ)]
  change c≤a at ca
  change 2^346*((b:ℝ)-c)≤c at band
  have inside : (b:ℝ)<p := by norm_num1 at band; linarith only [band,top,P]
  constructor
  · exact_mod_cast (show (q:ℝ)<2*a by linarith only [small,ca])
  · exact_mod_cast inside

/-- Even for q close to 2p, a gap of 2^679 places every full prefix block
strictly between q/2 and p. The prefix endpoint is at most 2^676+1 past the
stationary center, while the gap places the center at least 2^677 below p. -/
theorem before_factor_gap {p q j : ℕ} (lo : 2^2047≤p*q) (hi : p*q<2^2048)
    (pp : 0<p) (qp : 0<q) (gap : q+2^679≤2*p) (early : j<2^333) :
    let n := p*q
    let a := startAt n (first n) j
    let b := stopAt n (first n) j
    q<2*a ∧ b<p := by
  dsimp only
  obtain ⟨cl,ca,_,endcap,_⟩ := prefix_bounds lo hi early
  let c := center (p*q)
  let a := startAt (p*q) (first (p*q)) j
  let b := stopAt (p*q) (first (p*q)) j
  have sq : 2*c^2=(p:ℝ)*q := by simpa [c] using center_sq (p*q)
  have cp : 0≤c := by dsimp [c,center]; positivity
  have P : 0<(p:ℝ) := by exact_mod_cast pp
  have Q : 0<(q:ℝ) := by exact_mod_cast qp
  have separation : (q:ℝ)+2^679≤2*p := by exact_mod_cast gap
  have lower : (q:ℝ)<2*c := by
    apply (sq_lt_sq₀ Q.le (by linarith only [cp] : 0≤2*c)).mp
    have strict : (q:ℝ)<2*p := by linarith only [separation]
    nlinarith only [sq,mul_lt_mul_of_pos_right strict Q]
  have upper : c≤p-2^677 := by
    apply (sq_le_sq₀ cp (by linarith only [separation,Q] : (0:ℝ)≤p-2^677)).mp
    nlinarith only [sq,mul_le_mul_of_nonneg_right separation P.le]
  change c≤a at ca
  change (b:ℝ)≤c+2^676+1 at endcap
  constructor
  · exact_mod_cast (show (q:ℝ)<2*a by linarith only [lower,ca])
  · exact_mod_cast (show (b:ℝ)<p by linarith only [upper,endcap])

/-- Public margin above the 2,048-bit floor, together with a partner bit cap,
forces the required gap even when the factors approach the ratio 2. -/
theorem gap_from_product {p q : ℕ} (np : 2^2047+2^1702≤p*q) (qpos : 0<q) (qcap : q≤2^1024) :
    q+2^679≤2*p := by
  by_contra! small
  have narrow := Nat.mul_lt_mul_of_pos_right small qpos
  have square := Nat.pow_le_pow_left qcap 2
  have width := Nat.mul_le_mul_left (2^679) qcap
  nlinarith only [np,narrow,square,width]

/-- In the public product range, using a known partner cap at most 2^1024
moves the start beyond every one of the first 2^333 ordinary blocks. -/
theorem clipped_skips_prefix {n D j : ℕ} (low : 2^2047+2^1702≤n) (hi : n<2^2048)
    (early : j<2^333) (dp : 0<D) (cap : D≤2^1024) :
    stopAt n (first n) j < clippedStart n D := by
  let b := stopAt n (first n) j
  let c := center n
  obtain ⟨_,_,_,endcap,_⟩ := prefix_bounds (n:=n) (by omega) hi early
  change (b:ℝ)≤c+2^676+1 at endcap
  have margin : (2:ℝ)^2047+2^1702≤n := by exact_mod_cast low
  have sq : 2*c^2=n := center_sq n
  have gap : (c+2^677)*(2:ℝ)^1024≤n := by
    have positive := sq_nonneg (c-2^1023)
    norm_num1 at positive margin ⊢
    nlinarith only [positive,margin,sq]
  have next : (b:ℝ)+1≤c+2^677 := by norm_num1 at endcap ⊢; linarith only [endcap]
  have whole : (b+1)*2^1024≤n := by
    exact_mod_cast (mul_le_mul_of_nonneg_right next (by positivity : (0:ℝ)≤2^1024)).trans gap
  have before : b*D<n := calc
    b*D ≤ b*2^1024 := Nat.mul_le_mul_left _ cap
    _ < (b+1)*2^1024 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ ≤ n := whole
  have le : b≤(n-1)/D := (Nat.le_div_iff_mul_le dp).mpr (by omega)
  exact (Nat.lt_succ_of_le le).trans_le ((le_max_left _ _).trans (le_max_right _ _))

end PrimeFactors.QuotientStripInitialDirection
