import PrimeFactors.QuotientStripAllocationRange
import PrimeFactors.QuotientStripInitialCoverage
import PrimeFactors.QuotientStripPersistentSieve
import PrimeFactors.FullWidthQuarticLaterMidpoint

/-!
# Where factor-width allocation screens succeed and where they saturate

For multiplier two, publicly clipping the smaller factor by the partner width
can eliminate the ordinary initial blocks. For multiplier one, a whole interval
of scheduled tail labels has a real allocation even when the interval of allowed
smaller factors uses the clipped integer origin. Local arithmetic tests still
leave many integer nonsquares there.
-/

namespace PrimeFactors.QuotientStripAllocationTail

open QuotientStripAllocationRange QuotientStripScheduleCost QuotientStripSlopeRestart
open QuotientStripInitialDirection QuotientStripWideSlopeGeometry

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- The allocation ranges test all factorizations `a*b=k` and all real
smaller-factor coordinates in the supplied interval. -/
def Admits (n k : ℕ) (l u z : ℝ) : Prop :=
  ∃ a b : ℕ, a*b=k ∧ ∃ x : ℝ, l≤x ∧ x≤u ∧ f (Real.sqrt ((k:ℝ)*n)) (a*x)=z

/-- For multiplier one the interval test of the real relaxation is exact. -/
theorem unit_iff {n : ℕ} {l u z : ℝ} (np : 0<n) (lp : 0<l) (lu : l≤u) :
    Admits n 1 l u z ↔
    f (Real.sqrt n) (closest (Real.sqrt n) l u)≤z ∧
      z≤max (f (Real.sqrt n) l) (f (Real.sqrt n) u) := by
  have w := window (t:=Real.sqrt (n:ℝ)) (s:=z) (h:=z) (Real.sqrt_pos.mpr (by exact_mod_cast np)) lp lu le_rfl
  constructor
  · rintro ⟨a,b,ab,x,lx,xu,fx⟩
    have da : a∣1 := ab ▸ dvd_mul_right a b
    have a1 := Nat.dvd_one.mp da
    subst a
    simp only [one_mul] at ab
    subst b
    simp only [Nat.cast_one,one_mul] at fx
    exact w.mp ⟨x,lx,xu,fx.ge,fx.le⟩
  · intro ok
    obtain ⟨x,lx,xu,le,ge⟩ := w.mpr ok
    exact ⟨1,1,rfl,x,lx,xu,by simpa using le_antisymm ge le⟩

private theorem trace_ineq {n a b : ℕ} {x y : ℝ} {z : ℤ} (ap : 0<a) (ab : a≤b)
    (right : (b:ℝ)<x) (left : y<2*a) (prod : x*y=n)
    (range : Rounded.labelLow n a b 2 1≤z ∧ z≤Rounded.labelHigh n a b 2 1) : (z:ℝ)<2*x+y := by
  have ar : (0:ℝ)<a := by exact_mod_cast ap
  have order : (a:ℝ)≤b := by exact_mod_cast ab
  have bounds := (Rounded.endpoints_iff (N:=(n:ℤ)) (a:=(a:ℤ)) (b:=(b:ℤ)) (u:=2) (v:=1) (z:=z)
    (by exact_mod_cast Real.sq_sqrt (by positivity : 0≤(n:ℝ))) (by exact_mod_cast ap)
    (by exact_mod_cast ap.trans_le ab)).mp range
  have top (w : ℝ) (aw : (a:ℝ)≤w) (wb : w≤b) : 2*w+(n:ℝ)/w<2*x+y := by
    have base := mul_pos (sub_pos.mpr (wb.trans_lt right))
      (sub_pos.mpr (left.trans_le (by linarith only [aw] : 2*(a:ℝ)≤2*w)))
    have bound : (n:ℝ)/w<2*x+y-2*w := (div_lt_iff₀ (ar.trans_le aw)).mpr (by nlinarith only [base,prod])
    linarith only [bound]
  have cap := bounds.2
  simp only [Int.cast_natCast,Int.cast_ofNat,Int.cast_one,Band.F,Real.sq_sqrt (by positivity : 0≤(n:ℝ)),one_mul] at cap
  exact cap.trans_lt (max_lt (top a le_rfl order) (top b order le_rfl))

/-- For the first 2^333 blocks, even the loose reciprocal interval [N/Q,Q]
for either factor rejects every rounded label at both allocations 1·2 and 2·1.
Here Q=2^1024 bounds the partner. The enumeration still uses its original origin. -/
theorem prefix_rejected {n j : ℕ} (lo : 2^2047+2^1702≤n) (hi : n<2^2048) (early : j<2^333)
    {z : ℤ} (range : Rounded.labelLow n (startAt n (first n) j) (stopAt n (first n) j) 2 1≤z ∧
      z≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1) :
    QuotientStripSurvivingBlocks.owner n (first n) j=(2,1) ∧
      ¬Admits n 2 ((n:ℝ)/2^1024) (2^1024) z := by
  have size : 2^2047≤n := by omega
  refine ⟨forced size hi early,?_⟩
  let a := startAt n (first n) j
  let b := stopAt n (first n) j
  let Q := (2:ℕ)^1024
  have Qp : (0:ℝ)<Q := by dsimp [Q]; positivity
  have np : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  obtain ⟨cl,ca,ab,_,_⟩ := prefix_bounds size hi early
  change center n≤a at ca
  change a≤b at ab
  have cLarge : (2:ℝ)^1023<center n := by
    apply (sq_lt_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    have nr : (2:ℝ)^2047+2^1702≤n := by exact_mod_cast lo
    change ((2:ℝ)^1023)^2 < (center n)^2
    nlinarith only [center_sq n,nr]
  have aLarge : (Q:ℝ)<2*a := by dsimp [Q]; linarith only [cLarge,ca]
  have aPos : 0<a := by exact_mod_cast (show (0:ℝ)<a by linarith only [aLarge,Qp])
  have bit : 2^1023≤b := by
    have h : (2:ℝ)^1023≤a := cl.trans ca
    exact (show 2^1023≤a by exact_mod_cast h).trans ab
  have firstLe : first n≤b := (Nat.le_add_right .. : first n≤a).trans ab
  have Qnat : 0<Q := pow_pos (by decide : 0<2) _
  have skipped := clipped_skips_prefix lo hi early (D:=Q) Qnat le_rfl
  change b<clippedStart n Q at skipped
  unfold clippedStart at skipped
  have product : b*Q<n := by
    obtain less|h := lt_max_iff.mp skipped
    · exact (not_lt_of_ge firstLe less).elim
    rcases lt_max_iff.mp h with h|small
    · have e := (Nat.le_div_iff_mul_le Qnat).mp (Nat.le_of_lt_succ h)
      omega
    · exact (not_lt_of_ge bit small).elim
  have bSmall : (b:ℝ)*(Q:ℝ)<n := by exact_mod_cast product
  rintro ⟨u,v,uv,x,lx,xu,eq⟩
  have castQ : (Q:ℝ)=2^1024 := by simp only [Q,Nat.cast_pow,Nat.cast_ofNat]
  rw [←castQ] at lx xu
  have xp := (div_pos np Qp).trans_le lx
  let y := (n:ℝ)/x
  have yp : 0<y := div_pos np xp
  have prod : x*y=n := mul_div_cancel₀ _ xp.ne'
  have yu : y≤(Q:ℝ) := (div_le_iff₀ xp).mpr (by linarith only [(div_le_iff₀ Qp).mp lx])
  have right (v w : ℝ) (wp : 0≤w) (wc : w≤(Q:ℝ)) (vw : v*w=n) : (b:ℝ)<v := by
    by_contra! bad
    have h := mul_le_mul bad wc wp (Nat.cast_nonneg b)
    linarith only [h,bSmall,vw]
  have smallX := right x y yp.le yu prod
  have smallY := right y x xp.le xu ((mul_comm ..).trans prod)
  have wt := (Nat.dvd_prime Nat.prime_two).mp (uv ▸ dvd_mul_right u v)
  have sq : (Real.sqrt ((2:ℝ)*n))^2=2*n := Real.sq_sqrt (by positivity)
  rcases wt with rfl|rfl
  · have bound := trace_ineq aPos ab smallY (xu.trans_lt aLarge) ((mul_comm ..).trans prod) range
    simp only [Nat.cast_one,Nat.cast_ofNat,f,one_mul,sq] at eq
    dsimp only [y] at bound
    rw [mul_div_assoc] at eq
    linarith only [bound,eq]
  · have bound := trace_ineq aPos ab smallX (yu.trans_lt aLarge) prod range
    change f (Real.sqrt ((2:ℝ)*n)) (2*x)=z at eq
    have fEq : f (Real.sqrt ((2:ℝ)*n)) (2*x) = 2*x+y := by unfold f y; rw [sq]; field_simp; ring
    linarith only [bound,eq,fEq]

/-- The integer-compatible partner clip yields a subinterval of the loose
reciprocal-width interval, so the same prefix fails for every valid partner cap. -/
theorem prefix_clipped {n D j : ℕ} (lo : 2^2047+2^1702≤n) (hi : n<2^2048)
    (dp : 0<D) (cap : D≤2^1024) (early : j<2^333) {z : ℤ}
    (range : Rounded.labelLow n (startAt n (first n) j) (stopAt n (first n) j) 2 1≤z ∧
      z≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1) :
    ¬Admits n 2 (clippedStart n D) n.sqrt z := by
  have div := Nat.lt_mul_div_succ (n-1) dp
  have prod : n≤D*((n-1)/D+1) := by omega
  have lower := prod.trans (Nat.mul_le_mul cap (show (n-1)/D+1≤clippedStart n D from
    (le_max_left ..).trans (le_max_right ..)))
  have lower' : (n:ℝ)/2^1024≤clippedStart n D := (div_le_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact_mod_cast lower)
  have upper : (n.sqrt:ℝ)≤2^1024 := by
    exact_mod_cast (QuotientStripTailCost.root_bounds (by omega : 2^2047≤n) hi).2.1.le
  rintro ⟨a,b,ab,x,lx,xu,h⟩
  exact (prefix_rejected lo hi early range).2 ⟨a,b,ab,x,lower'.trans lx,xu.trans upper,h⟩

/-- The width screen eliminates 2^308 distinct positive nonsquares that pass
the specified initial-direction congruence, using the public 1,024-bit partner cap. -/
theorem many_prefix_rejected {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (low : 2^2047+2^1702≤p*q) (hi : p*q<2^2048) (qcap : q≤2^1024)
    (mp : 0<M) (cap : M≤120120) :
    ∃ z : Fin (2^308) → ℤ, Function.Injective (fun i => (z i)^2-8*((p*q:ℕ):ℤ)) ∧
      ∀ i, z i ≡ 2+((p*q:ℕ):ℤ) [ZMOD M] ∧ 0<(z i)^2-8*((p*q:ℕ):ℤ) ∧
        ¬IsSquare ((z i)^2-8*((p*q:ℕ):ℤ)) ∧
        ¬Admits (p*q) 2 (clippedStart (p*q) (2^1024)) (p*q).sqrt (z i) := by
  obtain ⟨z,inj,rows⟩ := QuotientStripInitialCoverage.many_false_public hp hq ord low hi qcap mp cap
  refine ⟨z,inj,fun i => ?_⟩
  obtain ⟨res,pos,ns,j,early,_,lb,ub⟩ := rows i
  exact ⟨res,pos,ns,prefix_clipped low hi (by positivity) le_rfl early ⟨lb,ub⟩⟩

private theorem square_root_bounds (n : ℕ) : (n.sqrt:ℝ) ≤ Real.sqrt n ∧ Real.sqrt n < (n.sqrt:ℝ)+1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' n
  · apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' n

/-- Every integer in the covered unit-direction tail has a real allocation,
even when the smaller-factor interval uses integer endpoints. -/
theorem tail_interval {n L : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) (lp : 0<L)
    (room : L+2^680≤n.sqrt) {z : ℤ}
    (lb : 2*(n.sqrt:ℤ)+4≤z) (ub : z≤2*(n.sqrt:ℤ)+4+2^333) :
    Admits n 1 L n.sqrt z ∧ 0<z^2-4*(n:ℤ) ∧ ∃ j : ℤ, QuotientStripTailSweep.Admitted n j z := by
  refine ⟨?_,QuotientStripTailSweep.interval_covered lo hi lb ub⟩
  let T := n.sqrt
  let t := Real.sqrt (n:ℝ)
  have sq : t^2=n := Real.sq_sqrt (by positivity)
  obtain ⟨tlo,thi⟩ := square_root_bounds n
  change (T:ℝ)≤t at tlo
  change t<(T:ℝ)+1 at thi
  have Lpos : 0<(L:ℝ) := by exact_mod_cast lp
  have gap : (L:ℝ)+2^680≤T := by exact_mod_cast room
  have order : (L:ℝ)≤T := by linarith only [gap]
  have Tpos := Lpos.trans_le order
  have nonzero : 0<n := by omega
  have tpos := Tpos.trans_le tlo
  have upper : (T:ℝ)<2^1024 := by exact_mod_cast (QuotientStripTailCost.root_bounds lo hi).2.1
  have left : 2*(T:ℝ)+4≤z := by exact_mod_cast lb
  have right : (z:ℝ)≤2*(T:ℝ)+4+2^333 := by exact_mod_cast ub
  apply (unit_iff nonzero Lpos order).mpr
  have squareT := (sq_lt_sq₀ tpos.le (by positivity : (0:ℝ)≤(T:ℝ)+1)).mpr thi
  have FT : f t T≤2*(T:ℝ)+3 := by
    have bottom : (1:ℝ)≤T := by linarith only [gap,Lpos.le]
    have bound : t^2/(T:ℝ)≤T+3 := (div_le_iff₀ Tpos).mpr (by nlinarith only [squareT,bottom])
    unfold f
    linarith only [bound]
  have large := pow_le_pow_left₀ (by positivity : (0:ℝ)≤2^680) (by linarith only [tlo,gap] : (2:ℝ)^680≤t-L) 2
  have sqGap : (2:ℝ)^334*(L:ℝ)≤(t-L)^2 := by
    have cap := mul_le_mul_of_nonneg_left (order.trans upper.le) (show (0:ℝ)≤2^334 by positivity)
    linarith only [cap,large]
  have FL := (le_div_iff₀ Lpos).mpr sqGap
  rw [sub_sq_comm t (L:ℝ),←excess Lpos] at FL
  exact ⟨((extremal tpos Lpos order order le_rfl).1.trans FT).trans (by linarith only [left]),
    (show (z:ℝ)≤f t L by linarith only [right,tlo,FL]).trans (le_max_left ..)⟩

/-- Uniform public check for starts covered by the stationary-band window. -/
theorem tail_room {n L : ℕ} (lo : 2^2047≤n) (hi : n<2^2048)
    (early : (L:ℝ)≤17*Real.sqrt n/20) : L+2^680≤n.sqrt := by
  have huge : (11:ℝ)*2^1020≤n.sqrt := by exact_mod_cast (QuotientStripTailCost.root_bounds lo hi).1
  have bound := (square_root_bounds n).2
  exact_mod_cast (show (L:ℝ)+2^680≤n.sqrt by linarith only [huge,bound,early])

open QuotientStripWheelDensity QuotientStripTailSweep QuotientStripPersistentSieve PersistentLocalSurvivors

/-- Counting distinct nonsquare discriminants surviving both the real width
interval and every wheel supported on primes through 239. -/
def ManyPersistent (n L : ℕ) (extra : ℕ → Prop := fun _ => True) : Prop :=
  ∃ H : Finset ℤ, 2^267<H.card ∧ ∀ D∈H, 0<D ∧ ¬IsSquare D ∧
    ∃ z : ℕ, ∃ j : ℤ, Admitted n j z ∧ Admits n 1 L n.sqrt z ∧ D=(z:ℤ)^2-4*n ∧ extra z ∧
      ∀ m : ℕ, 0<m → (∀ ℓ : ℕ, ℓ.Prime → ℓ∣m → ℓ≤239) →
        AdmissibleSum (n:ZMod m) z ∧ IsSquare (D:ZMod m)

theorem persistent_with {p q L : ℕ} {extra : ℕ → Prop} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) (pl : 239<p)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (lp : 0<L) (room : L+2^680≤(p*q).sqrt)
    (guard : ∀ z, start (p*q)≤z → z≤start (p*q)+2^333 → extra z) :
    ManyPersistent (p*q) L extra := by
  classical
  let n := p*q
  let t := n.sqrt
  let A := WrongOffsets 239 (t+2) (2^332-1) p q
  let I (k : A) : Fin W := ⟨2*k.val.val,by have o := k.val.isLt; dsimp [W]; omega⟩
  let Z (k : A) := start n+(I k).val
  let disc (k : A) := ((Z k):ℤ)^2-4*(n:ℤ)
  have index : Function.Injective I := by
    intro x y h
    have eq := congrArg Fin.val h
    change 2*x.val.val=2*y.val.val at eq
    exact Subtype.ext (Fin.ext (by omega))
  have inject : Function.Injective disc := (distinct_positive lo hi).1.comp index
  have height (k : A) : Z k=2*(t+2+k.val.val) := by dsimp [Z,I,start,t]; omega
  letI : Fintype A := by dsimp [A,WrongOffsets]; infer_instance
  refine ⟨Finset.univ.image disc,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact wrong_midpoints hp hq pl (pl.trans_le ord) (t+2)
  intro D mem
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨squares,wrong⟩ := k.property
  obtain ⟨lb,ub⟩ := valid_band lo hi (I k)
  change 4*n < (Z k)^2 at lb
  change Z k < n+1 at ub
  have no : ¬IsSquare (disc k) := by
    intro square
    apply wrong
    rw [←height]
    exact sum_of_square_int hp hq ord lb.le ub square
  have iz := (I k).isLt
  change (I k).val<2^333 at iz
  have lz : start n ≤ Z k := Nat.le_add_right ..
  have uz : Z k ≤ start n+2^333 := Nat.add_le_add_left iz.le _
  change 2*(p*q).sqrt+4≤Z k at lz
  change Z k≤2*(p*q).sqrt+4+2^333 at uz
  obtain ⟨allocation,pos,j,covered⟩ := tail_interval lo hi lp room (z:=((Z k):ℤ))
    (by exact_mod_cast lz) (by exact_mod_cast uz)
  refine ⟨pos,no,Z k,j,covered,allocation,rfl,guard _ lz uz,?_⟩
  intro m mpos support
  have powers (ℓ : ℕ) (prime : ℓ.Prime) (small : ℓ≤239) (e : ℕ) :
      AdmissibleSum (↑n:ZMod (ℓ^e)) (Z k) := by
    have mem : ℓ∈smallPrimes 239 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime⟩
    have pair := local_pair (squares ℓ mem e)
    rw [height]; push_cast
    dsimp [AdmissibleSum,n]
    push_cast at pair ⊢
    exact pair
  have adm := combine powers m mpos support
  exact ⟨adm,by simpa only [disc,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] using (reduce_both (dvd_refl m) adm).2⟩

theorem persistent {p q L : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) (pl : 239<p)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (lp : 0<L) (room : L+2^680≤(p*q).sqrt) :
    ManyPersistent (p*q) L := persistent_with hp hq ord pl lo hi lp room (fun _ _ _ => trivial)

/-- The original balanced lower endpoint leaves the whole population in the
real allocation interval for every covered product. -/
theorem ordinary_widths {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) (pl : 239<p)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) : ManyPersistent (p*q) (first (p*q)) :=
  persistent hp hq ord pl lo hi (by unfold first; omega) (tail_room lo hi (original_fits lo))

/-- Even the strongest public 1,024-bit partner bound leaves the entire
persistent population within the real width relaxation on this product range.
The blocks counted here belong to the complete ordinary unit-direction sweep. -/
theorem clipped_widths {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q) (pl : 239<p)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (cut : 400*(p*q)≤289*(2^1024-4)^2) :
    ManyPersistent (p*q) (clippedStart (p*q) (2^1024-1)) := by
  have bound := clipped_fits lo cut (partner:=le_rfl)
  apply persistent hp hq ord pl lo hi _ (tail_room lo hi bound)
  exact lt_of_lt_of_le (by decide : 0<2^1023) ((le_max_right ..).trans (le_max_right ..))

/-- If the prime gap and the gap to a 2:1 factor ratio exceed the trace band,
every tail label misses all multiples of either prime, so its full gcd content
is one. -/
theorem trace_unit {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (separated : p+4+2^333<q) (balanced : q+4+2^333<2*p)
    (low : start (p*q)≤z) (high : z≤start (p*q)+2^333) : (z^2).Coprime (p*q) := by
  let T := (p*q).sqrt
  have pp : p≤T := Nat.le_sqrt'.mpr (by simpa only [pow_two] using Nat.mul_le_mul_left p (by omega : p≤q))
  have center : 2*T≤p+q := by
    have h := Nat.sqrt_le' (p*q)
    change T^2≤p*q at h
    have four : (2*T)^2≤(p+q)^2 := by nlinarith only [h,two_mul_le_add_sq p q]
    exact Nat.mul_self_le_mul_self_iff.mp (by simpa only [←pow_two] using four)
  change 2*T+4≤z at low
  change z≤2*T+4+2^333 at high
  have avoids (r a : ℕ) (below : r*a<z) (above : z<r*(a+1)) : ¬r∣z := by
    rintro ⟨b,rfl⟩
    rcases le_or_gt b a with lt|ge
    · exact (not_lt_of_ge (Nat.mul_le_mul_left r lt)) below
    · exact (not_lt_of_ge (Nat.mul_le_mul_left r ge)) above
  have punit := hp.coprime_iff_not_dvd.mpr (avoids p 2 (by omega) (by omega))
  have qunit := hq.coprime_iff_not_dvd.mpr (avoids q 1 (by omega) (by omega))
  exact (punit.symm.mul_right qunit.symm).pow_left 2

/-- On this interior family, the same >2^267 distinct failures survive even
when the whole-product content is normalized before the local tests. -/
theorem clipped_primitive {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : 239<p)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (cut : 400*(p*q)≤289*(2^1024-4)^2)
    (separated : p+4+2^333<q) (balanced : q+4+2^333<2*p) :
    ManyPersistent (p*q) (clippedStart (p*q) (2^1024-1)) (fun z => (z^2).Coprime (p*q)) := by
  have bound := clipped_fits lo cut (partner:=le_rfl)
  exact persistent_with hp hq (by omega) pl lo hi
    (lt_of_lt_of_le (by decide : 0<2^1023) ((le_max_right ..).trans (le_max_right ..)))
    (tail_room lo hi bound) (fun _ => trace_unit hp hq separated balanced)

open FullWidthQuarticLaterMidpoint in
/-- A certified 2,048-bit prime product satisfies the interior-family guards. -/
theorem quartic_tail : ManyPersistent N (clippedStart N (2^1024-1)) (fun z => (z^2).Coprime N) := by
  obtain ⟨cert,_,_,_,lo,hi⟩ := FullWidthQuarticLaterMidpoint.data
  have eqn : p*q=N := by simpa only [List.prod_cons,List.prod_nil,mul_one] using cert.1
  exact eqn ▸ clipped_primitive p_prime q_prime (by decide +kernel) (eqn ▸ lo) (eqn ▸ hi)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeFactors.QuotientStripAllocationTail
