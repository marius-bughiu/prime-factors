import PrimeFactors.QuotientStripInitialDirection
import PrimeFactors.QuotientStripInitialSquares
import PrimeFactors.QuotientStripTailCover

/-! # Distinct false discriminants before a global square can split the input

On the first 2^333 full blocks the weights are 2 and 1. Adjacent chord
intervals overlap because the downward allowance covers the single missing
column between blocks. Counting one residue class gives false positives for
every fixed wheel of modulus at most 120120.
-/

namespace PrimeFactors.QuotientStripInitialCoverage

open QuotientStripScheduleCost QuotientStripSlopeRestart QuotientStripInitialDirection
open QuotientStripWideSlopeGeometry QuotientStripSurvivingBlocks
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

private noncomputable abbrev A (n j : ℕ) := startAt n (first n) j
private noncomputable abbrev B (n j : ℕ) := stopAt n (first n) j
private noncomputable def f (n x : ℝ) := 2*x+n/x
private noncomputable def pad (n a b : ℝ) := n*(b-a)^2/(4*a^2*b)

private theorem shifted {n c x : ℝ} (sq : 2*c^2=n) (xp : 0<x) :
    f n x=4*c+2*(x-c)^2/x := by
  unfold f
  field_simp
  nlinarith only [sq]

/-- If the displacement from the minimum is small compared to the squared
block width, the next block's allowance covers the gap between endpoints. -/
private theorem gap {n c b a e H : ℝ} (sq : 2*c^2=n) (cp : 0<c)
    (cb : c≤b) (step : a=b+1) (ae : a≤e) (cap : e≤2*c) (high : a-c≤H)
    (long : 48*H≤(e-a)^2) : f n a-pad n a e≤f n b := by
  have bp := cp.trans_le cb
  have ba : b≤a := by linarith
  have ap := bp.trans_le ba
  have ep := ap.trans_le ae
  have hpos : 0≤H := by linarith
  have dpos := sq_nonneg (e-a)
  have envelope : 4*a*e≤16*c^2 := by
    nlinarith only [mul_le_mul (ae.trans cap) cap ep.le (by linarith : 0≤2*c)]
  have E : 0≤2*b*a-n := by
    nlinarith only [sq,mul_le_mul cb (cb.trans ba) cp.le bp.le]
  have upper : 2*b*a-n≤6*c*H := by
    have h := mul_le_mul high (show a+c≤3*c by linarith) (by linarith : 0≤a+c) hpos
    nlinarith only [h,sq,mul_le_mul_of_nonneg_right ba ap.le]
  have K : (4*a*e)*(2*b*a-n) ≤ n*(e-a)^2*b := calc
    _ ≤ (16*c^2)*(6*c*H) := mul_le_mul envelope upper E (by positivity)
    _ = 2*c^3*(48*H) := by ring
    _ ≤ 2*c^3*(e-a)^2 := mul_le_mul_of_nonneg_left long (by positivity)
    _ = (2*c^2*(e-a)^2)*c := by ring
    _ ≤ (2*c^2*(e-a)^2)*b := mul_le_mul_of_nonneg_left cb (by positivity)
    _ = _ := by rw [sq]
  have exactGap : f n a-f n b=(2*b*a-n)/(a*b) := by
    unfold f
    field_simp
    rw [step]
    ring
  rw [sub_le_iff_le_add,←sub_le_iff_le_add',exactGap]
  unfold pad
  apply (div_le_div_iff₀ (mul_pos ap bp) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left K ap.le]

private theorem widths {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    2^342≤width n ∧ width n≤2^343 := by
  obtain ⟨_,_,rl,rh⟩ := QuotientStripTailCost.root_bounds lo hi
  unfold width
  omega

private theorem adjacent {n i : ℕ} (lo : 2^2047≤n) (hi : n<2^2048)
    (early : i+1<2^333) :
    f n (A n (i+1))-pad n (A n (i+1)) (B n (i+1)) ≤ f n (B n i) := by
  obtain ⟨cl,ca,ab,_,_⟩ := prefix_bounds lo hi (show i<2^333 by omega)
  obtain ⟨_,ca',ab',eh,_⟩ := prefix_bounds lo hi early
  obtain ⟨wl,_⟩ := widths lo hi
  have cb : center n≤(B n i:ℝ) := ca.trans (by exact_mod_cast ab)
  have step : (A n (i+1):ℝ)=(B n i:ℝ)+1 := by
    exact_mod_cast (show A n (i+1)=B n i+1 by unfold A B stopAt startAt; rw [Nat.succ_mul]; omega)
  have len : (B n (i+1):ℝ)-(A n (i+1):ℝ)≥2^341 := by
    have h : A n (i+1)+2^341≤B n (i+1) := by unfold B stopAt A; omega
    have r : (A n (i+1):ℝ)+2^341≤(B n (i+1):ℝ) := by exact_mod_cast h
    linarith
  have ae : (A n (i+1):ℝ)≤B n (i+1) := by exact_mod_cast ab'
  apply gap (center_sq n) (lt_of_lt_of_le (by norm_num) cl) cb step ae
      (by linarith only [eh,cl]) (H:=2^676+1) (by linarith only [ae,eh])
  have h := (sq_le_sq₀ (by positivity) (le_trans (by positivity) len)).mpr len
  norm_num1 at h ⊢
  linarith only [h]

private theorem first_low {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    f n (A n 0)-pad n (A n 0) (B n 0) ≤ 4*center n+2 := by
  obtain ⟨cl,ca,ab,_,_⟩ := prefix_bounds lo hi (j:=0) (by decide +kernel)
  have ca' : (A n 0:ℝ)≤center n+1 := by
    simpa [A,startAt] using (start_bounds (n:=n) (by omega)).2
  have ap : (0:ℝ)<A n 0 := by linarith only [ca,cl]
  have bp : (0:ℝ)<B n 0 := ap.trans_le (by exact_mod_cast ab)
  have d := (sq_le_sq₀ (sub_nonneg.mpr ca) (by norm_num : (0:ℝ)≤1)).mpr
    (show (A n 0:ℝ)-center n≤1 by linarith only [ca'])
  have q : 2*((A n 0:ℝ)-center n)^2/(A n 0:ℝ)≤2 := by
    apply (div_le_iff₀ ap).mpr
    linarith only [d,ca,cl]
  have pp : 0≤pad n (A n 0) (B n 0) := by unfold pad; positivity
  rw [shifted (center_sq n) ap]
  linarith only [q,pp]

private theorem last_displacement {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    (3:ℝ)*2^673≤(B n (2^333-1):ℝ)-center n := by
  let j : ℕ := 2^333-1
  obtain ⟨wl,_⟩ := widths lo hi
  have last_step : j+1=2^333 := Nat.sub_add_cancel (by decide +kernel)
  have add : B n j+1=first n+2^333*width n := by
    unfold B stopAt startAt
    rw [←last_step,Nat.succ_mul]
    omega
  have step := Nat.mul_le_mul_left (2^333) wl
  have lower : first n+3*2^673≤B n j := by omega
  have lower' : (first n:ℝ)+3*2^673≤(B n j:ℝ) := by exact_mod_cast lower
  change _≤(B n j:ℝ)-center n
  linarith only [lower',(start_bounds (n:=n) (by omega)).1]

private theorem last_cap {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    (B n (2^333-1):ℝ)≤2^1025 := by
  obtain ⟨cl,_,_,bh,_⟩ := prefix_bounds lo hi (j:=2^333-1) (by decide +kernel)
  have cpos : 0≤center n := Real.sqrt_nonneg _
  have ccap : center n≤(2:ℝ)^1024 := by
    apply (sq_le_sq₀ cpos (by positivity)).mp
    have h : (n:ℝ)≤2^2048 := by exact_mod_cast hi.le
    norm_num1 at h ⊢
    nlinarith only [center_sq n,h]
  norm_num1 at bh ccap ⊢
  linarith only [bh,ccap]

private theorem last_high {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    4*center n+2^325 ≤ f n (B n (2^333-1)) := by
  let j : ℕ := 2^333-1
  have delta := last_displacement lo hi
  have bcap := last_cap lo hi
  change (3:ℝ)*2^673≤(B n j:ℝ)-center n at delta
  change (B n j:ℝ)≤2^1025 at bcap
  have cpos : 0≤center n := Real.sqrt_nonneg _
  have bp : (0:ℝ)<B n j := by linarith only [delta,cpos]
  have squared := (sq_le_sq₀ (by positivity) ((by positivity : (0:ℝ)≤3*2^673).trans delta)).mpr delta
  have q : (2:ℝ)^325≤2*((B n j:ℝ)-center n)^2/(B n j:ℝ) := by
    apply (le_div_iff₀ bp).mpr
    norm_num1 at bcap squared ⊢
    linarith only [bcap,squared]
  change _ ≤ f n (B n j)
  rw [shifted (center_sq n) bp]
  linarith only [q]

/-- Every integer in this interval is one of the signed, rounded labels
in an actual initial block. The proof uses both endpoints of the chord. -/
theorem covers {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) {z : ℤ}
    (left : 4*center n+2≤(z:ℝ)) (right : (z:ℝ)≤4*center n+2^325) :
    ∃ j<2^333, owner n (first n) j=(2,1) ∧
      Rounded.labelLow n (startAt n (first n) j) (stopAt n (first n) j) 2 1≤z ∧
      z≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1 := by
  obtain ⟨j,early,bottom,top⟩ := QuotientStripTailCover.chain_cover
    (fun k => -f n (B n k)) (fun k => -(f n (A n k)-pad n (A n k) (B n k)))
    (2^333-1) (-(z:ℝ)) (neg_le_neg ((first_low lo hi).trans left))
    (neg_le_neg (right.trans (last_high lo hi))) (fun i h => neg_le_neg (adjacent lo hi (by omega)))
  have ej : j<2^333 := by omega
  have bottom' := le_of_neg_le_neg top
  have top' := le_of_neg_le_neg bottom
  obtain ⟨cl,ca,ab,_,_⟩ := prefix_bounds lo hi ej
  have ap : 0<A n j := by exact_mod_cast (show (0:ℝ)<A n j by linarith only [cl,ca])
  have bp := ap.trans_le ab
  have sqN := Real.sq_sqrt (by positivity : (0:ℝ)≤n)
  have eqn := (Rounded.endpoints_iff (N:=(n:ℤ)) (a:=(A n j:ℤ)) (b:=(B n j:ℤ))
    (u:=2) (v:=1) (z:=z) (by exact_mod_cast sqN) (by exact_mod_cast ap) (by exact_mod_cast bp)).mpr
  refine ⟨j,ej,QuotientStripInitialDirection.forced lo hi ej,eqn ?_⟩
  simp only [Int.cast_ofNat,Int.cast_one,Int.cast_natCast,Band.F,Band.pad,sqN,one_mul]
  exact ⟨(sub_le_sub_right (min_le_left ..) _).trans bottom',(top'.trans (le_max_right ..))⟩

/-- Every rounded candidate in a prefix block has a positive label,
including in an implementation that enumerates signed integers. -/
theorem rounded_positive {n j : ℕ} {z : ℤ} (lo : 2^2047≤n) (hi : n<2^2048)
    (early : j<2^333)
    (range : Rounded.labelLow n (startAt n (first n) j) (stopAt n (first n) j) 2 1≤z ∧
      z≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1) : 0<z := by
  let a : ℝ := A n j
  let b : ℝ := B n j
  obtain ⟨cl,ca,ab,bh,_⟩ := prefix_bounds lo hi early
  have ap : 0<a := by linarith only [cl,ca]
  have ab' : a≤b := by dsimp [a,b]; exact_mod_cast ab
  have bp := ap.trans_le ab'
  have double : b-a≤a := by linarith only [bh,cl,ca]
  have span := (sq_le_sq₀ (sub_nonneg.mpr ab') ap.le).mpr double
  have npos : (0:ℝ)≤n := by positivity
  have allowance : pad n a b≤(n:ℝ)/b := calc
    _ ≤ (n:ℝ)*a^2/(4*a^2*b) := by
      unfold pad
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left span npos) (by positivity)
    _ = ((n:ℝ)/b)/4 := by field_simp; ring
    _ ≤ (n:ℝ)/b := by linarith only [div_nonneg npos bp.le]
  have lower : pad n a b < min (f n a) (f n b) := by
    apply lt_min
    · have d := div_le_div_of_nonneg_left npos ap ab'
      unfold f
      linarith only [allowance,d,ap]
    · unfold f
      linarith only [allowance,bp]
  have sqN := Real.sq_sqrt (by positivity : (0:ℝ)≤n)
  change (0:ℝ)<A n j at ap
  change (0:ℝ)<B n j at bp
  have rr := ((Rounded.endpoints_iff (N:=(n:ℤ)) (a:=(A n j:ℤ)) (b:=(B n j:ℤ))
    (u:=2) (v:=1) (z:=z) (by exact_mod_cast sqN) (by exact_mod_cast ap) (by exact_mod_cast bp)).mp range).1
  simp only [Int.cast_ofNat,Int.cast_one,Int.cast_natCast,Band.F,Band.pad,sqN,one_mul] at rr
  change min (f n a) (f n b)-pad n a b≤(z:ℝ) at rr
  exact_mod_cast (sub_pos.mpr lower).trans_le rr

/-- The two block inequalities needed to exclude both prime sums. -/
def Guard (p q j : ℕ) : Prop :=
  q<2*startAt (p*q) (first (p*q)) j ∧ stopAt (p*q) (first (p*q)) j<p

/-- The actual owner is 2/1 and its whole upper-rounded label range has
no positive square-producing label. This includes labels the wheel drops. -/
def NoSquareAt (n j : ℕ) : Prop :=
  owner n (first n) j=(2,1) ∧ ∀ z : ℤ, 0<z →
    z≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1 →
    ¬IsSquare (z^2-8*(n:ℤ))

theorem no_initial_square_of_guard {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (early : j<2^333)
    (guard : Guard p q j) : NoSquareAt (p*q) j := by
  refine ⟨QuotientStripInitialDirection.forced lo hi early,?_⟩
  obtain ⟨left,right⟩ := guard
  obtain ⟨cl,ca,ab,_,_⟩ := prefix_bounds lo hi early
  have ap : 3≤startAt (p*q) (first (p*q)) j := by
    exact_mod_cast (show (3:ℝ)≤startAt (p*q) (first (p*q)) j by linarith only [cl,ca])
  exact fun z zp zh => QuotientStripInitialSquares.rounded_no_square hp hq ord
    (ap.trans (ab.trans right.le)) left ab right zp zh

/-- Every positive label in the initial prefix has a nonsquare
discriminant whenever the larger prime is at most five quarters of the smaller. -/
theorem no_initial_square {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p) (early : j<2^333) :
    NoSquareAt (p*q) j :=
  no_initial_square_of_guard hp hq ord lo hi early (before_factor lo hi hp.pos hq.pos ratio early)

/-- The same class survives exact weighted and unrestricted sum-pair
tests, and discriminant-square tests, for every divisor of the wheel. -/
theorem local_images {n M d : ℕ} {z : ℤ} (divisor : d∣M)
    (res : z ≡ 2+(n:ℤ) [ZMOD M]) :
    (∃ x y : ZMod d, x*y=n ∧ 2*x+y=z) ∧
    (∃ a b : ZMod d, a*b=2*n ∧ a+b=z) ∧
    IsSquare ((z:ZMod d)^2-8*n) := by
  have eqn := (ZMod.intCast_eq_intCast_iff z (2+(n:ℤ)) d).mpr
    (Int.ModEq.of_dvd (by exact_mod_cast divisor) res)
  push_cast at eqn
  refine ⟨⟨1,n,one_mul _,by rw [eqn,mul_one]⟩,⟨2,n,rfl,eqn.symm⟩,2-n,?_⟩
  rw [eqn]
  ring

/-- A wheel-surviving family indexed by 2^308 different discriminants on
actual blocks of the ordinary schedule. -/
def ManyFalse (n M : ℕ) : Prop :=
    ∃ z : Fin (2^308) → ℤ, Function.Injective (fun k => (z k)^2-8*(n:ℤ)) ∧
      ∀ k, z k ≡ 2+(n:ℤ) [ZMOD M] ∧ 0<(z k)^2-8*(n:ℤ) ∧
        ¬IsSquare ((z k)^2-8*(n:ℤ)) ∧
        ∃ j<2^333, owner n (first n) j=(2,1) ∧
          Rounded.labelLow n (startAt n (first n) j) (stopAt n (first n) j) 2 1≤z k ∧
          z k≤Rounded.labelHigh n (startAt n (first n) j) (stopAt n (first n) j) 2 1

theorem many_false_of_guard {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (guard : ∀ j<2^333, Guard p q j)
    (positive : 0<M) (cap : M≤120120) : ManyFalse (p*q) M := by
  let n := p*q
  change ∃ z : Fin (2^308) → ℤ, _
  let base := 4*center n+2
  let c : ℤ := 2+(n:ℤ)
  let t : ℤ := ⌈(base-(c:ℝ))/(M:ℝ)⌉
  let z (k : Fin (2^308)) : ℤ := c+(M:ℤ)*(t+(k:ℕ))
  have mp : (0:ℝ)<M := by exact_mod_cast positive
  have ml : (M:ℝ)≤120120 := by exact_mod_cast cap
  have l : base-(c:ℝ)≤(t:ℝ)*M :=
    (div_le_iff₀ mp).mp (Int.le_ceil ((base-(c:ℝ))/(M:ℝ)))
  have h : (t:ℝ)*M < base-(c:ℝ)+M := by
    have r := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one ((base-(c:ℝ))/(M:ℝ))) mp
    rwa [add_mul,div_mul_cancel₀ _ mp.ne',one_mul] at r
  have bounds (k : Fin (2^308)) : base≤(z k:ℝ) ∧ (z k:ℝ)≤4*center n+2^325 := by
    have kp : (0:ℝ)≤(k:ℕ) := by positivity
    have kl : ((k:ℕ):ℝ)+1≤2^308 := by exact_mod_cast (show (k:ℕ)+1≤2^308 from k.isLt)
    have work := mul_le_mul ml kl (by positivity) (by norm_num : (0:ℝ)≤120120)
    change _≤((c+(M:ℤ)*(t+(k:ℕ)):ℤ):ℝ) ∧ _
    dsimp only [z]; push_cast
    dsimp only [base] at h ⊢
    norm_num1 at work ⊢
    constructor
    · nlinarith only [l,mul_nonneg mp.le kp,show base=4*center n+2 from rfl]
    · nlinarith only [work,h]
  have cp : 0≤center n := Real.sqrt_nonneg _
  have above (k : Fin (2^308)) : 4*center n<(z k:ℝ) := by
    have l := (bounds k).1
    dsimp only [base] at l
    linarith only [l]
  have pos (k : Fin (2^308)) : 0<z k := by
    exact_mod_cast (show (0:ℝ)<z k by linarith only [cp,above k])
  refine ⟨z,?_,?_⟩
  · intro i j eqn
    have same : z i=z j := (sq_eq_sq₀ (pos i).le (pos j).le).mp (sub_left_inj.mp eqn)
    have same' : (M:ℤ)*(t+(i:ℕ))=(M:ℤ)*(t+(j:ℕ)) := add_left_cancel same
    have ij := mul_left_cancel₀ (show (M:ℤ)≠0 by exact_mod_cast positive.ne') same'
    apply Fin.ext
    omega
  · intro k
    obtain ⟨j,early,own,lb,ub⟩ := covers lo hi (bounds k).1 (bounds k).2
    have ns := (no_initial_square_of_guard hp hq ord lo hi early (guard j early)).2 (z k) (pos k) ub
    refine ⟨?_,?_,ns,j,early,own,lb,ub⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨-(t+(k:ℕ)),by dsimp [z,c,n]; ring⟩
    · have big := (sq_lt_sq₀ (show 0≤4*center n by linarith only [cp])
        (show 0≤(z k:ℝ) by exact_mod_cast (pos k).le)).mpr (above k)
      exact_mod_cast (show 0<(z k:ℝ)^2-8*(n:ℝ) by nlinarith only [big,center_sq n])

/-- Before a global square can yield a factor, at least 2^308 different
positive nonsquares survive any wheel up to 120120. -/
theorem many_false {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (ratio : 4*q≤5*p)
    (positive : 0<M) (cap : M≤120120) : ManyFalse (p*q) M :=
  many_false_of_guard hp hq ord lo hi (fun _ early => before_factor lo hi hp.pos hq.pos ratio early)
    positive cap

/-- A numerical lower bound on the public product and a cap on its larger
prime suffice. The search still begins at the ordinary balanced origin. -/
theorem no_initial_square_public {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (low : 2^2047+2^1702≤p*q) (hi : p*q<2^2048) (qcap : q≤2^1024) (early : j<2^333) :
    NoSquareAt (p*q) j := by
  have lo : 2^2047≤p*q := by omega
  exact no_initial_square_of_guard hp hq ord lo hi early
    (before_factor_gap lo hi hp.pos hq.pos (gap_from_product low hq.pos qcap) early)

/-- At least 2^308 wheel-compatible false discriminants precede any
global square hit under the public product condition and prime-width cap. -/
theorem many_false_public {p q M : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (low : 2^2047+2^1702≤p*q) (hi : p*q<2^2048) (qcap : q≤2^1024)
    (positive : 0<M) (cap : M≤120120) : ManyFalse (p*q) M := by
  have lo : 2^2047≤p*q := by omega
  exact many_false_of_guard hp hq ord lo hi
    (fun _ early => before_factor_gap lo hi hp.pos hq.pos (gap_from_product low hq.pos qcap) early)
    positive cap

end PrimeFactors.QuotientStripInitialCoverage
