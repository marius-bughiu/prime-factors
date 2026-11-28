import PrimeFactors.QuotientStripRatioPredictor

/-!
# Counting successful ratio predictions along a monotone curve

For ordered full-width prime factors, split the product into intervals of width
`2*X*H` and round the predicted ratio in units of `H/X`. A monotone piece
visits at most `2*(X/H)+1` distinct cells. In one cell, successful prime pairs
fit in a translated rectangle with sides `3*H` and `4*H`. An integer
occupancy bound for such rectangles therefore controls the fraction of prime
pairs for which a suffix-selected formula predicts their ratio accurately.
-/

namespace PrimeFactors.QuotientStripSuffixCurve

open Finset MixedPrefixSample RationalPredictionTurns QuotientStripRatioPredictor
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] eligible primes

/-- Uniform occupancy of a single translated rectangle in a specified odd product lane. -/
def RectangleCap (M H C : ℕ) : Prop :=
  ∀ w<M, Odd w → ∀ a b : ℕ, ∀ U : Finset (ℕ×ℕ),
    (∀ z∈U, a≤z.1 ∧ z.1<a+3*H ∧ b≤z.2 ∧ z.2<b+4*H ∧ (z.1*z.2)%M=w) → U.card≤C

private theorem coordinates {z : Pair} (hz : z∈eligible) :
    X≤z.1 ∧ z.1≤z.2 ∧ z.2<2*X ∧ 2*X^2≤z.1*z.2 ∧ Odd (z.1*z.2) := by
  rw [eligible,sample,mem_filter] at hz
  obtain ⟨p,q,_,prod,_⟩ := mem_ordered.mp hz.1
  rw [primes,mem_filter,mem_Ico] at p q
  have xp : 2<X := by decide +kernel
  exact ⟨p.1.1,hz.2.le,q.1.2,prod,
    (p.2.odd_of_ne_two (ne_of_gt (xp.trans_le p.1.1))).mul
    (q.2.odd_of_ne_two (ne_of_gt (xp.trans_le q.1.1)))⟩

/-- If the products and ratios are close, the individual coordinates are close. -/
private theorem geometric {x k h p q u v r t : ℝ} (xp : 0<x) (kp : 0<k)
    (hp : 0<h) (sc : k*h=x) (px : x≤p) (pq : p≤q) (qx : q<2*x)
    (ux : x≤u) (uv : u≤v) (vx : v<2*x) (rp : r*p=q) (tu : t*u=v)
    (nclose : p*q-u*v<2*x*h) (rclose : k*r-k*t<2) (tclose : k*t-k*r<2) :
    p<u+3*h ∧ q<v+4*h := by
  have pp := xp.trans_le px
  have up := xp.trans_le ux
  have qp := pp.trans_le pq
  have vp := up.trans_le uv
  have r1 : 1≤r := le_of_mul_le_mul_right (show 1*p≤r*p by simpa [rp] using pq) pp
  have r2 : r≤2 := le_of_mul_le_mul_right (show r*p≤2*p by rw [rp]; linarith only [qx,px]) pp
  have rr := mul_lt_mul_of_pos_left nclose (zero_lt_one.trans_le r1)
  have xh : 0≤2*x*h := by positivity
  have rr2 := mul_le_mul_of_nonneg_right r2 xh
  constructor
  · apply lt_of_not_ge
    intro far
    have ux2 := mul_le_mul_of_nonneg_right (show u≤2*x by linarith only [uv,vx]) up.le
    have ux3 := mul_le_mul_of_nonneg_left (show u≤p by linarith only [far,hp]) xp.le
    have diff := mul_le_mul_of_nonneg_right (show 3*h≤p-u by linarith only [far]) (by positivity : 0≤p+u)
    have sqd : 0≤(p-u)*(p+u) := mul_nonneg (by linarith only [far,hp]) (by positivity)
    have diff2 := mul_le_mul_of_nonneg_right r1 sqd
    have rhs := mul_lt_mul_of_pos_left tclose (by positivity : 0<u^2)
    have ns := mul_lt_mul_of_pos_left nclose kp
    have id : k*r*((p-u)*(p+u)) = k*(p*q-u*v)+u^2*(k*t-k*r) := by
      linear_combination k*p*rp - k*u*tu
    have low := mul_le_mul_of_nonneg_left (diff.trans (by simpa using diff2)) kp.le
    nlinarith only [low,ns,rhs,id,ux2,ux3,px,ux,
      mul_le_mul_of_nonneg_left (add_le_add px ux) xp.le,
      congrArg (fun a : ℝ => 2*x*a) sc, congrArg (fun a : ℝ => 3*(p+u)*a) sc]
  · apply lt_of_not_ge
    intro far
    have npos : 0<u*v := by positivity
    have rhs := mul_lt_mul_of_pos_left rclose npos
    have ns := mul_lt_mul_of_pos_left (rr.trans_le rr2) kp
    have id : k*((q-v)*(q+v))= k*(r*(p*q-u*v))+(u*v)*(k*r-k*t) := by
      linear_combination -k*q*rp + k*v*tu
    have diff := mul_le_mul_of_nonneg_right (show 4*h≤q-v by linarith only [far]) (by positivity : 0≤q+v)
    have low := mul_le_mul_of_nonneg_left diff kp.le
    have ux2 := mul_le_mul_of_nonneg_right (show u≤2*x by linarith only [uv,vx]) vp.le
    have ux3 := mul_le_mul_of_nonneg_left (show v≤q by linarith only [far,hp]) xp.le
    have xx := mul_le_mul_of_nonneg_left (add_le_add (px.trans pq) (ux.trans uv)) xp.le
    nlinarith only [low,ns,rhs,id,ux2,ux3,xx,
      congrArg (fun a : ℝ => 4*x*a) sc, congrArg (fun a : ℝ => 4*(q+v)*a) sc]

/-- Public product supplied to the predictor. -/
def productOf (z : Pair) := z.1*z.2
private def row (H : ℕ) (z : Pair) := productOf z/(2*X*H)
private noncomputable def col (K : ℕ) (f : ℕ→ℝ) (z : Pair) := ⌊(K:ℝ)*f (productOf z)⌋₊

private theorem rows {z : Pair} {K H : ℕ} (hp : 0<H) (sc : K*H=X) (hz : z∈eligible) :
    K≤row H z ∧ row H z<2*K := by
  obtain ⟨pl,pq,qu,lo,_⟩ := coordinates hz
  have xp : 0<X := by decide +kernel
  have dpos : 0<2*X*H := by positivity
  have upper := Nat.mul_lt_mul_of_lt_of_le (pq.trans_lt qu) qu.le (by omega : 0<2*X)
  have lower : K*(2*X*H)=2*X^2 := by rw [←sc]; ring
  have top : 2*K*(2*X*H)=2*X*(2*X) := by rw [←sc]; ring
  exact ⟨(Nat.le_div_iff_mul_le dpos).mpr (lower ▸ lo),
    (Nat.div_lt_iff_lt_mul dpos).mpr (top ▸ upper)⟩

private theorem cols {z : Pair} {K : ℕ} {f : ℕ→ℝ} (prec : K≤2^683) (hz : z∈eligible)
    (hit : f (productOf z)≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤f (productOf z)+1/(2:ℝ)^683) :
    K≤col K f z+1 ∧ col K f z≤2*K ∧ 0≤(K:ℝ)*f (productOf z) := by
  obtain ⟨pl,pq,qu,_,_⟩ := coordinates hz
  have xp : 0<X := by decide +kernel
  have pp : (0:ℝ)<z.1 := by exact_mod_cast xp.trans_le pl
  have rat1 : (1:ℝ)≤(z.2:ℝ)/z.1 := (le_div_iff₀ pp).mpr (by simpa using (show (z.1:ℝ)≤z.2 by exact_mod_cast pq))
  have rat2 : (z.2:ℝ)/z.1≤2 := (div_le_iff₀ pp).mpr (by exact_mod_cast qu.le.trans (Nat.mul_le_mul_left 2 pl))
  have k0 : (0:ℝ)≤K := by positivity
  have bounded : (K:ℝ)*(1/(2:ℝ)^683)≤1 := by
    simpa only [mul_one_div,div_le_one (by positivity : (0:ℝ)<2^683)] using (show (K:ℝ)≤2^683 by exact_mod_cast prec)
  have lo := mul_le_mul_of_nonneg_left (rat1.trans hit.2) k0
  have hi := mul_le_mul_of_nonneg_left (hit.1.trans rat2) k0
  have pos : 0≤(K:ℝ)*f (productOf z) := mul_nonneg k0 (by linarith only [rat1,hit.2,show 1/(2:ℝ)^683≤1 by norm_num])
  have fl := Nat.floor_le pos
  have fu := Nat.lt_floor_add_one ((K:ℝ)*f (productOf z))
  change K≤⌊(K:ℝ)*f (productOf z)⌋₊+1 ∧ ⌊(K:ℝ)*f (productOf z)⌋₊≤2*K ∧ _
  refine ⟨?_,?_,pos⟩
  · have j : (K:ℝ)<(⌊(K:ℝ)*f (productOf z)⌋₊:ℝ)+2 := by nlinarith only [lo,bounded,fu]
    have hh : K<⌊(K:ℝ)*f (productOf z)⌋₊+2 := by exact_mod_cast j
    omega
  · exact_mod_cast (show (⌊(K:ℝ)*f (productOf z)⌋₊:ℝ)≤2*(K:ℝ) by linarith only [fl,hi])

private theorem cell {z y : Pair} {K H : ℕ} {f : ℕ→ℝ} (hp : 0<H) (kp : 0<K)
    (sc : K*H=X) (prec : K≤2^683) (ze : z∈eligible) (ye : y∈eligible)
    (zf : f (productOf z)≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤f (productOf z)+1/(2:ℝ)^683)
    (yf : f (productOf y)≤(y.2:ℝ)/y.1 ∧ (y.2:ℝ)/y.1≤f (productOf y)+1/(2:ℝ)^683)
    (ri : row H z=row H y) (cj : col K f z=col K f y) :
    z.1<y.1+3*H ∧ z.2<y.2+4*H := by
  obtain ⟨pl,pq,qu,_,_⟩ := coordinates ze
  obtain ⟨ul,uv,vu,_,_⟩ := coordinates ye
  have xp : 0<X := by decide +kernel
  have dc : 0<2*X*H := by positivity
  have nc : productOf z<productOf y+2*X*H := by
    dsimp only [row] at ri
    have a := Nat.mod_add_div (productOf z) (2*X*H)
    have b := Nat.mod_add_div (productOf y) (2*X*H)
    rw [ri] at a
    have am := Nat.mod_lt (productOf z) dc
    omega
  have k0 : (0:ℝ)≤K := by positivity
  have err : (K:ℝ)*(1/(2:ℝ)^683)≤1 := by
    simpa only [mul_one_div,div_le_one (by positivity : (0:ℝ)<2^683)] using (show (K:ℝ)≤2^683 by exact_mod_cast prec)
  have close {a b : Pair} (ae : a∈eligible) (be : b∈eligible)
      (af : f (productOf a)≤(a.2:ℝ)/a.1 ∧ (a.2:ℝ)/a.1≤f (productOf a)+1/(2:ℝ)^683)
      (bf : f (productOf b)≤(b.2:ℝ)/b.1 ∧ (b.2:ℝ)/b.1≤f (productOf b)+1/(2:ℝ)^683)
      (same : col K f a=col K f b) : (K:ℝ)*((a.2:ℝ)/a.1) - K*((b.2:ℝ)/b.1)<2 := by
    have au := Nat.lt_floor_add_one ((K:ℝ)*f (productOf a))
    change _<(col K f a:ℝ)+1 at au
    rw [same] at au
    have bl : (col K f b:ℝ)≤(K:ℝ)*f (productOf b) := Nat.floor_le (cols prec be bf).2.2
    have up := mul_le_mul_of_nonneg_left af.2 k0
    have lo := mul_le_mul_of_nonneg_left bf.1 k0
    nlinarith only [au,bl,up,lo,err]
  have pp : (0:ℝ)<z.1 := by exact_mod_cast xp.trans_le pl
  have uu : (0:ℝ)<y.1 := by exact_mod_cast xp.trans_le ul
  have nc' : (z.1:ℝ)*z.2-(y.1:ℝ)*y.2<2*(X:ℝ)*H := by
    have n : (z.1:ℝ)*z.2<(y.1:ℝ)*y.2+2*(X:ℝ)*H := by exact_mod_cast nc
    linarith only [n]
  have out := geometric (by exact_mod_cast xp : (0:ℝ)<X) (by exact_mod_cast kp : (0:ℝ)<K)
    (by exact_mod_cast hp : (0:ℝ)<H) (by exact_mod_cast sc)
    (by exact_mod_cast pl : (X:ℝ)≤z.1) (by exact_mod_cast pq : (z.1:ℝ)≤z.2)
    (by exact_mod_cast qu : (z.2:ℝ)<2*X) (by exact_mod_cast ul : (X:ℝ)≤y.1)
    (by exact_mod_cast uv : (y.1:ℝ)≤y.2) (by exact_mod_cast vu : (y.2:ℝ)<2*X)
    (div_mul_cancel₀ (z.2:ℝ) pp.ne') (div_mul_cancel₀ (y.2:ℝ) uu.ne') nc'
    (close ze ye zf yf cj) (close ye ze yf zf cj.symm)
  exact ⟨by exact_mod_cast out.1,by exact_mod_cast out.2⟩

private theorem fibers {α β : Type*} [DecidableEq β] (I : Finset β) (f : α→β)
    (U : Finset α) (into : ∀ z∈U, f z∈I) {C : ℕ}
    (cap : ∀ i∈I, (U.filter fun z => f z=i).card≤C) : U.card≤I.card*C := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=I) into]
  exact (sum_le_sum cap).trans_eq (by simp)

private def rank (inc : Bool) (K i j : ℕ) := if inc then i+j+1-2*K else i+K-j
private theorem rank_bound {K i j : ℕ} (a : K ≤ i) (b : i<2*K) (c : K≤j+1) (d : j≤2*K)
    (inc : Bool) : rank inc K i j<2*K+1 := by cases inc <;> simp only [rank,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem rank_fiber {inc : Bool} {K i j u v : ℕ} (a : K ≤ i) (c : K≤j+1) (d : j≤2*K)
    (a' : K ≤ u) (c' : K≤v+1) (d' : v≤2*K) (iu : i ≤ u)
    (trend : if inc then j≤v else v≤j) (same : rank inc K i j=rank inc K u v) : i=u ∧ j=v := by
  cases inc <;> simp only [rank,Bool.false_eq_true,if_false,if_true] at * <;> omega

/-- Number of successes on a single monotone domain and a fixed odd suffix. -/
theorem single_lane {M H C K w : ℕ} (cap : RectangleCap M H C) (wm : w<M) (wo : Odd w)
    (hp : 0<H) (kp : 0<K) (sc : K*H=X) (prec : K≤2^683)
    (f : ℕ→ℝ) (S : Set ℕ) (turn : MonotoneOn f S ∨ AntitoneOn f S)
    (U : Finset Pair) (data : ∀ z∈U, z∈eligible ∧ productOf z%M=w ∧ productOf z∈S ∧
      f (productOf z)≤(z.2:ℝ)/z.1 ∧ (z.2:ℝ)/z.1≤f (productOf z)+1/(2:ℝ)^683) :
    U.card≤(2*K+1)*C := by
  classical
  let inc := decide (MonotoneOn f S)
  let code (z : Pair) := rank inc K (row H z) (col K f z)
  have into (z : Pair) (hz : z∈U) : code z∈range (2*K+1) := by
    obtain ⟨ze,_,_,fit⟩ := data z hz
    have ri := rows hp sc ze
    have cj := cols prec ze fit
    exact mem_range.mpr (rank_bound ri.1 ri.2 cj.1 cj.2.1 inc)
  have eqs {z y : Pair} (zu : z∈U) (yu : y∈U) (order : productOf z≤productOf y) (ec : code z=code y) :
      row H z=row H y ∧ col K f z=col K f y := by
    obtain ⟨ze,_,zs,zf⟩ := data z zu
    obtain ⟨ye,_,ys,yf⟩ := data y yu
    have zr := rows hp sc ze
    have yr := rows hp sc ye
    have zc := cols prec ze zf
    have yc := cols prec ye yf
    apply rank_fiber zr.1 zc.1 zc.2.1 yr.1 yc.1 yc.2.1 (Nat.div_le_div_right order) _ ec
    by_cases increasing : MonotoneOn f S
    · simp only [inc,decide_eq_true increasing,if_true]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (increasing zs ys order) (by positivity))
    · simp only [inc,decide_eq_false increasing,Bool.false_eq_true,if_false]
      exact Nat.floor_mono (mul_le_mul_of_nonneg_left (turn.resolve_left increasing zs ys order) (by positivity))
  have close {z y : Pair} (zu : z∈U) (yu : y∈U) (ec : code z=code y) :
      z.1<y.1+3*H ∧ z.2<y.2+4*H := by
    have both : row H z=row H y ∧ col K f z=col K f y := by
      rcases le_total (productOf z) (productOf y) with le|le
      · exact eqs zu yu le ec
      · have ee := eqs yu zu le ec.symm
        exact ⟨ee.1.symm,ee.2.symm⟩
    exact cell hp kp sc prec (data _ zu).1 (data _ yu).1 (data _ zu).2.2.2 (data _ yu).2.2.2 both.1 both.2
  have byCode (j : ℕ) (_ : j∈range (2*K+1)) : (U.filter fun z => code z=j).card≤C := by
    let V := U.filter fun z => code z=j
    by_cases ex : V.Nonempty
    · obtain ⟨a,am,least⟩ := V.exists_min_image Prod.fst ex
      obtain ⟨b,bm,least'⟩ := V.exists_min_image Prod.snd ex
      apply cap w wm wo a.1 b.2 V
      intro z hz
      obtain ⟨zu,zj⟩ := mem_filter.mp hz
      obtain ⟨au,aj⟩ := mem_filter.mp am
      obtain ⟨bu,bj⟩ := mem_filter.mp bm
      exact ⟨least _ hz,(close zu au (zj.trans aj.symm)).1,least' _ hz,
        (close zu bu (zj.trans bj.symm)).2,(data z zu).2.1⟩
    · change V.card≤C
      simp [not_nonempty_iff_eq_empty.mp ex]
  simpa using fibers (range (2*K+1)) code U into byCode

/-- Across all odd suffixes, with independent functions and monotonicity directions. -/
theorem mixed_count {e H C K : ℕ} (cap : RectangleCap (2^(e+1)) H C)
    (hp : 0<H) (kp : 0<K) (sc : K*H=X) (prec : K≤2^683)
    (f : ℕ→ℕ→ℝ) (S : ℕ→Set ℕ) (turn : ∀ w, MonotoneOn (f w) (S w) ∨ AntitoneOn (f w) (S w))
    (U : Finset Pair) (data : ∀ z∈U, z∈eligible ∧ productOf z∈S (productOf z%2^(e+1)) ∧ Fits f (e+1) z) :
    U.card≤2^e*((2*K+1)*C) := by
  classical
  let index (z : Pair) := (productOf z%2^(e+1))/2
  have rlt (z : Pair) : productOf z%2^(e+1)<2^e*2 :=
    (Nat.mod_lt _ (by positivity : 0<2^(e+1))).trans_eq (pow_succ 2 e)
  have into (z : Pair) (_ : z∈U) : index z∈range (2^e) :=
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (rlt z))
  have each (j : ℕ) (hj : j∈range (2^e)) : (U.filter fun z => index z=j).card≤(2*K+1)*C := by
    let w := 2*j+1
    have jbound := mem_range.mp hj
    have wm : w<2^(e+1) := by dsimp only [w]; rw [pow_succ]; omega
    apply single_lane cap wm ⟨j,rfl⟩ hp kp sc prec (f w) (S w) (turn w)
    intro z hz
    obtain ⟨zu,zj⟩ := mem_filter.mp hz
    obtain ⟨ze,zs,zf⟩ := data z zu
    have odd : productOf z%2=1 := Nat.odd_iff.mp (coordinates ze).2.2.2.2
    have two : 2∣2^(e+1) := dvd_pow_self 2 (by omega)
    have rr := (Nat.mod_mod_of_dvd (productOf z) two).trans odd
    have eq : productOf z%2^(e+1)=w := by dsimp only [w,index] at *; omega
    rw [eq] at zs
    change f (productOf z%2^(e+1)) (productOf z)≤_ ∧ _≤f (productOf z%2^(e+1)) (productOf z)+_ at zf
    rw [eq] at zf
    exact ⟨ze,eq,zs,zf⟩
  simpa using fibers _ index U into each

open scoped Polynomial
/-- A translated-box count controls a rational predictor of the exact product. -/
theorem rational_bound {e H C K d : ℕ} (cap : RectangleCap (2^(e+1)) H C)
    (hp : 0<H) (kp : 0<K) (sc : K*H=X) (prec : K≤2^683)
    (A B : ℕ→ℝ[X]) (degrees : ∀ w, (A w).natDegree≤d ∧ (B w).natDegree≤d) :
    (rationalHits (e+1) A B).card≤(6*d+1)*(2^e*((2*K+1)*C)) := by
  classical
  let E := rationalHits (e+1) A B
  let f (w n : ℕ) := ratio (A w) (B w) n
  let dom (i w : ℕ) := piece (A w) (B w) i
  let T (i : ℕ) := E.filter fun z => productOf z∈dom i (productOf z%2^(e+1))
  let I := range (6*d+1)
  have cover : E⊆I.biUnion T := by
    intro z hz
    have ok := (mem_filter.mp hz).2.1
    let n := productOf z
    let w := n%2^(e+1)
    obtain ⟨i,inside,selected⟩ := covers (A w) (B w) n ok
    have idx := (mem_range.mp inside).trans_le (budget_le (degrees w).1 (degrees w).2)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr idx,mem_filter.mpr ⟨hz,selected⟩⟩
  have each (i : ℕ) : (T i).card≤2^e*((2*K+1)*C) := by
    apply mixed_count cap hp kp sc prec f (dom i) (fun w => ratio_on (A w) (B w) i)
    intro z hz
    obtain ⟨mem,zs⟩ := mem_filter.mp hz
    obtain ⟨ze,_,zf⟩ := mem_filter.mp mem
    exact ⟨ze,zs,zf⟩
  simpa only [I,card_range,E] using (card_le_card cover).trans (card_biUnion_le_card_mul I T _ (fun i _ => each i))

/-- Reading additional suffix bits can reproduce any shorter-suffix table. -/
theorem padding {e E : ℕ} (read : e≤E) (A B : ℕ→ℝ[X]) :
    rationalHits e A B = rationalHits E (fun w => A (w%2^e)) (fun w => B (w%2^e)) := by
  classical
  ext z
  simp only [rationalHits,mem_filter,Fits,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 read)]

/-- Apply the generic rectangle bound using an exact power-of-two comparison. -/
theorem fraction {e used H C K d bits : ℕ} (read : used≤e+1)
    (cap : RectangleCap (2^(e+1)) H C) (hp : 0<H) (kp : 0<K)
    (sc : K*H=X) (prec : K≤2^683) (A B : ℕ→ℝ[X])
    (degrees : ∀ w, (A w).natDegree≤d ∧ (B w).natDegree≤d)
    (budget : 21000000*2^bits*((6*d+1)*(2^e*((2*K+1)*C)))≤2^2046) :
    2^bits*(rationalHits used A B).card<eligible.card := by
  rw [padding read A B]
  have count := rational_bound cap hp kp sc prec (fun w => A (w%2^used))
    (fun w => B (w%2^used)) (fun w => degrees (w%2^used))
  have upper := (Nat.mul_le_mul_left (21000000*2^bits) count).trans budget
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  simpa only [Nat.mul_assoc] using upper.trans_lt ChebyshevPrimeSample.eligible_count

/-- Explicit exponent at e=512 under the rectangle cap supplied by the low-digit theorem. -/
theorem at_512 {e : ℕ} (read : e≤512) (cap : RectangleCap (2^512) (2^380) (3*2^255))
    (A B : ℕ→ℝ[X]) (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^579*(rationalHits e A B).card<eligible.card :=
  fraction (e:=511) (K:=2^643) read cap (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) A B degrees (by decide +kernel)

theorem at_1024 {e : ℕ} (read : e≤1024) (cap : RectangleCap (2^1024) (2^764) (3*2^511))
    (A B : ℕ→ℝ[X]) (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^195*(rationalHits e A B).card<eligible.card :=
  fraction (e:=1023) (K:=2^259) read cap (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) A B degrees (by decide +kernel)

theorem at_1280 {e : ℕ} (read : e≤1280) (cap : RectangleCap (2^1280) (2^956) (3*2^639))
    (A B : ℕ→ℝ[X]) (degrees : ∀ w, (A w).natDegree≤2^28 ∧ (B w).natDegree≤2^28) :
    2^3*(rationalHits e A B).card<eligible.card :=
  fraction (e:=1279) (K:=2^67) read cap (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) A B degrees (by decide +kernel)

end PrimeFactors.QuotientStripSuffixCurve
