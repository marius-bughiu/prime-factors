import PrimeFactors.QuotientStripPeakCoverage
import PrimeFactors.QuotientStripRatioBins
import PrimeFactors.QuotientStripRationalTrace

/-!
# Ratio length reached by bins around reduced rational centers

For each reduced fraction `u/b` strictly between zero and one, use an interval
centered at `1+u/b` and weights `(b+u,b)`. Distinct centers with `b≤B` are
separated by at least `1/B²`. Their bins therefore have additive lengths at
sufficiently small radius. All choices are independent of the product.
-/

namespace PrimeFactors.QuotientStripEarlyCoverage
open MeasureTheory Finset QuotientStripRatioBins QuotientStripTraceWitnesses
private theorem centers_iff {z : Pair} {B : ℕ} : z∈centers B ↔
    0<z.1 ∧ z.1≤z.2 ∧ z.2≤B ∧ z.1.Coprime z.2 := by
  simp only [centers,CircleMarkRationalFrequency.primitive,CircleMarkRationalFrequency.rectangle,
    mem_filter,mem_product,mem_Icc]
  omega

/-- Proper reduced fractions leave room on both sides inside `[1,2]`. -/
noncomputable def rows (B : ℕ) : Finset Pair := (centers B).erase (1,1)
noncomputable def center (z : Pair) : ℝ := 1+(z.1:ℝ)/z.2
noncomputable def left (r : ℝ) (z : Pair) : ℝ := center z-r
noncomputable def right (r : ℝ) (z : Pair) : ℝ := center z+r

theorem row_spec {B : ℕ} {z : Pair} (inc : z∈rows B) :
    0<z.1 ∧ z.1<z.2 ∧ z.2≤B ∧ z.1.Coprime z.2 := by
  obtain ⟨other,zm⟩ := mem_erase.mp inc
  obtain ⟨up,ud,cap,co⟩ := centers_iff.mp zm
  refine ⟨up,lt_of_le_of_ne ud ?_,cap,co⟩
  intro eqn
  have same := QuotientStripTwoHits.same_pair (B:=(1,1)) co (by decide) up (by simpa using eqn)
  exact other same

theorem mem_rows {B : ℕ} {z : Pair} : z∈rows B ↔
    0<z.1 ∧ z.1<z.2 ∧ z.2≤B ∧ z.1.Coprime z.2 := by
  refine ⟨row_spec,?_⟩
  rintro ⟨up,ud,cap,co⟩
  apply mem_erase.mpr
  refine ⟨?_,centers_iff.mpr ⟨up,ud.le,cap,co⟩⟩
  rintro rfl
  exact (Nat.lt_irrefl 1) ud

/-- The number of centers is of order `B²`. Reflection gives the upper bound
without losing a factor of two near the visit cap. -/
theorem population {B : ℕ} (bp : 0<B) :
    B^2<4*((rows B).card+1) ∧ 2*(rows B).card≤B^2 := by
  classical
  let S := rows B
  have old := total bp
  have ep : (1,1)∈centers B := centers_iff.mpr ⟨by decide,by decide,bp,by decide⟩
  have erased : S.card+1=(centers B).card := card_erase_add_one ep
  refine ⟨by simpa only [←erased] using old,?_⟩
  let R := S.image Prod.swap
  let D := CircleMarkRationalFrequency.rectangle B B
  have subset : S∪R⊆D := by
    have bound {z : Pair} (mem : z∈S) : z∈D ∧ z.swap∈D := by
      obtain ⟨up,ud,cap,_⟩ := row_spec mem
      simp only [D,CircleMarkRationalFrequency.rectangle,mem_product,mem_Icc]
      exact ⟨⟨⟨up,ud.le.trans cap⟩,⟨up.trans ud,cap⟩⟩,⟨⟨up.trans ud,cap⟩,⟨up,ud.le.trans cap⟩⟩⟩
    intro z zm
    rcases mem_union.mp zm with h|h
    · exact (bound h).1
    · obtain ⟨x,xm,rfl⟩ := mem_image.mp h
      exact (bound xm).2
  have dis : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro z zm overlap
    obtain ⟨x,xm,rfl⟩ := mem_image.mp overlap
    have gt := (row_spec zm).2.1
    exact (not_lt_of_ge (row_spec xm).2.1.le) gt
  have cap := card_le_card subset
  rw [card_union_of_disjoint dis,show R.card=S.card from card_image_of_injective _ Prod.swap_injective] at cap
  simp only [D,CircleMarkRationalFrequency.rectangle,card_product,Nat.card_Icc] at cap
  change 2*S.card≤B^2
  simpa [two_mul,pow_two] using cap

private theorem center_spec {B : ℕ} {z : Pair} (inc : z∈rows B) :
    (center z)*(z.2:ℝ)=(z.2+z.1:ℕ) := by
  have pos := (row_spec inc).1.trans (row_spec inc).2.1
  have den : (z.2:ℝ)≠0 := by exact_mod_cast pos.ne'
  simp [center,add_mul,den]

/-- The closed intervals lie inside the ratio range, even at the smallest
and largest proper fractions. -/
theorem valid {B : ℕ} {r : ℝ} (rn : 0≤r) (thin : 2*r*(B:ℝ)^2<1) {z : Pair} (inc : z∈rows B) :
    1≤left r z ∧ left r z≤right r z ∧ right r z≤2 := by
  obtain ⟨up,ud,cap,_⟩ := row_spec inc
  have dp : (0:ℝ)<z.2 := by exact_mod_cast up.trans ud
  have one : (1:ℝ)≤B := by exact_mod_cast (up.trans_le (ud.le.trans cap))
  have cb : (z.2:ℝ)≤B := by exact_mod_cast cap
  have b2 : (z.2:ℝ)≤2*(B:ℝ)^2 := by nlinarith only [cb,one,mul_nonneg (show (0:ℝ)≤B by positivity) (sub_nonneg.mpr one)]
  have tiny : r*(z.2:ℝ)≤1 := by nlinarith only [mul_le_mul_of_nonneg_left b2 rn,thin]
  have zlo : (1:ℝ)≤z.1 := by exact_mod_cast up
  have zhi : (z.1:ℝ)+1≤z.2 := by exact_mod_cast ud
  have low : r≤(z.1:ℝ)/z.2 := (le_div_iff₀ dp).mpr (tiny.trans zlo)
  have high : (z.1:ℝ)/z.2≤1-r := (div_le_iff₀ dp).mpr (by nlinarith only [zhi,tiny])
  unfold left right center
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Uniformly sub-Farey widths produce pairwise disjoint closed bins. -/
theorem disjoint {B : ℕ} {r : ℝ} (rn : 0≤r) (thin : 2*r*(B:ℝ)^2<1) :
    Set.PairwiseDisjoint (↑(rows B)) (fun z => Set.Icc (left r z) (right r z)) := by
  intro x xm y ym different
  apply Set.disjoint_left.mpr
  intro t hx hy
  obtain ⟨xp,xd,xcap,xc⟩ := row_spec xm
  obtain ⟨yp,yd,ycap,yc⟩ := row_spec ym
  have xdp : (0:ℝ)<x.2 := by exact_mod_cast xp.trans xd
  have ydp : (0:ℝ)<y.2 := by exact_mod_cast yp.trans yd
  have den : (x.2:ℝ)*y.2≤(B:ℝ)^2 := by
    exact_mod_cast (show x.2*y.2≤B^2 by simpa [pow_two] using Nat.mul_le_mul xcap ycap)
  have close : |center x-center y|≤2*r := by
    obtain ⟨l,h⟩ := hx; obtain ⟨l',h'⟩ := hy
    change center x-r≤t at l; change t≤center x+r at h
    change center y-r≤t at l'; change t≤center y+r at h'
    rw [abs_le]; constructor <;> linarith
  have id : (center x-center y)*((x.2:ℝ)*y.2)=(x.1:ℝ)*y.2-y.1*x.2 := by
    dsimp only [center]; field_simp; ring
  have bound := (mul_le_mul close den (by positivity) (by positivity)).trans_lt thin
  rw [←abs_of_nonneg (show 0≤(x.2:ℝ)*y.2 by positivity),←abs_mul,id] at bound
  obtain ⟨neg,pos⟩ := abs_lt.mp bound
  have lo : x.1*y.2<y.1*x.2+1 := by exact_mod_cast (show (x.1:ℝ)*y.2<y.1*x.2+1 by linarith only [pos])
  have hi : y.1*x.2<x.1*y.2+1 := by exact_mod_cast (show (y.1:ℝ)*x.2<x.1*y.2+1 by linarith only [neg])
  exact different (QuotientStripTwoHits.same_pair xc yc xp (by rw [Nat.mul_comm x.2]; omega))

/-- The union length is exactly the number of bins times their common width. -/
theorem length {B : ℕ} {r : ℝ} (rn : 0≤r) (thin : 2*r*(B:ℝ)^2<1) :
    volume.real (QuotientStripPeakCoverage.region (rows B) (left r) (right r))=
      ((rows B).card:ℝ)*(2*r) := by
  unfold QuotientStripPeakCoverage.region
  rw [measureReal_biUnion_finset (disjoint rn thin) (fun _ _ => measurableSet_Icc) (fun _ _ => by simp [Real.volume_Icc])]
  have one (z : Pair) (inc : z∈rows B) : volume.real (Set.Icc (left r z) (right r z))=2*r := by
    rw [Real.volume_real_Icc_of_le (valid rn thin inc).2.1]; unfold left right; ring
  simp only [sum_congr rfl one,sum_const,nsmul_eq_mul]

/-- The explicit weights of every interval are reduced. Their centered trace
curvature controls its live integer label charge. -/
theorem row_budget {B : ℕ} {K r : ℝ} (kp : 0<K) (rn : 0≤r) (thin : 2*r*(B:ℝ)^2<1)
    {z : Pair} (inc : z∈rows B) : (z.2+z.1).Coprime z.2 ∧
    ((liveLabels K (left r z) (right r z) (z.2+z.1) z.2).card:ℝ)+1≤K*(B:ℝ)*r^2/4+2 := by
  obtain ⟨up,ud,cap,co⟩ := row_spec inc
  have bp := up.trans ud
  have dp : 0<(z.2:ℝ) := by exact_mod_cast bp
  have num := center_spec inc
  have exactCenter : ((z.2+z.1:ℕ):ℝ)/z.2=center z := (div_eq_iff dp.ne').mpr num.symm
  obtain ⟨one,order,_⟩ := valid rn thin inc
  have localBudget := QuotientStripRationalTrace.peak_radius (a:=z.2+z.1) (b:=z.2) (r:=r) kp one order bp
    (by unfold left; nlinarith only [num,mul_nonneg rn dp.le])
    (by unfold right; nlinarith only [num,mul_nonneg rn dp.le])
    (by rw [exactCenter]; unfold left; linarith)
    (by rw [exactCenter]; unfold right; linarith)
  refine ⟨by simpa [Nat.coprime_add_self_left] using co,localBudget.trans ?_⟩
  have cb : (z.2:ℝ)≤B := by exact_mod_cast cap
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cb kp.le) (sq_nonneg r)]

/-- In the regime where the intervals are separated, the family reaches the
same powers of the visit count and peak charge as the upper bound. Its squared
radius is `2C/(KB)`. Here `V` is the actual number of visits and `C` is an upper
budget on each visited row. -/
theorem matching {B : ℕ} {K C : ℝ} (big : 3≤B) (kp : 0<K) (cp : 4≤C)
    (thin : 2*Real.sqrt (2*C/(K*B))*(B:ℝ)^2<1) :
    let r := Real.sqrt (2*C/(K*B))
    let V : ℝ := (rows B).card
    let α := volume.real (QuotientStripPeakCoverage.region (rows B) (left r) (right r))
    (∀ z∈rows B, ((liveLabels K (left r z) (right r z) (z.2+z.1) z.2).card:ℝ)+1≤C) ∧
      8*V^3*C^2≤K^2*α^4 := by
  let r := Real.sqrt (2*C/(K*B))
  let V : ℝ := (rows B).card
  have bn : 0<B := by omega
  have bp : 0<(B:ℝ) := by exact_mod_cast bn
  have cpos : 0<C := by linarith
  have rn : 0≤r := Real.sqrt_nonneg _
  have rs : K*(B:ℝ)*r^2=2*C := by
    change K*(B:ℝ)*(Real.sqrt (2*C/(K*B)))^2=2*C
    rw [Real.sq_sqrt (by positivity)]; field_simp
  dsimp only
  constructor
  · intro z inc
    exact (row_budget kp rn thin inc).2.trans (by linarith only [rs,cp])
  · have many := (population bn).1
    have bigsq := Nat.pow_le_pow_left big 2
    have pop : (B:ℝ)^2≤8*V := by dsimp only [V]; exact_mod_cast (show B^2≤8*(rows B).card by omega)
    rw [length rn thin]
    change 8*V^3*C^2≤K^2*(V*(2*r))^4
    apply le_of_mul_le_mul_left (a:=(B:ℝ)^2) _ (by positivity)
    have step := mul_le_mul_of_nonneg_right pop (by dsimp only [V]; positivity : 0≤8*V^3*C^2)
    calc (B:ℝ)^2*(8*V^3*C^2) ≤ 8*V*(8*V^3*C^2) := step
         _ = (B:ℝ)^2*(K^2*(V*(2*r))^4) := by
           linear_combination -16*V^4*congrArg (fun x : ℝ => x^2) rs

attribute [local irreducible] rows

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 4096 in
/-- A single product-independent family works at every `0<K≤2^1024`, hence
for every 2048-bit positive product. With at most `2^128` visits and at most
`2^128−1` live labels per row it covers more than `2⁻³⁵²` of `[1,2]`. -/
theorem full_width :
    let B : ℕ := 11*2^61
    let r : ℝ := 3/2^481
    (rows B).card≤2^128 ∧
    (∀ z∈rows B, 1≤left r z ∧ left r z≤right r z ∧ right r z≤2) ∧
    1/(2:ℝ)^352<volume.real (QuotientStripPeakCoverage.region (rows B) (left r) (right r)) ∧
    ∀ (K : ℝ), 0<K → K≤2^1024 → ∀ z∈rows B,
      (z.2+z.1).Coprime z.2 ∧ (liveLabels K (left r z) (right r z) (z.2+z.1) z.2).card+1≤2^128 := by
  let B : ℕ := 11*2^61
  let r : ℝ := 3/2^481
  have bn : 0<B := by dsimp [B]; positivity
  have rn : 0≤r := by dsimp [r]; positivity
  have thin : 2*r*(B:ℝ)^2<1 := by norm_num [B,r]
  obtain ⟨many,few⟩ := population bn
  have max : (rows B).card≤2^128 := by dsimp only [B] at few ⊢; omega
  refine ⟨max,fun z inc => valid (B:=B) (z:=z) rn thin inc,?_,?_⟩
  · rw [length rn thin]
    have enough : 4*(3*2^125+1)≤B^2 := by decide +kernel
    have lower : 3*2^125≤(rows B).card := by omega
    have lowerReal : ((3*2^125:ℕ):ℝ)≤(rows B).card := by exact_mod_cast lower
    calc 1/(2:ℝ)^352 < ((3*2^125:ℕ):ℝ)*(2*r) := by norm_num [r]
         _ ≤ _ := mul_le_mul_of_nonneg_right lowerReal (by positivity)
  · intro K kp top z inc
    obtain ⟨co,budget⟩ := row_budget (B:=B) (z:=z) kp rn thin inc
    have bound : K*(B:ℝ)*r^2/4+2≤(2:ℝ)^128 := by
      calc _ ≤ (2:ℝ)^1024*(B:ℝ)*r^2/4+2 := by gcongr
           _ ≤ _ := by norm_num [B,r]
    refine ⟨co,?_⟩
    change (liveLabels K (left r z) (right r z) (z.2+z.1) z.2).card+1≤2^128
    exact_mod_cast budget.trans bound

set_option exponentiation.threshold 4096 in
/-- The fixed family's covered length lies in a bracket with upper endpoint
exactly twice the lower. Both follow from counting its disjoint equal-width
bins. The upper bound also improves the bound from the visit cap alone. -/
theorem fixed_length :
    let B : ℕ := 11*2^61
    let r : ℝ := 3/2^481
    let α := volume.real (QuotientStripPeakCoverage.region (rows B) (left r) (right r))
    363/(2:ℝ)^360≤α ∧ α≤363/(2:ℝ)^359 ∧ α≤6/(2:ℝ)^353 ∧ 6/(2:ℝ)^353<1/(2:ℝ)^350 := by
  let B : ℕ := 11*2^61
  let r : ℝ := 3/2^481
  have bp : 0<B := by dsimp [B]; positivity
  obtain ⟨small,big⟩ := population bp
  have sq : B^2=4*(121*2^120) := by decide +kernel
  rw [sq] at small big
  have low : 121*2^120≤(rows B).card := by omega
  have high : (rows B).card≤121*2^121 := by omega
  have lowR : ((121*2^120:ℕ):ℝ)≤(rows B).card := by exact_mod_cast low
  have highR : ((rows B).card:ℝ)≤((121*2^121:ℕ):ℝ) := by exact_mod_cast high
  have rn : 0≤r := by dsimp [r]; positivity
  have thin : 2*r*(B:ℝ)^2<1 := by norm_num [B,r]
  dsimp only
  rw [length rn thin]
  have bottom := mul_le_mul_of_nonneg_right lowR (by positivity : 0≤2*r)
  have top := mul_le_mul_of_nonneg_right highR (by positivity : 0≤2*r)
  rw [show ((121*2^120:ℕ):ℝ)*(2*r)=363/(2:ℝ)^360 by norm_num [r]] at bottom
  rw [show ((121*2^121:ℕ):ℝ)*(2*r)=363/(2:ℝ)^359 by norm_num [r]] at top
  exact ⟨bottom,top,top.trans (by norm_num),by norm_num⟩

end PrimeFactors.QuotientStripEarlyCoverage
