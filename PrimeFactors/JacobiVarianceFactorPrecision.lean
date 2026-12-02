import PrimeFactors.JacobiPrefixVariance

/-! # How much precision in the centered Jacobi-prefix variance identifies the factors?

The full-period variance is defined from the public product. Its evaluation is
a separate input. At coarse precision a balanced product predicts the reading
exactly. A much finer absolute error suffices to round the integer midpoint. -/

namespace PrimeFactors.JacobiVarianceFactorPrecision
open Finset JacobiPrefixFourierBudget

noncomputable def reading (n : ℕ) [NeZero n] : ℝ :=
  let S:=ordinary n
  let mean:=(n:ℂ)⁻¹*∑x,S x
  (∑x,‖S x-mean‖^2)/(n:ℝ)

private noncomputable def model (p q : ℕ) : ℝ :=
  (((p:ℝ)^2-1)*((q:ℝ)^2-1))/(12*((p:ℝ)*q))

theorem equals_model {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) : reading (p*q)=model p q := by
  have v:=JacobiPrefixVariance.variance ne op oq
  dsimp only at v
  have pp : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have qq : (0:ℝ)<q := by exact_mod_cast hq.out.pos
  rw [reading,model,eq_div_iff (by positivity : (12:ℝ)*((p:ℝ)*q)≠0)]
  rw [←v]
  push_cast
  field_simp [pp.ne',qq.ne']
  ring

/-- Only this normalized fractional part varies with the imbalance of the two primes. -/
theorem residual {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) :
    2*((p:ℝ)*q)-4-24*reading (p*q)=2*(((q:ℝ)-p)^2-1)/((p:ℝ)*q) := by
  rw [equals_model ne op oq,model]
  have pp : (p:ℝ)≠0 := by exact_mod_cast hp.out.ne_zero
  have qq : (q:ℝ)≠0 := by exact_mod_cast hq.out.ne_zero
  field_simp
  ring

private theorem limits {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (balance : q<2*p) :
    0<2*((p:ℝ)*q)-4-24*reading (p*q) ∧ 2*((p:ℝ)*q)-4-24*reading (p*q)<1 := by
  rw [residual ord.ne (by rintro rfl; exact (by decide : ¬Odd 2) op)
    (by rintro rfl; exact (by decide : ¬Odd 2) oq)]
  have po:=Nat.odd_iff.mp op
  have qo:=Nat.odd_iff.mp oq
  have gap : (p:ℝ)+2≤q := by exact_mod_cast (show p+2≤q by omega)
  have PP : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have QQ : (0:ℝ)<q := by exact_mod_cast hq.out.pos
  have close : (q:ℝ)<2*p := by exact_mod_cast balance
  constructor
  · apply div_pos _ (mul_pos PP QQ)
    nlinarith only [gap,sq_nonneg ((q:ℝ)-p-1)]
  · rw [div_lt_one (mul_pos PP QQ)]
    nlinarith only [mul_pos (sub_pos.mpr close) (show (0:ℝ)<2*q-p by linarith)]

/-- Truncating 24 times the variance always gives a known integer on the balanced band. -/
theorem coarse {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (balance : q<2*p) :
    ⌊24*reading (p*q)⌋=2*((p*q:ℕ):ℤ)-5 := by
  obtain ⟨pos,less⟩:=limits ord op oq balance
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

/-- The extra half-unit cut tests how large the factor gap is relative to the product. -/
theorem next_cut {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (balance : q<2*p) :
    ⌊48*reading (p*q)⌋=
      if 4*(((q:ℤ)-p)^2-1)≤(p:ℤ)*q then 4*((p*q:ℕ):ℤ)-9 else 4*((p*q:ℕ):ℤ)-10 := by
  obtain ⟨low,high⟩:=limits ord op oq balance
  have eq:=residual ord.ne (by rintro rfl; exact (by decide : ¬Odd 2) op)
    (by rintro rfl; exact (by decide : ¬Odd 2) oq)
  have pos : (0:ℝ)<(p:ℝ)*q := by exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  have gate : 2*((p:ℝ)*q)-4-24*reading (p*q)≤1/2 ↔
      4*(((q:ℤ)-p)^2-1)≤(p:ℤ)*q := by
    rw [eq,div_le_iff₀ pos]
    have diff : (2:ℝ)*((q-p:ℝ)^2-1)≤1/2*(p*q) ↔ 4*((q-p:ℝ)^2-1)≤(p:ℝ)*q := by constructor <;> intro H <;> linarith
    rw [diff]
    exact_mod_cast Iff.rfl
  split_ifs with hit
  · have yes:=gate.mpr hit
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  · have no:=lt_of_not_ge (mt gate.mp hit)
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith

/-- Recover the integer midpoint by a square root and nearest-integer rounding. -/
noncomputable def midpoint (n : ℕ) (v : ℝ) : ℕ :=
  ⌊Real.sqrt (((n:ℝ)+1)^2/4-3*n*v)+1/2⌋₊

theorem rounded {p q m : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (sum : p+q=2*m)
    {W v : ℝ} (width : (q:ℝ)≤W) (order : p≤q) (precision : 4*W*|v-reading (p*q)|≤1) :
    midpoint (p*q) v=m := by
  let N:ℝ:=(p:ℝ)*q
  have pp : (0:ℝ)<p:=by exact_mod_cast hp.out.pos
  have qq : (0:ℝ)<q:=by exact_mod_cast hq.out.pos
  have pos : 0<N := mul_pos pp qq
  have sm : (p:ℝ)+q=2*m := by exact_mod_cast sum
  have pm : (p:ℝ)≤m:=by exact_mod_cast (show p≤m by omega)
  have mm : (1:ℝ)<m:=by exact_mod_cast (show 1<m by have := hp.out.one_lt; omega)
  have spec : (N+1)^2/4-3*N*reading (p*q)=(m:ℝ)^2 := by
    rw [equals_model ne op oq,model]
    change (N+1)^2/4-3*N*((_)/(12*N))=(m:ℝ)^2
    field_simp [pos.ne']
    dsimp [N]
    nlinarith only [congrArg (fun x:ℝ=>x^2) sm]
  have size : N≤W*m := (mul_le_mul pm width qq.le (by positivity)).trans_eq (mul_comm ..)
  let A:=(N+1)^2/4-3*N*v
  have err : 4*|A-(m:ℝ)^2|≤3*m := by
    rw [show A-(m:ℝ)^2= -3*N*(v-reading (p*q)) by dsimp [A]; linarith only [spec],
      abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<3),abs_of_pos pos]
    have h:=(mul_le_mul_of_nonneg_right size (abs_nonneg (v-reading (p*q))))
    have k:=mul_le_mul_of_nonneg_right precision (by positivity : 0≤(m:ℝ))
    nlinarith only [h,k]
  have both:=abs_le.mp (show |A-(m:ℝ)^2|≤3*m/4 by linarith)
  have lo : ((m:ℝ)-1/2)^2<A := by nlinarith only [both.1,mm]
  have hi : A<((m:ℝ)+1/2)^2 := by nlinarith only [both.2,mm]
  have lowerBound:=(Real.lt_sqrt_of_sq_lt lo).le
  have upperBound:=(Real.sqrt_lt' (by linarith : 0<(m:ℝ)+1/2)).mpr hi
  unfold midpoint
  push_cast
  change ⌊Real.sqrt A+1/2⌋₊=m
  apply (Nat.floor_eq_iff (by positivity)).mpr
  change (m:ℝ)≤Real.sqrt A+1/2 ∧ Real.sqrt A+1/2<m+1
  constructor <;> linarith

/-- The gap is recovered by the usual difference of squares once the
supplied variance is sufficiently accurate to round the midpoint. -/
noncomputable def factorPair (n : ℕ) (v : ℝ) : ℕ×ℕ :=
  let m:=midpoint n v
  let g:=(m^2-n).sqrt
  (m-g,m+g)

theorem at_2048_bits {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (low : 2^1023≤p) (high : q<2^1024) (v : ℝ)
    (accuracy : |v-reading (p*q)|≤1/(2:ℝ)^1026) : factorPair (p*q) v=(p,q) := by
  have two : 2<2^1023 := by decide +kernel
  have op : p≠2 := (two.trans_le low).ne'
  have oq : q≠2 := ((two.trans_le low).trans ord).ne'
  let m:=(p+q)/2
  let g:=(q-p)/2
  have po:=Nat.odd_iff.mp (hp.out.odd_of_ne_two op)
  have qo:=Nat.odd_iff.mp (hq.out.odd_of_ne_two oq)
  have sum : p+q=2*m := by dsimp [m]; omega
  have prec : 4*(2:ℝ)^1024*|v-reading (p*q)|≤1 := calc
    _ ≤ 4*(2:ℝ)^1024*(1/(2:ℝ)^1026) := mul_le_mul_of_nonneg_left accuracy (by positivity)
    _ = 1 := by rw [show (2:ℝ)^1026=4*2^1024 by ring]; field_simp
  have cap : (q:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast high.le
  have mid:=rounded ord.ne op oq sum cap ord.le prec
  have first : p+g=m := by dsimp [g,m]; omega
  have last : m+g=q := by dsimp [g,m]; omega
  have sq : m^2=p*q+g^2 := by rw [←last,←first]; ring
  rw [factorPair,mid,show m^2-p*q=g^2 by omega,Nat.sqrt_eq',last]
  exact Prod.ext (by omega) rfl

/-- Two five-bit controls with the same product residue modulo 48 and the
same prime gap fall on opposite sides of the finer cut. -/
theorem controls :
    reading 493=20160/493 ∧ reading 589=28800/589 ∧
    ⌊24*reading 493⌋=981 ∧ ⌊24*reading 589⌋=1173 ∧
    ⌊48*reading 493⌋=1962 ∧ ⌊48*reading 589⌋=2347 := by
  letI : Fact (Nat.Prime 17):=⟨by decide⟩
  letI : Fact (Nat.Prime 19):=⟨by decide⟩
  letI : Fact (Nat.Prime 29):=⟨by decide⟩
  letI : Fact (Nat.Prime 31):=⟨by decide⟩
  have a:=equals_model (p:=17) (q:=29) (by decide) (by decide) (by decide)
  have b:=equals_model (p:=19) (q:=31) (by decide) (by decide) (by decide)
  change reading 493=model 17 29 at a
  change reading 589=model 19 31 at b
  rw [a,b]
  norm_num [model]

end PrimeFactors.JacobiVarianceFactorPrecision
