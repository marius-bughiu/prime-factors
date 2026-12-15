import PrimeFactors.TiltedUnordered
import PrimeFactors.MidpointWeightLattice

/-! A six-sided region for integer stationary weights. -/
namespace PrimeFactors.TiltedHexagon

/-- The equal-weight vertex. -/
private theorem straight {p q P : ℤ} (pp : 0 < p) (pc : p ≤ P)
    (wide : P^2 ≤ 2*p*q) :
    1200*(P-p)*(P-q) ≤ 103*P^2 := by
  have poly : 0 ≤ 1200*p^2-1697*P*p+600*P^2 := by
    nlinarith only [sq_nonneg (2400*p-1697*P),sq_nonneg P]
  apply le_of_mul_le_mul_left _ pp
  have w := mul_le_mul_of_nonneg_right wide (sub_nonneg.mpr pc)
  have h := mul_nonneg (pp.le.trans pc) poly
  linear_combination 600*w + h

/-- The sloped vertex. -/
private theorem corner {p q P : ℤ} (pp : 0 < p) (pc : p ≤ P)
    (wide : P^2 ≤ 2*p*q) :
    100*(P-p)*(5*P-3*q) ≤ 103*P^2 := by
  have poly : 0 ≤ 500*p^2-547*P*p+150*P^2 := by
    nlinarith only [sq_nonneg (1000*p-547*P),sq_nonneg P]
  apply le_of_mul_le_mul_left _ pp
  have w := mul_le_mul_of_nonneg_right wide (sub_nonneg.mpr pc)
  have h := mul_nonneg (pp.le.trans pc) poly
  linear_combination 150*w + h

private theorem mix {p q P c d R : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (wide : P^2 ≤ 2*p*q)
    (endcap : |d| ≤ 2*R) (slope : |c|+8*|d| ≤ 24*R) :
    50*((P-p)*(P*(c+d)-(c-d)*q)) ≤ 103*R*P^2 := by
  have h := mul_le_mul_of_nonneg_left (straight pp pc wide) (sub_nonneg.mpr endcap)
  have k := mul_le_mul_of_nonneg_left (corner pp pc wide) (abs_nonneg d)
  have c' := mul_le_mul_of_nonneg_right
    (show c+8*|d| ≤ 24*R from (add_le_add_right (le_abs_self c) _).trans slope)
    (mul_nonneg (sub_nonneg.mpr pc) (sub_nonneg.mpr qc))
  have d' := mul_le_mul_of_nonneg_right (le_abs_self d)
    (mul_nonneg (sub_nonneg.mpr pc) (show 0 ≤ P+q by omega))
  apply le_of_mul_le_mul_left _ (by decide : (0:ℤ) < 2)
  linear_combination h + k + 100*c' + 100*d'

/-- The same public maximum of the two endpoints works in either order. -/
theorem envelope {p q P c d R : ℤ} (pp : 0 < p) (qp : 0 < q)
    (pc : p ≤ P) (qc : q ≤ P) (wide : P^2 ≤ 2*p*q)
    (ap : 0 < c+d) (endcap : |d| ≤ 2*R) (slope : |c|+8*|d| ≤ 24*R) :
    0 ≤ TiltedUnordered.top P (p*q) (c+d) (c-d) - P*((c+d)*p+(c-d)*q) ∧
    50*(TiltedUnordered.top P (p*q) (c+d) (c-d) - P*((c+d)*p+(c-d)*q)) ≤ 103*R*P^2 := by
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
  · rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 50)]
    refine max_le ?_ (mix pp qp pc qc wide endcap slope)
    have h := mix (c:=c) (d:=-d) qp pp qc pc (by linarith only [wide])
      (by rwa [abs_neg]) (by rwa [abs_neg])
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using h

private abbrev Samples (R : ℕ) := Fin R × Fin (32*R+2)

/-- Two horizontal lines at d=i and d=i-R have exactly 32R+2 points
between them, regardless of i. -/
private noncomputable def point {R : ℕ} (p : Samples R) : ℤ × ℤ :=
  let i : ℤ := p.1
  let j : ℤ := p.2
  if j ≤ 24*R-16*i then (j-12*R+8*i, i) else (j-28*R+8*i-1, i-R)

private theorem inside {R : ℕ} (p : Samples R) :
    |(point p).2| ≤ (R:ℤ) ∧ |(point p).1| + 8*|(point p).2| ≤ 12*(R:ℤ) := by
  obtain ⟨i,j⟩ := p
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [point]
  split <;> simp only [abs_eq_max_neg] <;> omega

private theorem unique {R : ℕ} {p q : Samples R} (eq : point p = point q) : p=q := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := q
  have hi := i.isLt
  have ha := a.isLt
  unfold point at eq
  dsimp only at eq
  split at eq <;> split at eq <;> simp only [Prod.mk.injEq] at eq <;>
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega

private noncomputable def label {R : ℕ} (m : ℕ) (mp : 0 < m) (h : ℤ) (p : Samples R) : Fin (6*m) :=
  let v := h*(point p).1+(h+1)*(point p).2
  ⟨(v % (6*(m:ℤ))).toNat, by
    have hi := Int.emod_lt_of_pos v (show 0 < 6*(m:ℤ) by omega)
    omega⟩

private theorem residue {R : ℕ} (m : ℕ) (mp : 0 < m) (h : ℤ) (p : Samples R) :
    ((label m mp h p).val : ℤ) =
      (h*(point p).1+(h+1)*(point p).2) % (6*(m:ℤ)) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- The counting argument only proves existence. The reduced basis
below locates a direction using four candidates. -/
theorem exists_weights {m R : ℕ} (mp : 0 < m) (area : 6*m < R*(32*R+2))
    (thin : 4*R < 12*m) {s : ℤ} (odd : Odd s) :
    ∃ c d : ℤ, 0 < c+d ∧ 12*(m:ℤ) ∣ (c-d)-s*(c+d) ∧
      |d| ≤ 2*(R:ℤ) ∧ |c|+8*|d| ≤ 24*(R:ℤ) := by
  obtain ⟨h,hs⟩ := odd
  have size : Fintype.card (Fin (6*m)) < Fintype.card (Samples R) := by
    simpa only [Samples, Fintype.card_prod, Fintype.card_fin] using area
  obtain ⟨p,q,diff,same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (label (R:=R) m mp h) size
  let c := (point p).1-(point q).1
  let d := (point p).2-(point q).2
  have hit : h*(point p).1+(h+1)*(point p).2 ≡
      h*(point q).1+(h+1)*(point q).2 [ZMOD 6*(m:ℤ)] := by
    change _ % _ = _ % _
    rw [←residue m mp h p,←residue m mp h q,same]
  have line : 12*(m:ℤ) ∣ (c-d)-s*(c+d) := by
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hit
    refine ⟨k,?_⟩
    rw [hs]
    dsimp only [c,d]
    linear_combination 2*hk
  have left := inside p
  have right := inside q
  have hd : |d| ≤ 2*(R:ℤ) := by
    calc
      _ ≤ |(point p).2| + |(point q).2| := abs_sub _ _
      _ ≤ _ := by linarith only [left.1,right.1]
  have box : |c|+8*|d| ≤ 24*(R:ℤ) := by
    dsimp only [c,d]
    linarith only [abs_sub (point p).1 (point q).1, abs_sub (point p).2 (point q).2,
      left.2,right.2]
  rcases lt_trichotomy 0 (c+d) with pos|zero|neg
  · exact ⟨c,d,pos,line,hd,box⟩
  · rw [←zero,mul_zero,sub_zero] at line
    have eq : c-d = 0 := by
      by_contra neq
      have bound := Int.le_of_dvd (abs_pos.mpr neq) ((dvd_abs _ _).mpr line)
      rw [abs_le] at hd
      rw [abs_eq_max_neg] at bound
      omega
    apply False.elim
    apply diff
    apply unique
    apply Prod.ext <;> dsimp only [c,d] at zero eq <;> omega
  · refine ⟨-c,-d,by omega,?_,by rwa [abs_neg],by rwa [abs_neg,abs_neg]⟩
    convert dvd_neg.mpr line using 1
    ring

/-- In coordinates (c,8d) the hexagon contains the ball of radius 16R
and lies in the ball of radius 24R. Test the first reduced vector. If
that misses, any witness has both basis coordinates in {-1,0,1}. -/
theorem four_vectors {R c d x y U V T i j : ℤ}
    (rp : 0 < R) (pos : 0 < U) (ordered : U ≤ V) (reduced : |T| ≤ U)
    (first : U = x^2+(8*y)^2)
    (miss : ¬ (|y| ≤ 2*R ∧ |x|+8*|y| ≤ 24*R))
    (_endcap : |d| ≤ 2*R) (slope : |c|+8*|d| ≤ 24*R)
    (norm : c^2+(8*d)^2 = U*i^2+T*i*j+V*j^2) :
    |i| ≤ 1 ∧ |j| ≤ 1 := by
  have large : (16*R)^2 ≤ U := by
    have outside (h : |y| ≤ 2*R) : 24*R < |x|+8*|y| := lt_of_not_ge (fun e => miss ⟨h,e⟩)
    by_cases cap : |y| ≤ 2*R
    · have h := mul_self_le_mul_self (show 0 ≤ 24*R by omega) (outside cap).le
      nlinarith only [first,h,sq_nonneg (|x|-8*|y|),sq_abs x,sq_abs y,sq_nonneg R]
    · have h := mul_self_le_mul_self (show 0 ≤ 2*R by omega) (le_of_not_ge cap)
      nlinarith only [first,h,sq_nonneg x,sq_abs y]
  have small : c^2+(8*d)^2 ≤ (24*R)^2 := by
    have h := mul_self_le_mul_self
      (show 0 ≤ |c|+8*|d| by positivity) slope
    nlinarith only [h, mul_nonneg (abs_nonneg c) (abs_nonneg d), sq_abs c, sq_abs d]
  apply gauss_four_vectors pos ordered reduced
  nlinarith only [norm,large,small,sq_pos_of_pos rp]

/-- On each slice the lower and upper bounds are increasing in a.
Their difference decreases as a approaches the outer tip. -/
theorem slice {R c d : ℤ} (endcap : |d| ≤ 2*R) (slope : |c|+8*|d| ≤ 24*R) :
    c+d ≤ 24*R ∧ -4*R ≤ (c-d)-(c+d) ∧ (c-d)-(c+d) ≤ 4*R ∧
    7*((c+d)-(c-d)) ≤ 2*(24*R-(c+d)) ∧
    9*((c-d)-(c+d)) ≤ 2*(24*R-(c+d)) := by
  simp only [abs_eq_max_neg] at endcap slope
  omega

def lower (R b i : ℤ) := R*(1512*i-min (252*b) (432*(b-i)))
def upper (R b i : ℤ) := R*(1512*(i+1)+min (252*b) (336*(b-i-1)))

/-- The factor 63 clears both slopes 9/7 and 7/9. -/
theorem slice_bounds {R c d b i : ℤ} (endcap : |d| ≤ 2*R)
    (slope : |c|+8*|d| ≤ 24*R) (bp : 0 < b)
    (lo : 24*R*i < b*(c+d)) (hi : b*(c+d) ≤ 24*R*(i+1)) :
    lower R b i ≤ 63*b*(c-d) ∧ 63*b*(c-d) ≤ upper R b i := by
  obtain ⟨_,left,right,fall,rise⟩ := slice endcap slope
  constructor
  · unfold lower
    rcases min_choice (252*b) (432*(b-i)) with h|h
    · rw [h]
      linear_combination 63*lo.le + 63*b*left
    · rw [h]
      linear_combination 81*lo.le + 9*b*fall
  · unfold upper
    rcases min_choice (252*b) (336*(b-i-1)) with h|h
    · rw [h]
      linear_combination 63*hi + 63*b*right
    · rw [h]
      linear_combination 49*hi + 7*b*rise

/-- If a swap in Gauss reduction did not halve the squared norm, the
next reduction stops. U is the old first norm, V is the new first norm
and T is twice the mixed product after the swap. -/
theorem last_swap {U V T : ℤ} (ord : V ≤ U) (near : |T| ≤ U)
    (large : U ≤ 2*V) (k : ℤ) : V ≤ U-k*T+k^2*V := by
  have cmp := mul_le_mul_of_nonneg_left near (abs_nonneg k)
  have kt : k*T ≤ |k| * U := by
    rw [←abs_mul] at cmp
    exact (le_abs_self _).trans cmp
  rcases eq_or_ne k 0 with eq|ne
  · simpa only [eq,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] using ord
  · have one : 1 ≤ |k| := by have := abs_pos.mpr ne; omega
    have h := mul_le_mul_of_nonneg_left large (show 0 ≤ |k|-1 by omega)
    have h' := mul_nonneg (sq_nonneg (|k|-1)) (show 0 ≤ V by omega)
    rw [show (|k|-1)^2 = k^2-2*|k|+1 by nlinarith only [sq_abs k]] at h'
    linear_combination kt + h + h'

/-- All public choices precede the factor quantifier. In this statement
C is the midpoint. The unsigned schedule translates to the lower edge. -/
theorem row {P N H : ℤ} {m R : ℕ} (j : ℤ)
    (pp : 0 < P) (mp : 0 < m) (cop : IsCoprime (m:ℤ) 24)
    (unit : IsCoprime N (12*(m:ℤ))) (uj : IsCoprime (m:ℤ) j)
    (area : 6*m < R*(32*R+2)) (thin : 4*R < 12*m)
    (price : 103*(R:ℤ)*P < 50*(24*(m:ℤ)^2)*(2*H-1)) :
    ∃ c d C : ℤ, 0 < c+d ∧ |d| ≤ 2*(R:ℤ) ∧ |c|+8*|d| ≤ 24*(R:ℤ) ∧
      (m:ℤ) ∣ (c-d)*N-(c+d)*j^2 ∧ 12 ∣ c+d+(c-d)*N ∧
      ∀ p q x : ℤ, N=p*q → 0 < p → 0 < q → IsCoprime p (m:ℤ) → p=j+(m:ℤ)*x →
        2 ∣ p-1 → 24 ∣ p^2-1 → p ≤ P → q ≤ P → P^2 ≤ 2*N →
        ∃ i : ℤ, |i| < H ∧ (c+d)*p+(c-d)*q = C+24*(m:ℤ)^2*i := by
  obtain ⟨u,v,bez⟩ := unit
  obtain ⟨g,w,crt⟩ := cop.of_isCoprime_of_dvd_right (by decide : (12:ℤ) ∣ 24)
  let b := -g*(u+u*j^2)
  let f := w*(u+u*j^2)
  let s := u*j^2 + (m:ℤ)*b
  have hb : s-u*j^2 = (m:ℤ)*b := by unfold s; ring
  have hf : s-(-u) = 12*f := by
    dsimp only [s,b,f]
    linear_combination -(u+u*j^2)*crt
  have odd : Odd s := by
    by_contra no
    obtain ⟨z,hz⟩ := (Int.not_odd_iff_even.mp no).two_dvd
    have impossible : 2*(N*z)+1=12*(N*f+v*m) := by
      linear_combination N*hf - bez - N*hz
    omega
  obtain ⟨c,d,ap,⟨z,hz⟩,cap,box⟩ := exists_weights mp area thin odd
  have lane : (m:ℤ) ∣ (c-d)*N-(c+d)*j^2 := by
    refine ⟨(c+d)*b*N+12*z*N-12*v*(c+d)*j^2,?_⟩
    linear_combination N*hz+(c+d)*N*hb+(c+d)*j^2*bez
  have extra : 12 ∣ c+d+(c-d)*N := by
    refine ⟨(c+d)*f*N+m*z*N+m*v*(c+d),?_⟩
    linear_combination N*hz+(c+d)*N*hf-(c+d)*bez
  obtain ⟨r,hr⟩ := TiltedTraceBand.residue (by exact_mod_cast mp) cop uj lane extra
  refine ⟨c,d,TiltedTraceBand.center P (TiltedUnordered.top P N (c+d) (c-d))
    r (24*(m:ℤ)^2) H,ap,cap,box,lane,extra,?_⟩
  intro p q x prod pos qo pm cls parity sq pc qc wide
  have res := hr p q x prod pos pm cls parity sq
  have big : P^2 ≤ 2*p*q := by rw [mul_assoc, ←prod]; exact wide
  obtain ⟨lo,hi⟩ := envelope pos qo pc qc big ap cap box
  rw [←prod] at lo hi
  refine TiltedTraceBand.index (K:=25) pp (by positivity) (by decide) res lo ?_
  linear_combination 2*hi + 2*P*price

end PrimeFactors.TiltedHexagon
