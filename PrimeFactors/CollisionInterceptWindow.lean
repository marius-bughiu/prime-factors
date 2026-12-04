import PrimeFactors.CollisionInterceptSigns

/-! A centered stationary quadratic row bounds the CRT translation of its baby
index. All inequalities are over integers with denominators cleared. -/

namespace PrimeFactors.CollisionInterceptWindow

open QuadraticCollisionRows CollisionInterceptSigns

theorem row_identity (m j b c X : ℤ) :
    (j^2+m^2*X^2)*b+j*(m*c-j*b)=m*(j*c+m*b*X^2) := by ring

/-- Twice the centered intercept divided by m² is bounded by 1 plus the two
displayed error terms divided by m²D. -/
theorem centered_bound {m D b j w L a : ℤ} (mp : 0<m) (dp : 0<D)
    (row : D*b+j*w=m*L) (center : |2*L|≤D) :
    2*D*|m*b-2*a*j| ≤ m^2*D+2*m*|j*w|+4*D*|a*j| := by
  have eq : D*(m*b-2*a*j)=m^2*L-m*(j*w)-2*D*(a*j) := by linear_combination m*row
  have triangle := (abs_sub (m^2*L-m*(j*w)) (2*D*(a*j))).trans
    (add_le_add_right (abs_sub (m^2*L) (m*(j*w))) _)
  rw [←eq] at triangle
  simp only [abs_mul,abs_of_pos mp,abs_of_pos dp,abs_of_nonneg (sq_nonneg m),
    abs_of_pos (show (0:ℤ)<2 by decide)] at triangle center ⊢
  nlinarith only [triangle,mul_le_mul_of_nonneg_left center (sq_nonneg m)]

theorem short_intercept {m D b j w L a : ℤ} (mp : 0<m) (dp : 0<D)
    (row : D*b+j*w=m*L) (center : |2*L|≤D)
    (small : 2*m*|j*w|+4*D*|a*j|<m^2*D) : |m*b-2*a*j| < m^2 := by
  have bound := centered_bound (a:=a) mp dp row center
  by_contra! h
  nlinarith only [bound,small,mul_le_mul_of_nonneg_left h dp.le]

/-- These size hypotheses imply 4/(K+1) + 2K/m < 1/2. -/
theorem numeric_margin {K m : ℤ} (large : 16≤K) (width : K^2≤m) :
    8*m+4*K*(K+1) < m*(K+1) := by
  have km : 16*K≤m := (show 16*K≤K^2 by
    nlinarith only [mul_nonneg (show 0≤K by omega) (show 0≤K-16 by omega)]).trans width
  have pos : 0<m := by omega
  nlinarith only [mul_nonneg (show 0≤K+1 by omega) (show 0≤m-16*K by omega),
    mul_nonneg (show 0≤K-16 by omega) pos.le,pos]

/-- A projected residual satisfying (K+1)|w|≤N and N≤4D fits the strict
error budget whenever the coefficient and lane obey the indicated bounds. -/
theorem sufficient {K m j a w N D : ℤ} (large : 16≤K) (width : K^2≤m)
    (lane : |j|<m) (weight : |a|≤K) (projection : (K+1)*|w|≤N) (size : N≤4*D)
    (dp : 0<D) : 2*m*|j*w|+4*D*|a*j|<m^2*D := by
  have mp : 0<m := (abs_nonneg _).trans_lt lane
  have smallw : 4*|w|≤D := by
    nlinarith only [projection,size,
      mul_nonneg (show 0≤K+1-16 by omega) (abs_nonneg w)]
  have km : 8*K<m := by
    nlinarith only [width,mul_nonneg (show 0≤K by omega) (show 0≤K-16 by omega),large]
  have first : 4*|j*w|≤m*D := by
    rw [abs_mul]
    nlinarith only [mul_le_mul lane.le smallw (by positivity) mp.le]
  have second : 8*|a*j|<m^2 := by
    rw [abs_mul]
    nlinarith only [mul_le_mul weight lane.le (abs_nonneg j) (by omega : 0≤K),
      mul_lt_mul_of_pos_right km mp]
  nlinarith only [mul_le_mul_of_nonneg_left first mp.le,mul_lt_mul_of_pos_left second dp]

/-- Each CRT-supported piece can be centered independently modulo m². -/
theorem exists_centered_supported {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℤ}
    {m : ℤ} (product : m=∏ i, r i) (mp : 0<m)
    (cop : Pairwise fun i j => IsCoprime (r i) (r j)) (B : ℤ) :
    ∃ C, Supported r C B ∧ ∀ i, 2*|C i|≤m^2 := by
  obtain ⟨C,part⟩ := exists_supported cop B
  have radius : 0<m^2 := sq_pos_of_pos mp
  have rep (i : ι) : ∃ c : ℤ, c ≡ C i [ZMOD m^2] ∧ 2*|c|≤m^2 := by
    let x := C i % m^2
    have low : 0≤x := Int.emod_nonneg _ radius.ne'
    have high : x<m^2 := Int.emod_lt_of_pos _ radius
    have eq : x ≡ C i [ZMOD m^2] := Int.mod_modEq ..
    by_cases half : 2*x≤m^2
    · exact ⟨x,eq,by rwa [abs_of_nonneg low]⟩
    · refine ⟨x-m^2,?_,?_⟩
      · exact (Int.modEq_of_dvd ⟨1,by ring⟩ : x-m^2 ≡ x [ZMOD m^2]).trans eq
      · rw [abs_of_neg (sub_neg.mpr high)]
        omega
  choose C' congruent small using rep
  refine ⟨C',?_,small⟩
  intro i j
  have divides : r i ∣ m := product ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  exact ((congruent j).of_dvd (pow_dvd_pow_of_dvd divides 2)).trans (part i j)

/-- Any signed sum of k centered pieces has magnitude at most k*m²/2. -/
theorem signed_sum {ι : Type*} (I : Finset ι) (e C : ι → ℤ) {m : ℤ}
    (sign : ∀ i ∈ I, e i=1 ∨ e i= -1) (center : ∀ i ∈ I, 2*|C i|≤m^2) :
    2*|∑ i ∈ I, e i*C i| ≤ (I.card:ℤ)*m^2 := by
  calc
    _ ≤ 2*∑ i ∈ I, |e i*C i| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (by decide)
    _ = ∑ i ∈ I, 2*|e i*C i| := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ I, m^2 := Finset.sum_le_sum fun i hi => by
      rcases sign i hi with h|h <;> simpa [h] using center i hi
    _ = _ := by simp

/-- The translation is bounded in absolute value by the half-component count
rounded up, independently of the modulus or the chosen sign pattern. -/
theorem shift_bound {m S B z : ℤ} {k : ℕ}
    (sumBound : 2*|S|≤(k:ℤ)*m^2) (short : |B|<m^2) (shift : S-B=m^2*z) :
    2*|z| < (k:ℤ)+2 ∧ z.natAbs≤(k+1)/2 := by
  have h := abs_sub S B
  rw [shift,abs_mul,abs_of_nonneg (sq_nonneg m)] at h
  have strict : 2*|z| < (k:ℤ)+2 := by
    by_contra! notLess
    nlinarith only [mul_le_mul_of_nonneg_right notLess (sq_nonneg m),h,short,sumBound]
  refine ⟨strict,?_⟩
  rw [←Int.natCast_natAbs] at strict
  omega

/-- For an actual centered row and a signed CRT sum, the public size
conditions bound the shift supplied by the intercept sign theorem. -/
theorem row_window {ι : Type*} (I : Finset ι) (e C : ι → ℤ)
    {K m j a b c N X z : ℤ} (large : 16≤K) (width : K^2≤m)
    (lane : |j|<m) (weight : |a|≤K)
    (projection : (K+1)*|m*c-j*b|≤N) (size : N≤4*(j^2+m^2*X^2))
    (dp : 0<j^2+m^2*X^2)
    (center : |2*(j*c+m*b*X^2)|≤j^2+m^2*X^2)
    (sign : ∀ i ∈ I, e i=1 ∨ e i= -1) (pieces : ∀ i ∈ I, 2*|C i|≤m^2)
    (shift : (∑ i ∈ I, e i*C i)-intercept m j a b=m^2*z) :
    2*|z| < (I.card:ℤ)+2 ∧ z.natAbs≤(I.card+1)/2 := by
  have small := sufficient large width lane weight projection size dp
  have short := short_intercept ((abs_nonneg _).trans_lt lane) dp (row_identity m j b c X) center small
  exact shift_bound (signed_sum I e C sign pieces) short shift

/-- Every translated index belongs to the same enlarged interval. -/
theorem translated_interval {k : ℕ} {lo hi i z : ℤ} (left : lo ≤ i) (right : i ≤ hi)
    (cap : z.natAbs≤(k+1)/2) :
    lo - ((k+1)/2 : ℕ) ≤ i+z ∧ i+z ≤ hi + ((k+1)/2 : ℕ) := by omega

end PrimeFactors.CollisionInterceptWindow
