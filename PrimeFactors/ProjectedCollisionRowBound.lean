import PrimeFactors.QuadraticCollisionRows
import PrimeFactors.MixedPrefixLine

/-! Dirichlet approximation applied to the two public coordinates of the quadratic
collision lattice in Gao, Feng, Hu and Pan, Algorithm 4.3. The quadratic row is
reconstructed and centered by integer arithmetic. The bound controls one row in
a specified residue lane; it does not count the lanes or perform the collision search. -/
namespace PrimeFactors.ProjectedCollisionRowBound
open QuadraticCollisionRows

def directionNorm (m j X : ℤ) := j^2+m^2*X^2

def rowNorm (a b c X : ℤ) := c^2+b^2*X^2+a^2*X^4

def projected (D a w X : ℤ) := X^2*w^2+D*a^2*X^4

/-- The residue `k ≡ −j²/m (mod N)` can be formed by Bézout from the public input. -/
theorem residue_exists {N m : ℤ} (j : ℤ) (unit : IsCoprime N m) :
    ∃ k : ℤ, N ∣ m*k+j^2 := by
  obtain ⟨u,v,bez⟩ := unit
  exact ⟨-v*j^2,u*j^2,by linear_combination -j^2*bez⟩

/-- Approximate `k/N`. The signed remainder satisfies a `(K+1)` bound,
including at `K=1` and when the approximation is exact. -/
theorem short_slope {N m j k : ℤ} {K : ℕ} (np : 0<N) (kp : 0<K)
    (residue : N ∣ m*k+j^2) : ∃ a w : ℤ, 0<a ∧ a≤K ∧
      ((K:ℤ)+1)*|w|≤N ∧ N ∣ m*w+a*j^2 := by
  obtain ⟨a,e,ap,cap,approx⟩ := MixedPrefixLine.weights_exist ((k:ℚ)/N) kp
  let w := a*k-e*N
  have Nr : (0:ℚ)<N := by exact_mod_cast np
  have Kr : (0:ℚ)<(K:ℚ)+1 := by positivity
  have eq : ((w:ℤ):ℚ)/N = a*((k:ℚ)/N)-e := by
    dsimp [w]; push_cast; field_simp; ring
  rw [←eq,abs_div,abs_of_pos Nr] at approx
  have bound : ((K:ℚ)+1)*|(w:ℚ)|≤N := by
    have bound := (div_le_div_iff₀ Nr Kr).mp approx
    linarith only [bound]
  obtain ⟨h,hh⟩ := residue
  exact ⟨a,w,ap,cap,by exact_mod_cast bound, a*h-m*e, by dsimp [w]; linear_combination a*hh⟩

/-- Reconstruct the coefficients for a given projected point, center its lift,
and bound its squared norm by its projected squared norm plus one rounding term. -/
theorem centered_row {N m j X a w : ℤ} (unit : IsCoprime m j)
    (dp : 0<directionNorm m j X) (in_lattice : N ∣ m*w+a*j^2) :
    ∃ b c t : ℤ, Encodes N m j a b c t ∧ m*c-j*b=w ∧
      4*directionNorm m j X*rowNorm a b c X ≤
      4*projected (directionNorm m j X) a w X + (directionNorm m j X)^2 := by
  obtain ⟨t,ht⟩ := in_lattice
  obtain ⟨u,v,bez⟩ := unit
  let b₀ := -v*w
  let c₀ := u*w
  have lift : m*c₀-j*b₀=w := by dsimp [b₀,c₀]; linear_combination w*bez
  obtain ⟨z,lo,hi⟩ := centered_shift (b:=b₀) (c:=c₀) dp
  let b := b₀+z*m
  let c := c₀+z*j
  have coord : m*c-j*b=w := by dsimp [b,c]; linear_combination lift
  have enc : Encodes N m j a b c t := by unfold Encodes; linear_combination m*coord+ht
  refine ⟨b,c,t,enc,coord,?_⟩
  let D := directionNorm m j X
  let V := j*c+m*b*X^2
  change -D≤2*V at lo
  change 2*V<D at hi
  have small : (2*V)^2≤D^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi.le) (show 0≤D+2*V by linarith only [lo])]
  have orth : D*rowNorm a b c X - V^2 = projected D a w X := by
    dsimp [D,V,directionNorm,rowNorm,projected]
    rw [←coord]; exact projected_norm m j a b c X
  change 4*D*rowNorm a b c X ≤ 4*projected D a w X+D^2
  linarith only [orth,small]

/-- A nonzero leading coefficient and finite norm budget follow solely from the
public product, lane, scale and chosen approximation limit. No factor sizes enter. -/
theorem public_bound {N m j X : ℤ} {K : ℕ} (np : 0<N) (kp : 0<K)
    (modUnit : IsCoprime N m) (laneUnit : IsCoprime m j) (dp : 0<directionNorm m j X) :
    ∃ a b c t w : ℤ, 0<a ∧ a≤K ∧ ((K:ℤ)+1)*|w|≤N ∧ m*c-j*b=w ∧
      Encodes N m j a b c t ∧
      4*directionNorm m j X*((K:ℤ)+1)^2*rowNorm a b c X ≤
        4*X^2*N^2+((K:ℤ)+1)^2*(4*directionNorm m j X*(K:ℤ)^2*X^4+(directionNorm m j X)^2) := by
  obtain ⟨k,kr⟩ := residue_exists j modUnit
  obtain ⟨a,w,ap,acap,wb,lattice⟩ := short_slope np kp kr
  obtain ⟨b,c,t,enc,coord,norm⟩ := centered_row (X:=X) laneUnit dp lattice
  refine ⟨a,b,c,t,w,ap,acap,wb,coord,enc,?_⟩
  let D := directionNorm m j X
  let L : ℤ := K+1
  have lp : 0≤L := by dsimp [L]; positivity
  change L*|w|≤N at wb
  have wc : (L*|w|)^2≤N^2 := pow_le_pow_left₀ (mul_nonneg lp (abs_nonneg w)) wb 2
  rw [mul_pow,sq_abs] at wc
  have ac := pow_le_pow_left₀ ap.le acap 2
  have wterm := mul_le_mul_of_nonneg_left wc (show 0≤4*X^2 by positivity)
  have apos : 0≤4*D*X^4*L^2 := by have : 0<D := dp; positivity
  have aterm := mul_le_mul_of_nonneg_left ac apos
  change 4*D*rowNorm a b c X ≤ 4*(X^2*w^2+D*a^2*X^4)+D^2 at norm
  have total := mul_le_mul_of_nonneg_left norm (sq_nonneg L)
  change 4*D*L^2*rowNorm a b c X ≤ 4*X^2*N^2+L^2*(4*D*(K:ℤ)^2*X^4+D^2)
  nlinarith only [wterm,aterm,total]

end PrimeFactors.ProjectedCollisionRowBound
