import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-! The integer quadratic used in the rank-three construction of Gao, Feng, Hu and
Pan (arXiv:2512.19076, Algorithm 4.3) and its weighted sum at a factor.
Every stationary pair has a lift, and all lifts differ by the trivial linear row.
These identities classify the search labels without assuming an LLL output or a
bound on the number of labels needed to find a collision. -/
namespace PrimeFactors.QuadraticCollisionRows

/-- The row is `a X² + b X + c`. Its constant coefficient after replacing
`X` by `(P−j)/m` and clearing denominators is `t N`. -/
def Encodes (N m j a b c t : ℤ) : Prop := m^2*c-m*j*b+a*j^2=t*N

def intercept (m j a b : ℤ) := m*b-2*a*j

def giant (m j a b c : ℤ) := c*m^2+b*m*(1-j)+a*(1-j)^2

/-- The public row lies in the span of `N, X+e, (X+e)²`. -/
def LatticeRow (N e a b c : ℤ) : Prop :=
  ∃ h k : ℤ, b=k+2*a*e ∧ c=h*N+k*e+a*e^2

/-- Public coefficient test for membership in the original rank-three lattice. -/
theorem lattice_iff {N e a b c : ℤ} : LatticeRow N e a b c ↔ N ∣ c-b*e+a*e^2 := by
  constructor
  · rintro ⟨h,k,rfl,rfl⟩
    exact ⟨h,by ring⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,b-2*a*e,by ring,by linear_combination hh⟩

/-- When `m e ≡ j (mod N)` and `m` is a unit modulo `N`, clearing
 denominators detects exactly the original lattice. -/
theorem lattice_iff_encodes {N m j e a b c : ℤ} (unit : IsCoprime N m)
    (root : N ∣ m*e-j) : LatticeRow N e a b c ↔ ∃ t, Encodes N m j a b c t := by
  obtain ⟨s,hs⟩ := root
  have diff : m^2*c-m*j*b+a*j^2 - m^2*(c-b*e+a*e^2) =
      N*(s*(m*b-a*(m*e+j))) := by linear_combination (m*b-a*(m*e+j))*hs
  rw [lattice_iff]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨m^2*h+s*(m*b-a*(m*e+j)),by
      unfold Encodes
      linear_combination diff + m^2*hh⟩
  · rintro ⟨t,ht⟩
    exact (unit.pow_right (n:=2)).dvd_of_dvd_mul_left ⟨t-s*(m*b-a*(m*e+j)),by
      unfold Encodes at ht
      linear_combination ht-diff⟩

/-- The attainable slopes are exactly `a j² ≡ t N (mod m)`. -/
theorem slopes {N m j a t : ℤ} (unit : IsCoprime m j) :
    (∃ b c, Encodes N m j a b c t) ↔ m ∣ t*N-a*j^2 := by
  constructor
  · rintro ⟨b,c,h⟩
    exact ⟨m*c-j*b,by unfold Encodes at h; linear_combination -h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,v,bez⟩ := unit
    refine ⟨-v*w,u*w,?_⟩
    unfold Encodes
    linear_combination m*w*bez-hw

/-- Two lifts of the same slope differ by `k(j+mX)`. -/
theorem same_slope {N m j a b c b' c' t : ℤ} (mn : m ≠ 0) (unit : IsCoprime m j)
    (first : Encodes N m j a b c t) :
    Encodes N m j a b' c' t ↔ ∃ k : ℤ, b'=b+k*m ∧ c'=c+k*j := by
  unfold Encodes at *
  constructor
  · intro second
    have rel : m*(m*(c'-c)-j*(b'-b))=0 := by linear_combination second-first
    have eq := (mul_eq_zero.mp rel).resolve_left mn
    have dvd : m ∣ j*(b'-b) := ⟨c'-c,by linear_combination -eq⟩
    obtain ⟨k,hk⟩ := unit.dvd_of_dvd_mul_left dvd
    have h : m*(c'-(c+k*j))=0 := by linear_combination eq+j*hk
    exact ⟨k,by linear_combination hk,by linarith [(mul_eq_zero.mp h).resolve_left mn]⟩
  · rintro ⟨k,rfl,rfl⟩
    linear_combination first

/-- The kernel consists exactly of scalar multiples of the public linear row. -/
theorem trivial_iff {N m j b c : ℤ} (mn : m ≠ 0) (unit : IsCoprime m j) :
    Encodes N m j 0 b c 0 ↔ ∃ k : ℤ, b=k*m ∧ c=k*j := by
  have h : Encodes N m j 0 0 0 0 := by simp [Encodes]
  simpa only [zero_add] using (same_slope (b':=b) (c':=c) mn unit h)

/-- A canonical representative has intercept in `[0,m²)`. -/
theorem normalized_lift {N m j a t : ℤ} (mn : m ≠ 0) (unit : IsCoprime m j)
    (stationary : m ∣ t*N-a*j^2) : ∃! row : ℤ × ℤ,
      Encodes N m j a row.1 row.2 t ∧ 0 ≤ intercept m j a row.1 ∧
      intercept m j a row.1 < m^2 := by
  obtain ⟨b,c,h⟩ := (slopes unit).mpr stationary
  let B := intercept m j a b
  let k := -(B / m^2)
  have mp : 0 < m^2 := sq_pos_of_ne_zero mn
  have adjusted : intercept m j a (b+k*m)=B % m^2 := by
    have div := Int.emod_add_ediv B (m^2)
    dsimp [intercept,k,B] at *
    linear_combination -div
  have chosen := (same_slope mn unit h).mpr (show ∃ z, b+k*m=b+z*m ∧ c+k*j=c+z*j from ⟨k,rfl,rfl⟩)
  refine ⟨(b+k*m,c+k*j),⟨chosen,adjusted ▸ Int.emod_nonneg _ mp.ne',adjusted ▸ Int.emod_lt_of_pos _ mp⟩,?_⟩
  rintro ⟨b',c'⟩ ⟨h',lo,hi⟩
  dsimp only at h' lo hi
  obtain ⟨z,hb,hc⟩ := (same_slope mn unit chosen).mp h'
  have step : intercept m j a b' = intercept m j a (b+k*m) + m^2*z := by
    rw [hb]; unfold intercept; ring
  have eqmod : intercept m j a b' = intercept m j a (b+k*m) := by
    rw [← Int.emod_eq_of_lt lo hi,step,Int.add_mul_emod_self_left,adjusted,Int.emod_emod]
  have hz : z=0 := (mul_eq_zero.mp (show m^2*z=0 by linarith)).resolve_left mp.ne'
  apply Prod.ext <;> dsimp only
  · simpa [hz] using hb
  · simpa [hz] using hc

/-- Equality of the baby label is exactly the weighted relation in the two factors. -/
theorem label_iff {N m j a b c t p q x i : ℤ} (mn : m ≠ 0) (pn : p ≠ 0)
    (row : Encodes N m j a b c t) (product : N=p*q) (lane : p=j+m*x) :
    a*x^2+b*x+c=i*p ↔ m^2*i=a*p+t*q+intercept m j a b := by
  have identity : m^2*(a*x^2+b*x+c-i*p) =
      p*(a*p+t*q+intercept m j a b-m^2*i) := by
    rw [product,lane] at row
    rw [lane]; unfold intercept; unfold Encodes at row
    linear_combination row
  constructor <;> intro eq
  · rw [eq,sub_self,mul_zero,eq_comm] at identity
    linarith [(mul_eq_zero.mp identity).resolve_left pn]
  · rw [←eq,sub_self,mul_zero] at identity
    linarith [(mul_eq_zero.mp identity).resolve_left (pow_ne_zero 2 mn)]

/-- Every row in the actual lattice has an integral label on its factor lane. -/
theorem label_exists {N m j a b c t p q x : ℤ} (mn : m ≠ 0) (pn : p ≠ 0)
    (unit : IsCoprime p m) (row : Encodes N m j a b c t) (product : N=p*q)
    (lane : p=j+m*x) : ∃ i : ℤ, a*x^2+b*x+c=i*p ∧ m^2*i=a*p+t*q+intercept m j a b := by
  have scaled : m^2*(a*x^2+b*x+c)=p*(a*p+t*q+intercept m j a b) := by
    rw [product,lane] at row
    rw [lane]; unfold intercept; unfold Encodes at row
    linear_combination row
  obtain ⟨i,hi⟩ := (unit.pow_right (n:=2)).dvd_of_dvd_mul_left ⟨_,scaled⟩
  have h : a*x^2+b*x+c=i*p := hi.trans (mul_comm ..)
  exact ⟨i,h,(label_iff mn pn row product lane).mp h⟩

/-- Shifting a row by the trivial linear row translates its factor label by `k`. -/
theorem shifted_label {m j a b c p x i : ℤ} (k : ℤ) (lane : p=j+m*x)
    (label : a*x^2+b*x+c=i*p) : a*x^2+(b+k*m)*x+(c+k*j)=(i+k)*p := by
  linear_combination label-k*lane

/-- The giant exponent is the public weighted counterpart of the factor label. -/
theorem giant_eq {N m j a b c t : ℤ} (row : Encodes N m j a b c t) :
    giant m j a b c = a+t*N+intercept m j a b := by
  unfold Encodes at row; unfold giant intercept; linear_combination row

theorem shifted_giant (m j a b c k : ℤ) :
    giant m j a (b+k*m) (c+k*j)=giant m j a b c+k*m^2 := by unfold giant; ring

/-- Exact error of the public giant exponent at the true baby label. -/
theorem exponent_gap {N m j a b c t p q i : ℤ} (row : Encodes N m j a b c t)
    (product : N=p*q) (label : m^2*i=a*p+t*q+intercept m j a b) :
    giant m j a b c-m^2*i=(p-1)*(t*q-a) := by
  rw [product] at row
  unfold giant; unfold Encodes at row; unfold intercept at label
  linear_combination row-label

/-- At every modulus where the base has exponent dividing `p−1`, the two powers match. -/
theorem power_match {G : Type*} [Group G] {z : G} {N m j a b c t p q i : ℤ}
    (period : z^(p-1)=1) (row : Encodes N m j a b c t) (product : N=p*q)
    (label : m^2*i=a*p+t*q+intercept m j a b) : z^(giant m j a b c)=z^(m^2*i) := by
  have eq := exponent_gap row product label
  rw [show giant m j a b c = (p-1)*(t*q-a)+m^2*i by linarith, zpow_add, zpow_mul,period,
    one_zpow, one_mul]

/-- Dividing out the trivial direction leaves an explicit binary quadratic form:
`w=mc−jb=(Nt−aj²)/m`. The removed square is the component parallel to `(j,mX,0)`. -/
theorem projected_norm (m j a b c X : ℤ) :
    (j^2+m^2*X^2)*(c^2+b^2*X^2+a^2*X^4)-(j*c+m*b*X^2)^2 =
    X^2*(m*c-j*b)^2+(j^2+m^2*X^2)*a^2*X^4 := by ring

/-- The other projected coordinate is public once the slope has been fixed. -/
theorem projected_coordinate {N m j a b c t : ℤ} (row : Encodes N m j a b c t) :
    m*(m*c-j*b)=N*t-a*j^2 := by unfold Encodes at row; linear_combination row

/-- Exact integer rounding centers the component parallel to the trivial row. -/
theorem centered_shift {m j b c X : ℤ} (dp : 0<j^2+m^2*X^2) : ∃ k : ℤ,
    -(j^2+m^2*X^2) ≤ 2*(j*(c+k*j)+m*(b+k*m)*X^2) ∧
    2*(j*(c+k*j)+m*(b+k*m)*X^2) < j^2+m^2*X^2 := by
  let D := j^2+m^2*X^2
  let V := j*c+m*b*X^2
  let k := -((2*V+D)/(2*D))
  refine ⟨k,?_⟩
  have dob : 0<2*D := by change 0<2*(j^2+m^2*X^2); omega
  have div := Int.emod_add_ediv (2*V+D) (2*D)
  have eq : 2*(j*(c+k*j)+m*(b+k*m)*X^2) = (2*V+D)%(2*D)-D := by
    dsimp [k,V,D] at *
    linear_combination -div
  rw [eq]; change -D≤_ ∧ _<D
  have := Int.emod_nonneg (2*V+D) dob.ne'
  have := Int.emod_lt_of_pos (2*V+D) dob
  omega

/-- Of all translates, a representative with centered parallel component has
least squared length. No comparison of floating-point norms is needed. -/
theorem shortest_lift {m j a b c X : ℤ}
    (lo : -(j^2+m^2*X^2)≤2*(j*c+m*b*X^2)) (hi : 2*(j*c+m*b*X^2)≤j^2+m^2*X^2)
    (k : ℤ) : c^2+b^2*X^2+a^2*X^4 ≤ (c+k*j)^2+(b+k*m)^2*X^2+a^2*X^4 := by
  let D := j^2+m^2*X^2
  let V := j*c+m*b*X^2
  have dp : 0≤D := by dsimp [D]; positivity
  change -D≤2*V at lo
  change 2*V≤D at hi
  have pos : 0≤k*(2*V+k*D) := by
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · have h := mul_le_mul_of_nonneg_right (show k≤ -1 by omega) dp
      exact mul_nonneg_of_nonpos_of_nonpos hk.le (by linarith)
    · simp
    · have h := mul_le_mul_of_nonneg_right (show 1≤k by omega) dp
      exact mul_nonneg hk.le (by linarith)
  dsimp [D,V] at pos
  nlinarith only [pos]

/-- For `221=13·17`, `j=3,m=5`, the quadratic `2X²+7X+30` takes value
`52` at `X=2`, supplying baby label 4. Its giant exponent is 688, with
`688−25·4=588=12·49`. -/
theorem small_control : Encodes 221 5 3 2 7 30 3 ∧ intercept 5 3 2 7=23 ∧
    2*(2:ℤ)^2+7*2+30=4*13 ∧ 25*(4:ℤ)=2*13+3*17+23 ∧ giant 5 3 2 7 30=688 := by
  norm_num [Encodes,intercept,giant]

set_option exponentiation.threshold 700 in
/-- The baby and giant powers modulo `221` share the factor `13`. -/
theorem control_gcd : (2^688 : ℕ) % 221 = 120 ∧ (2^100 : ℕ) % 221 = 16 ∧
    Nat.gcd (120-16) 221 = 13 := by norm_num

end PrimeFactors.QuadraticCollisionRows
