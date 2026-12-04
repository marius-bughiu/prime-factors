import PrimeFactors.TranslatedCollisionWindow

/-! Local reciprocal pairs of collision lanes and equality of their translated
quadratic images. The results concern public row coefficients. -/

namespace PrimeFactors.ReciprocalCollisionLanes

open QuadraticCollisionRows CollisionInterceptSigns

/-- After removing a common prime from the two slope coefficients, the
intercept modulo the squared prime is determined by one field element. -/
theorem reduced_intercept {r A D j B : ℤ} (nonzero : r ≠ 0) (unit : IsCoprime r j)
    (row : InterceptAt r (r*A) (r*D) j B) :
    ∃ v, B=r*v ∧ r ∣ j*v+A*j^2+D := by
  obtain ⟨x,hx⟩ := row
  have div : r ∣ B := unit.dvd_of_dvd_mul_left ⟨r*x-A*j^2-D,by linear_combination hx⟩
  obtain ⟨v,rfl⟩ := div
  refine ⟨v,rfl,x,?_⟩
  apply mul_left_cancel₀ nonzero
  linear_combination hx

/-- For nonzero local lanes, the reduced intercept identifies either the same
lane or its reciprocal partner. This permits pairs beyond opposite signs. -/
theorem reciprocal_iff {K : Type*} [Field K] {A D j k v w : K}
    (ju : j≠0) (ku : k≠0) (left : j*v+A*j^2+D=0) (right : k*w+A*k^2+D=0) :
    v=w ↔ j=k ∨ A*j*k=D := by
  have eq : (j*k)*(v-w)=(k-j)*(A*j*k-D) := by
    linear_combination k*left - j*right
  rw [←sub_eq_zero,←mul_eq_zero_iff_left (mul_ne_zero ju ku),eq,mul_eq_zero,
    sub_eq_zero,sub_eq_zero,eq_comm (a:=k)]

/-- The reciprocal criterion for the actual integer intercepts at a prime
component where both slope coefficients carry a factor of that prime. -/
theorem intercept_iff {r : ℕ} [pr : Fact r.Prime] {A D j k B C : ℤ}
    (ju : ¬ (r:ℤ) ∣ j) (ku : ¬ (r:ℤ) ∣ k)
    (left : InterceptAt r (r*A) (r*D) j B) (right : InterceptAt r (r*A) (r*D) k C) :
    B ≡ C [ZMOD (r:ℤ)^2] ↔ j ≡ k [ZMOD (r:ℤ)] ∨ A*j*k ≡ D [ZMOD (r:ℤ)] := by
  have pm := (Nat.prime_iff_prime_int.mp pr.out).irreducible
  have rz : (r:ℤ)≠0 := by exact_mod_cast pr.out.ne_zero
  obtain ⟨v,rfl,hv⟩ := reduced_intercept rz (pm.coprime_iff_not_dvd.mpr ju) left
  obtain ⟨w,rfl,hw⟩ := reduced_intercept rz (pm.coprime_iff_not_dvd.mpr ku) right
  have v0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hv
  have w0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr hw
  push_cast at v0 w0
  have iff' := reciprocal_iff (K:=ZMod r) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp ju)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp ku) v0 w0
  rw [← Int.cast_mul, ← Int.cast_mul,ZMod.intCast_eq_intCast_iff,ZMod.intCast_eq_intCast_iff,
    ZMod.intCast_eq_intCast_iff] at iff'
  rw [← iff',Int.modEq_iff_dvd,Int.modEq_iff_dvd,pow_two,← mul_sub,mul_dvd_mul_iff_left rz]

/-- On an ordinary component of two rows with the same slope, equality of
the squared-prime intercept is equivalent to equality of the lane itself. -/
theorem ordinary_iff {r : ℕ} [pr : Fact r.Prime] {N m a t j k b c b' c' : ℤ}
    (rm : (r:ℤ) ∣ m) (ju : IsCoprime (r:ℤ) j) (au : (2*(a:ZMod r))≠0)
    (left : Encodes N m j a b c t) (right : Encodes N m k a b' c' t) :
    intercept m j a b ≡ intercept m k a b' [ZMOD (r:ℤ)^2] ↔ j ≡ k [ZMOD (r:ℤ)] := by
  constructor
  · intro eq
    have weak := (ZMod.intCast_eq_intCast_iff _ _ r).mpr
      (eq.of_dvd (dvd_pow_self (r:ℤ) (by decide : 2≠0)))
    unfold intercept at weak
    push_cast at weak
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm] at weak
    simp only [zero_mul,zero_sub,neg_inj] at weak
    exact (ZMod.intCast_eq_intCast_iff _ _ r).mp (mul_left_cancel₀ au weak)
  · intro lane
    have slope : m ∣ t*N-a*j^2 := ⟨m*c-j*b,by unfold Encodes at left; linear_combination -left⟩
    exact same ju (rm.trans slope) (restrict rm (of_row left)) (restrict rm (of_row right)) lane

/-- The nonzero slope at the changed component can also be checked without
constructing the centered coefficients. -/
theorem affine_linear {N r h j A b c T : ℤ} (nonzero : r≠0)
    (row : Encodes N (r*h) j (r*A) b c (r*T)) :
    r ∣ A*j^2-T*N-h*j*b := by
  refine ⟨-(h^2*c),?_⟩
  apply mul_left_cancel₀ nonzero
  unfold Encodes at row
  linear_combination row

theorem affine_full_image {K : Type*} [Field K] {A D H j k b c : K}
    (ju : j≠0) (au : A≠0) (distinct : j≠k)
    (reciprocal : A*j*k=D) (row : H*j*b=A*j^2-D) :
    Function.Surjective (fun x : K => (b*x+c)/j) := by
  have bn : b≠0 := by
    intro z
    have impossible : (A*j)*(j-k)=0 := by linear_combination -row - reciprocal + H*j*z
    exact (mul_ne_zero (mul_ne_zero au ju) (sub_ne_zero.mpr distinct)) impossible
  intro y
  exact ⟨(y*j-c)/b,by dsimp only; field_simp⟩

/-- Congruent reference intercepts have literally the same centered CRT sum
(and therefore the same power for every base) with a fixed set of projectors. -/
theorem exact_representative {ι : Type*} (I : Finset ι) (P : ι → ℤ)
    {M B C : ℤ} (congruent : B ≡ C [ZMOD M]) :
    (∑ i ∈ I, TranslatedCollisionWindow.centered M (P i*B)) =
      ∑ i ∈ I, TranslatedCollisionWindow.centered M (P i*C) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [TranslatedCollisionWindow.centered,(congruent.mul_left (P i)).eq]

/-- At components where the lanes agree, the integer coefficients are related
by translating the parameter by (k-j)/m. Clearing denominators avoids any
division by the component prime. -/
theorem translate_coefficients {N r h j a b c b' c' t s : ℤ} (nonzero : r≠0)
    (row : Encodes N (r*h) j a b c t)
    (other : Encodes N (r*h) (j+r*s) a b' c' t)
    (same : intercept (r*h) (j+r*s) a b'=intercept (r*h) j a b) :
    h*(b'-b)=2*a*s ∧ h^2*(c'-c)=h*b*s+a*s^2 := by
  unfold Encodes at row other
  unfold intercept at same
  constructor
  · apply mul_left_cancel₀ nonzero
    linear_combination same
  · apply mul_left_cancel₀ (pow_ne_zero 2 nonzero)
    linear_combination other - row + (j+r*s)*same

/-- The locally normalized quadratic row images agree under a translation of
the parameter. This covers the other components of a reciprocal pair. -/
theorem translate_image {K : Type*} [Field K] {h j a b c b' c' s : K}
    (unit : h≠0) (linear : h*(b'-b)=2*a*s) (constant : h^2*(c'-c)=h*b*s+a*s^2) :
    Set.range (fun x : K => (a*x^2+b'*x+c')/j) =
      Set.range (fun x : K => (a*x^2+b*x+c)/j) := by
  have translated (x : K) :
      a*x^2+b'*x+c'=a*(x+s/h)^2+b*(x+s/h)+c := by
    field_simp
    linear_combination h^2*x*linear + h*constant
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x+s/h,by dsimp only; rw [← translated]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x-s/h,by dsimp only; rw [translated,sub_add_cancel]⟩

/-- A shared exact exponent, slope and leading coefficient give the same
integer recovery equation at every translated baby index. -/
theorem recovery_eq {N M a t B C z w : ℤ}
    (same : a+t*N+B+M*z=a+t*N+C+M*w) (i p : ℤ) :
    a*p^2-(M*(i-z)-B)*p+t*N = a*p^2-(M*(i-w)-C)*p+t*N := by
  linear_combination p*same

set_option maxRecDepth 4096 in
/-- Two supplied rows at 391 illustrate why equal exponents and equal sieve
images alone cannot replace both integer recovery checks. Their common
base-two power is 324 at baby index 48. Only the first equation recovers 17. -/
theorem control :
    Encodes 391 5 2 8 233 45 (-3) ∧ Encodes 391 5 3 7 (-234) (-96) 3 ∧
    8+(-3)*391+intercept 5 2 8 233= -32 ∧
    7+3*391+intercept 5 3 7 (-234)= -32 ∧
    (2*3:ZMod 5)=1 ∧
    (Finset.univ.image fun x : ZMod 5 => (8*x^2+233*x+45)*3)=({0,3,4}:Finset (ZMod 5)) ∧
    (Finset.univ.image fun x : ZMod 5 => (7*x^2-234*x-96)*2)=({0,3,4}:Finset (ZMod 5)) ∧
    (2^32*324 : ZMod 391)=1 ∧ (2^(25*48) : ZMod 391)=324 ∧
    (8*17^2-(25*48-intercept 5 2 8 233)*17+(-3)*391=0) ∧
    (7*17^2-(25*48-intercept 5 3 7 (-234))*17+3*391≠0) ∧
    (7*23^2-(25*48-intercept 5 3 7 (-234))*23+3*391≠0) ∧ 17*23=391 := by
  have period : (2^88 : ZMod 391)=1 := by decide
  have baby : (2^(25*48) : ZMod 391)=324 := by
    rw [show 25*48=88*13+56 by decide,pow_add,pow_mul,period,one_pow,one_mul]
    decide
  unfold Encodes intercept
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    baby,by decide,by decide,by decide,by decide⟩

end PrimeFactors.ReciprocalCollisionLanes
