import PrimeFactors.TiltedHexagon

/-! Primitive stationary weights give 18 parity rectangles. -/
namespace PrimeFactors.TiltedParity

/-- A signed companion certifies that a,z are coprime in the coordinates
t=s*a+12*m*z of this row lattice. -/
theorem primitive {m s a z b w : ℤ} (mp : 0 < m)
    (det : a*(s*b+12*m*w)-(s*a+12*m*z)*b = 12*m) : IsCoprime a z := by
  refine ⟨w,-b,?_⟩
  apply mul_left_cancel₀ (show 12*m ≠ 0 by positivity)
  linear_combination det

/-- Each of the four directions of a unimodular basis has a companion.
The sum and difference can use the second vector unchanged. -/
theorem four {a z b w : ℤ} (det : a*w-z*b=1) :
    IsCoprime a z ∧ IsCoprime b w ∧
    IsCoprime (a+b) (z+w) ∧ IsCoprime (a-b) (z-w) := by
  refine ⟨⟨w,-b,?_⟩,⟨-z,a,?_⟩,⟨w,-b,?_⟩,⟨w,-b,?_⟩⟩ <;> linear_combination det

/-- When the first weight is even, the lattice quotient z is odd.
The required remainder for a+tN now has modulus 24. -/
theorem even_class {m N s a t z : ℤ} (mo : Odd m) (no : Odd N)
    (slope : 12 ∣ 1+s*N) (line : t = s*a+12*m*z)
    (cop : IsCoprime a z) (even : 2 ∣ a) : 24 ∣ a+t*N-12 := by
  have zo : Odd z := by
    by_contra absent
    have div : 2 ∣ z := (Int.not_odd_iff_even.mp absent).two_dvd
    obtain ⟨x,y,h⟩ := cop
    have impossible := dvd_add (dvd_mul_of_dvd_right even x) (dvd_mul_of_dvd_right div y)
    rw [h] at impossible
    exact (by decide : ¬ (2:ℤ) ∣ 1) impossible
  obtain ⟨k,hk⟩ := (mo.mul zo).mul no
  obtain ⟨u,hu⟩ := slope
  obtain ⟨v,hv⟩ := even
  refine ⟨v*u+k,?_⟩
  linear_combination N*line + a*hu + 12*u*hv + 12*hk

/-- If x=a/(D*c1) is even then a is even. When D is odd its factor
can be removed without changing the residue 12 modulo 24. -/
theorem reduced {D c₁ c₂ x y N : ℤ} (odd : Odd D) (unit : IsCoprime D 24)
    (parity : 2 ∣ D*c₁*x → 24 ∣ D*c₁*x+(D*c₂*y)*N-12)
    (even : 2 ∣ x) : 24 ∣ c₁*x+c₂*N*y-12 := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨v,hv⟩ := parity (dvd_mul_of_dvd_right even (D*c₁))
  have h : D*(c₁*x+c₂*N*y-12) = 24*(v-k) := by linear_combination hv-12*hk
  obtain ⟨i,j,hij⟩ := unit
  refine ⟨i*(v-k)+j*(c₁*x+c₂*N*y-12),?_⟩
  linear_combination i*h-(c₁*x+c₂*N*y-12)*hij

/-- For either modulus, each prescribed x-class yields exactly one
y-class when the second multiplier is a unit. -/
theorem unique_class {B A F : ℤ} (cop : IsCoprime B F) (target x : ℤ) :
    ∃ r : ℤ, ∀ X y : ℤ, F ∣ X-x → (F ∣ A*X+B*y-target ↔ F ∣ y-r) := by
  obtain ⟨u,v,bz⟩ := cop
  refine ⟨u*(target-A*x),?_⟩
  intro X y rem
  obtain ⟨k,hk⟩ := rem
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨u*l+v*y-u*A*k,?_⟩
    linear_combination u*hl - y*bz - u*A*hk
  · rintro ⟨l,hl⟩
    refine ⟨B*l+A*k-v*(target-A*x),?_⟩
    linear_combination B*hl + A*hk + (target-A*x)*bz

/-- Six odd classes at 12 and twelve even classes at 24. -/
theorem rectangles :
    (Finset.filter (fun x : ℕ => x%2=1) (Finset.range 12)).card = 6 ∧
    (Finset.filter (fun x : ℕ => x%2=0) (Finset.range 24)).card = 12 := by
  decide +kernel

/-- If x is even, y must also be even. Dividing both by two brings the
new progression back to step 12, where the existing smoothing applies. -/
theorem halve {A B x y : ℤ} (odd : Odd B) (even : 2 ∣ x) :
    24 ∣ A*x+B*y-12 ↔
      ∃ u v : ℤ, x = 2*u ∧ y = 2*v ∧ 12 ∣ A*u+B*v-6 := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨u,hu⟩ := even
    obtain ⟨b,hb⟩ := odd
    have div : 2 ∣ y := by
      refine ⟨12*k+6-A*u-b*y,?_⟩
      linear_combination hk - A*hu - y*hb
    obtain ⟨v,hv⟩ := div
    refine ⟨u,v,hu,hv,k,?_⟩
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination hk - A*hu - B*hv
  · rintro ⟨u,v,hu,hv,k,hk⟩
    refine ⟨k,?_⟩
    linear_combination A*hu+B*hv+2*hk

/-- The factor 4 may be included in the public multiplier of the
unchanged character rectangle. -/
theorem multiplier (n x y : ℤ) : n*(2*x)*(2*y)=(4*n)*x*y := by ring

end PrimeFactors.TiltedParity
