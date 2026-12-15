import PrimeFactors.TiltedResidues
import PrimeFactors.ReflectedImages
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! A public reflection at one good prime. The same direction is then
used at every other sieve prime and for the entire unsigned interval. -/
namespace PrimeFactors.TiltedPivot

variable {r : ℕ} [Fact r.Prime]

/-- Membership in the same finite square table used to generate the babies. -/
noncomputable def reverseAt (r : ℕ) [Fact r.Prime] (C : ℤ) : Bool :=
  decide ((48*(C:ZMod r))⁻¹ ∉ Finset.univ.image (fun z : ZMod r => z^2))

/-- The signed bottom describes the negated weights in a reversed row. -/
def bottom (flip : Bool) (C m D : ℤ) : ℤ := if flip then -C-24*m^2*D else C

/-- The discriminant quotient at that bottom requires only public data. -/
def quotient (flip : Bool) (δ C m D : ℤ) : ℤ :=
  if flip then δ+48*C*D+24^2*m^2*D^2 else δ

/-- D is the last index, hence 2H−2 for a symmetric original window. -/
def index (flip : Bool) (D i : ℤ) : ℤ := if flip then D-i else i

noncomputable def move (r : ℕ) [Fact r.Prime] (flip : Bool) (δ C m D : ℤ) : ZMod r :=
  (quotient flip δ C m D : ZMod r) / (48*(bottom flip C m D:ZMod r))

/-- Reduction modulo every prime dividing m sees just the common sign. -/
theorem signed {m : ℤ} (rm : (r:ℤ) ∣ m) (flip : Bool) (C D : ℤ) :
    (48*(bottom flip C m D:ZMod r))⁻¹ =
      if flip then -(48*(C:ZMod r))⁻¹ else (48*(C:ZMod r))⁻¹ := by
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  cases flip <;> simp [bottom,zero]

/-- Use the original local shift and one subtraction. No second
integer discriminant or modular inverse is required by reflection. -/
theorem move_eq {m C : ℤ} (rm : (r:ℤ) ∣ m) (nz : (48:ZMod r)*C ≠ 0)
    (flip : Bool) (δ D : ℤ) :
    move r flip δ C m D = if flip then -(D:ZMod r) - δ/(48*(C:ZMod r))
      else δ/(48*(C:ZMod r)) := by
  cases flip
  · rfl
  · have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
    simp only [move,quotient,bottom,if_true]
    push_cast
    rw [zero,zero_pow (by decide : 2 ≠ 0)]
    simp only [mul_zero,zero_mul,add_zero,sub_zero,mul_neg]
    apply (div_eq_iff (neg_ne_zero.mpr nz)).mpr
    rw [mul_neg,sub_mul,div_mul_cancel₀ _ nz]
    ring

private theorem turn (three : r%4=3) {x : ZMod r} (nz : x ≠ 0)
    (miss : ¬IsSquare x) : IsSquare (-x) := by
  have neg : quadraticChar (ZMod r) (-1) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr
    (fun h => FiniteField.isSquare_neg_one_iff.mp h (by simpa [ZMod.card] using three))
  apply (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr nz)).mp
  rw [←neg_one_mul x,map_mul,neg,quadraticChar_neg_one_iff_not_isSquare.mpr miss]
  norm_num

/-- The pivot choice depends on C and r alone, before any candidate
factor, collision index or root is known. -/
theorem chosen {m C : ℤ} (three : r%4=3) (rm : (r:ℤ) ∣ m)
    (nz : (48:ZMod r)*C ≠ 0) (D : ℤ) :
    IsSquare (48*(bottom (reverseAt r C) C m D:ZMod r))⁻¹ := by
  rw [signed rm]
  have membership (v : ZMod r) :
      v ∈ Finset.univ.image (fun z : ZMod r => z^2) ↔ IsSquare v := by
    simp [isSquare_iff_exists_sq,eq_comm]
  unfold reverseAt
  simp only [decide_eq_true_eq, membership]
  split
  · exact turn three (inv_ne_zero nz) (by assumption)
  · exact not_not.mp (by assumption)

/-- One orientation works simultaneously at all good primes. Other
primes may still need the nonsquare translation η. -/
theorem shifted {m a t p q N C δ i : ℤ}
    (mn : m ≠ 0) (rm : (r:ℤ) ∣ m) (prod : N=p*q)
    (label : a*p+t*q = C+24*m^2*i) (diff : m ∣ a*p-t*q)
    (disc : C^2-4*a*t*N = m^2*δ) (nz : (48:ZMod r)*C ≠ 0)
    (flip : Bool) (D : ℤ) (η : ZMod r) :
    ∃ y : ZMod r, (index flip D i:ZMod r) + (move r flip δ C m D + η) =
      (48*(bottom flip C m D:ZMod r))⁻¹ * y^2 + η := by
  have unit : (48:ZMod r)*(bottom flip C m D:ZMod r) ≠ 0 := by
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
    cases flip <;> simpa [bottom,zero] using nz
  cases flip
  · exact TiltedResidues.shifted mn rm prod label diff disc nz η
  · have lbl : (-a)*p+(-t)*q = bottom true C m D + 24*m^2*(index true D i) := by
      simp only [bottom,index,if_true]
      linear_combination -label
    have dx : m ∣ (-a)*p-(-t)*q := by convert dvd_neg.mpr diff using 1; ring
    have d : (bottom true C m D)^2-4*(-a)*(-t)*N = m^2*quotient true δ C m D := by
      simp only [bottom,quotient,if_true]
      linear_combination disc
    exact TiltedResidues.shifted mn rm prod lbl dx d unit η

/-- At the selected prime, the canonical translated image consists
only of squares, including zero. No extra offset η is needed. -/
theorem pivot {m a t p q N C δ i : ℤ}
    (mn : m ≠ 0) (three : r%4=3) (rm : (r:ℤ) ∣ m) (prod : N=p*q)
    (label : a*p+t*q = C+24*m^2*i) (diff : m ∣ a*p-t*q)
    (disc : C^2-4*a*t*N = m^2*δ) (nz : (48:ZMod r)*C ≠ 0) (D : ℤ) :
    IsSquare ((index (reverseAt r C) D i:ZMod r) + move r (reverseAt r C) δ C m D) := by
  obtain ⟨y,h⟩ := shifted mn rm prod label diff disc nz (reverseAt r C) D 0
  rw [add_zero,add_zero] at h
  rw [h]
  exact (chosen three rm nz D).mul (IsSquare.sq y)

/-- One public bit reflects the entire group collision, not just its
residue at the chosen prime. -/
theorem collision {G : Type*} [Group G] (α v : G) {i D : ℕ}
    (c : ℕ) (hi : i ≤ D) (flip : Bool) :
    α^((if flip then D-i else i)+c) =
      (if flip then α^(D+c)*v⁻¹ else α^c*v) ↔ α^i = v := by
  cases flip
  · exact translated_image_collision α v i c
  · exact reflected_image_collision α v c hi

/-- The transformed weights and bottom implement the reflected giant
directly by changing the sign of the original exponent. -/
theorem exponent (a t N C m D : ℤ) :
    (-a)+(-t)*N-bottom true C m D = 24*m^2*D-(a+t*N-C) := by
  simp only [bottom,if_true]
  ring

/-- Each shifted index stays in the same padded interval. Subtract the
translation and use the same bit again to recover the original index. -/
theorem decode {i D c M : ℕ} (hi : i ≤ D) (hc : c < M) (flip : Bool) :
    let z := (if flip then D-i else i)+c
    z < D+M ∧ (if flip then D-(z-c) else z-c) = i := by
  obtain ⟨a,b,e,f⟩ := reflected_image_decode hi hc
  cases flip
  · exact ⟨a,e⟩
  · exact ⟨b,f⟩

end PrimeFactors.TiltedPivot
