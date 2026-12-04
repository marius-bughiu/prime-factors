import PrimeFactors.QuadraticCollisionRows
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Proposition 3.5 of Stănică, arXiv:2611.06580v1, translates a quadratic
image over an odd prime field by completing the square. For the quadratic rows
of Gao, Feng, Hu and Pan, arXiv:2512.19076, Algorithm 4.3, the same translation
can be written as a choice of lift of the public intercept. The congruence below
identifies its residue at `r³` independently of the choices at other primes.
The results describe a single local translation and its interface with the integer row. -/
namespace PrimeFactors.CollisionVertexLift
open QuadraticCollisionRows

/-- The cleared discriminant is determined by the public intercept. -/
theorem discriminant {N m j a b c t : ℤ} (row : Encodes N m j a b c t) :
    m^2*(4*a*c-b^2)=4*a*N*t-(intercept m j a b)^2 := by
  unfold Encodes at row; unfold intercept; linear_combination 4*a*row

/-- Value of the quadratic `(a X²+b X+c)/j` at its vertex. -/
def vertex {F : Type*} [Field F] (a b c j : F) := (4*a*c-b^2)/(4*a*j)

theorem complete_square {F : Type*} [Field F] {a j : F} (two : (2:F)≠0)
    (aw : a≠0) (jw : j≠0) (b c x : F) :
    (a*x^2+b*x+c)/j=(a/j)*(x+b/(2*a))^2+vertex a b c j := by
  have four : (4:F)≠0 := by rw [show (4:F)=2*2 by norm_num]; exact mul_ne_zero two two
  unfold vertex; field_simp [two,four,aw,jw]; ring

private theorem two_ne {r : ℕ} (odd : 2<r) : (2:ZMod r)≠0 := by
  exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) odd)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 r).mp h)

/-- On an actual factor lane the baby label is in the indicated translated square image. -/
theorem local_label {r : ℕ} [Fact r.Prime] {m j a b c p x i : ℤ}
    (odd : 2<r) (rm : (r:ℤ) ∣ m) (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (lane : p=j+m*x) (label : a*x^2+b*x+c=i*p) :
    (i:ZMod r)=((a:ZMod r)/j)*((x:ZMod r)+b/(2*a))^2+vertex (a:ZMod r) b c j := by
  have mz := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  have eq := congrArg (fun z : ℤ => (z:ZMod r)) label
  rw [lane] at eq
  push_cast at eq; rw [mz,zero_mul,add_zero] at eq
  rw [←complete_square (two_ne odd) aw jw]
  apply (eq_div_iff jw).mpr eq.symm

/-- In a prime component of `m`, `b+mz=b`, while `c+jz` translates the vertex by `z`. -/
theorem shift_vertex {F : Type*} [Field F] {a j : F} (two : (2:F)≠0)
    (aw : a≠0) (jw : j≠0) (b c z : F) :
    vertex a b (c+j*z) j=vertex a b c j+z := by
  have four : (4:F)≠0 := by rw [show (4:F)=2*2 by norm_num]; exact mul_ne_zero two two
  unfold vertex; field_simp [four,aw,jw]; ring

/-- Every target value selects one shift in the local field. -/
theorem unique_shift {F : Type*} [Field F] {a j : F} (two : (2:F)≠0)
    (aw : a≠0) (jw : j≠0) (b c η : F) :
    ∃! z : F, vertex a b (c+j*z) j=η := by
  refine ⟨η-vertex a b c j,?_,?_⟩
  · dsimp only; rw [shift_vertex two aw jw]; abel
  · intro z hz; rw [shift_vertex two aw jw] at hz; linear_combination hz

/-- A test on the integer intercept alone, using only public data. -/
def Target (r : ℕ) (N m j a t η B : ℤ) := (r:ℤ)*m^2 ∣ 4*a*N*t-B^2-4*a*j*η*m^2

/-- The integer test is equivalent to targeting the given vertex with the shifted row. -/
theorem lift_iff {r : ℕ} [Fact r.Prime] {N m j a b c t : ℤ} (η z : ℤ)
    (odd : 2<r) (mn : m≠0) (rm : (r:ℤ) ∣ m) (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (row : Encodes N m j a b c t) :
    Target r N m j a t η (intercept m j a b+m^2*z) ↔
      vertex (a:ZMod r) b ((c:ZMod r)+j*z) j=(η:ZMod r) := by
  let d := 4*a*(c+j*z)-(b+m*z)^2-4*a*j*η
  have dEq : 4*a*N*t-(intercept m j a b+m^2*z)^2-4*a*j*η*m^2=m^2*d := by
    dsimp [d]; unfold intercept; unfold Encodes at row; linear_combination -4*a*row
  have test : Target r N m j a t η (intercept m j a b+m^2*z) ↔ (r:ℤ) ∣ d := by
    unfold Target; rw [dEq]
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,mul_left_cancel₀ (pow_ne_zero 2 mn) (by linear_combination hk : m^2*d=m^2*(r*k))⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,by rw [hk]; ring⟩
  have two := two_ne odd
  have four : (4:ZMod r)≠0 := by rw [show (4:ZMod r)=2*2 by norm_num]; exact mul_ne_zero two two
  have d0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  rw [test,←ZMod.intCast_zmod_eq_zero_iff_dvd,vertex,div_eq_iff (mul_ne_zero (mul_ne_zero four aw) jw)]
  dsimp [d]; push_cast; rw [d0,zero_mul,add_zero]
  constructor <;> intro eq <;> linear_combination eq

/-- The local residue of the selected shift also gives an explicit integer lift. -/
theorem target_shift_iff {r : ℕ} [Fact r.Prime] {N m j a b c t : ℤ} (η z : ℤ)
    (odd : 2<r) (mn : m≠0) (rm : (r:ℤ) ∣ m) (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (row : Encodes N m j a b c t) :
    Target r N m j a t η (intercept m j a b+m^2*z) ↔
      (z:ZMod r)=(η:ZMod r)-vertex (a:ZMod r) b c j := by
  rw [lift_iff η z odd mn rm aw jw row,shift_vertex (two_ne odd) aw jw]
  constructor <;> intro eq <;> linear_combination eq

private theorem square_rigid {r : ℕ} [Fact r.Prime] {B B' : ℤ} (odd : 2<r)
    (same : (B:ZMod r)=(B':ZMod r)) (unit : (B:ZMod r)≠0)
    (hdiv : (r:ℤ)^3 ∣ (B-B')*(B+B')) : (r:ℤ)^3 ∣ B-B' := by
  have nd : ¬(r:ℤ) ∣ B+B' := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr h
    rw [Int.cast_add,←same,←two_mul] at hz
    exact (mul_ne_zero (two_ne odd) unit) hz
  have prime := Nat.prime_iff_prime_int.mp (Fact.out : r.Prime)
  have cop := (prime.irreducible.isCoprime_or_dvd (B+B')).resolve_right nd
  exact cop.pow_left.dvd_of_dvd_mul_right hdiv

/-- Targeted intercepts with the same nonzero local residue agree modulo `r³`,
even if their global rows use different representatives `j,j'` of the same lane at `r`. -/
theorem rigidity {r : ℕ} [Fact r.Prime] {N m j j' a t η B B' : ℤ}
    (odd : 2<r) (rm : (r:ℤ) ∣ m) (lane : (r:ℤ) ∣ j-j')
    (first : Target r N m j a t η B) (second : Target r N m j' a t η B')
    (same : (B:ZMod r)=(B':ZMod r)) (unit : (B:ZMod r)≠0) : (r:ℤ)^3 ∣ B-B' := by
  obtain ⟨e,he⟩ := rm
  obtain ⟨g,hg⟩ := lane
  obtain ⟨u,hu⟩ := first
  obtain ⟨v,hv⟩ := second
  have hdiv : (r:ℤ)^3 ∣ (B-B')*(B+B') := by
    refine ⟨e^2*(v-u-4*a*η*g),?_⟩
    rw [he] at hu hv
    linear_combination hv-hu-4*a*η*((r:ℤ)*e)^2*hg
  exact square_rigid odd same unit hdiv

/-- The common residue required by rigidity follows from the actual row formula. -/
theorem intercept_mod {r : ℕ} {m j a b : ℤ} (rm : (r:ℤ) ∣ m) (z : ℤ) :
    ((intercept m j a b+m^2*z:ℤ):ZMod r) = -2*(a:ZMod r)*j := by
  have mz := (ZMod.intCast_zmod_eq_zero_iff_dvd m r).mpr rm
  unfold intercept; push_cast; rw [mz]; ring

/-- For actual intercept lifts, other CRT choices disappear modulo `r³`
without any extra assumption on their initial intercepts. -/
theorem row_rigidity {r : ℕ} [Fact r.Prime] {N m j j' a b b' t η z z' : ℤ}
    (odd : 2<r) (rm : (r:ℤ) ∣ m) (lane : (j:ZMod r)=(j':ZMod r))
    (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (first : Target r N m j a t η (intercept m j a b+m^2*z))
    (second : Target r N m j' a t η (intercept m j' a b'+m^2*z')) :
    (r:ℤ)^3 ∣ (intercept m j a b+m^2*z)-(intercept m j' a b'+m^2*z') := by
  apply rigidity odd rm _ first second
  · rw [intercept_mod rm,intercept_mod rm,lane]
  · rw [intercept_mod rm]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (two_ne odd)) aw) jw
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    rw [Int.cast_sub,lane,sub_self]

/-- The next Hensel digit is computed in the small prime field. Here `h` is
 the exact quotient `(F−B²)/R` for the preceding lift. -/
noncomputable def digit (r : ℕ) [Fact r.Prime] (B h : ℤ) : ℤ :=
  (((h:ZMod r)/(2*(B:ZMod r))).val:ℤ)

theorem hensel_digit {r : ℕ} [Fact r.Prime] {F B R h : ℤ}
    (odd : 2<r) (step : (r:ℤ) ∣ R) (unit : (B:ZMod r)≠0) (eq : F-B^2=R*h) :
    (r:ℤ)*R ∣ F-(B+R*digit r B h)^2 := by
  let z := digit r B h
  have rz : (z:ZMod r)*(2*B)=(h:ZMod r) := by
    dsimp [z,digit]; push_cast
    rw [ZMod.natCast_zmod_val]; exact div_mul_cancel₀ _ (mul_ne_zero (two_ne odd) unit)
  have Rz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mpr step
  have div : (r:ℤ) ∣ h-2*B*z-R*z^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).mp
    push_cast; rw [Rz]; linear_combination -rz
  obtain ⟨w,hw⟩ := div
  exact ⟨w,by change F-(B+R*z)^2=_; linear_combination eq+R*hw⟩

/-- Starting from `−2aj` modulo `r`, two local digits determine the signed root
of the target radicand modulo `r³`. This construction needs only public data,
not global row coefficients or the factors. Uniqueness is as a residue class. -/
theorem local_root {r : ℕ} [Fact r.Prime] {N m j a t η : ℤ} (odd : 2<r)
    (rm : (r:ℤ) ∣ m) (aw : (a:ZMod r)≠0) (jw : (j:ZMod r)≠0)
    (stationary : (r:ℤ) ∣ N*t-a*j^2) :
    let F := 4*a*N*t-4*a*j*η*m^2
    ∃ B : ℤ, (B:ZMod r)= -2*(a:ZMod r)*j ∧ (r:ℤ)^3 ∣ F-B^2 ∧
      ∀ B' : ℤ, (B':ZMod r)= -2*(a:ZMod r)*j → (r:ℤ)^3 ∣ F-B'^2 → (r:ℤ)^3 ∣ B-B' := by
  intro F
  let B₀ := -2*a*j
  have base : (B₀:ZMod r)= -2*(a:ZMod r)*j := by simp [B₀]
  have un : (B₀:ZMod r)≠0 := base ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (two_ne odd)) aw) jw
  obtain ⟨s,hs⟩ := stationary
  obtain ⟨e,he⟩ := rm
  have first : (r:ℤ) ∣ F-B₀^2 := ⟨4*a*s-4*a*j*η*r*e^2,by
    dsimp [F,B₀]; rw [he]; linear_combination 4*a*hs⟩
  obtain ⟨h₀,hh₀⟩ := first
  let B₁ := B₀+r*digit r B₀ h₀
  have next : (r:ℤ)^2 ∣ F-B₁^2 := by
    simpa only [B₁,pow_two] using hensel_digit odd (dvd_refl (r:ℤ)) un hh₀
  have red₁ : (B₁:ZMod r)=(B₀:ZMod r) := by simp [B₁]
  obtain ⟨h₁,hh₁⟩ := next
  let B₂ := B₁+(r:ℤ)^2*digit r B₁ h₁
  have endroot : (r:ℤ)^3 ∣ F-B₂^2 := by
    simpa only [B₂,pow_succ (r:ℤ) 2,mul_comm (r:ℤ) ((r:ℤ)^2)] using
      hensel_digit odd (dvd_pow_self (r:ℤ) (by decide : 2≠0)) (red₁ ▸ un) hh₁
  have red₂ : (B₂:ZMod r)= -2*(a:ZMod r)*j := by simpa [B₂,red₁] using base
  refine ⟨B₂,red₂,endroot,?_⟩
  intro B' red' root'
  apply square_rigid odd (red₂.trans red'.symm) (red₂ ▸ (base ▸ un))
  obtain ⟨x,hx⟩ := endroot
  obtain ⟨y,hy⟩ := root'
  exact ⟨y-x,by linear_combination hy-hx⟩

/-- Both genuine lanes for `4331=61·71` have the same unit residue mod 5 and
use `a=1,t=11`. Their intercepts start at 58 and 158; shifts 4 and 3 reach
vertex 2 and select the common residue 83 mod 125. -/
theorem control : (61:ℕ)*71=4331 ∧ Encodes 4331 15 1 1 4 212 11 ∧
    Encodes 4331 15 11 1 12 220 11 ∧ intercept 15 1 1 4+15^2*4=958 ∧
    intercept 15 11 1 12+15^2*3=833 ∧ Target 5 4331 15 1 1 11 2 958 ∧
    Target 5 4331 15 11 1 11 2 833 ∧ (958:ℤ)%125=83 ∧ (833:ℤ)%125=83 := by
  norm_num [Encodes,intercept,Target]

end PrimeFactors.CollisionVertexLift
