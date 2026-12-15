import PrimeFactors.OppositeEulerBoundary
import PrimeFactors.ExactBoundaryFactors

/-! Rotating by the public logarithmic center isolates the signed sine
at every positive height, including fixed integer schedules. -/

namespace PrimeFactors.SignedEulerSamples
open DirichletCharacter Complex OppositeEulerBoundary
open private PrimeFactors.OppositeEulerBoundary.phase
  PrimeFactors.OppositeEulerBoundary.phasor
  PrimeFactors.OppositeEulerBoundary.phasor_product from PrimeFactors.OppositeEulerBoundary

private noncomputable abbrev wave := PrimeFactors.OppositeEulerBoundary.phasor

/-- Only the character, public product and requested height enter this reading. -/
noncomputable def sample {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (N : ℕ) [NeZero (m*N)] (t : ℝ) : ℝ :=
  let c := t * Real.log N / 2
  let z := (t:ℂ)*I
  let quotient := LFunction (changeLevel (show m ∣ m*N from dvd_mul_right ..) χ) z /
    LFunction χ z
  Real.sin c - (Complex.exp ((c:ℂ)*I) * quotient).im / 2

private theorem rotate (a b c : ℝ) (center : c = (a+b)/2) :
    Real.sin c - (wave c * ((1-wave (-a))*(1+wave (-b)))).im / 2 =
      Real.sin ((b-a)/2) := by
  have im (x : ℝ) : (wave x).im = Real.sin x := by
    change (Complex.exp ((x:ℂ)*I)).im = _
    simp
  have expand : wave c * ((1-wave (-a))*(1+wave (-b))) =
      wave c + wave c * wave (-b) - wave c * wave (-a) -
        wave c * wave (-a) * wave (-b) := by ring
  rw [expand]
  unfold wave at im ⊢
  rw [PrimeFactors.OppositeEulerBoundary.phasor_product,
    PrimeFactors.OppositeEulerBoundary.phasor_product, PrimeFactors.OppositeEulerBoundary.phasor_product,
    show c + -b = -((b-a)/2) by linarith,
    show c + -a + -b = -c by linarith,
    show c + -a = (b-a)/2 by linarith]
  simp only [Complex.sub_im,Complex.add_im,im,Real.sin_neg]
  ring

/-- A primitive real character with opposite local signs turns arbitrary
positive heights into sine samples of the same signed log half-gap. -/
theorem sample_eq {m p q : ℕ} [NeZero m] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (nonprincipal : χ ≠ 1) (hp : p.Prime) (hq : q.Prime) (different : p≠q)
    (plus : χ p = 1) (minus : χ q = -1) {t : ℝ} (ht : 0 < t) :
    sample χ (p*q) t = Real.sin (t*((Real.log q-Real.log p)/2)) := by
  unfold sample
  dsimp only
  rw [change_level χ nonprincipal hp hq different plus minus, mul_div_cancel_left₀ _
    (boundary_nonzero χ primitive realCharacter ht.ne'), correction,
    PrimeFactors.OppositeEulerBoundary.phase hp.pos,
    PrimeFactors.OppositeEulerBoundary.phase hq.pos, ← Complex.ofReal_neg, ← Complex.ofReal_neg,
    Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hq.ne_zero),
    show t*((Real.log q-Real.log p)/2) = (t*Real.log q-t*Real.log p)/2 by ring]
  exact rotate (t*Real.log p) (t*Real.log q) (t*(Real.log p+Real.log q)/2) (by ring)

end PrimeFactors.SignedEulerSamples

/-! Two signed samples per scale. The positions are fixed before any
observations arrive. The radix trades numerical precision for fewer scales. -/
namespace PrimeFactors.SignedEulerSamples
open Real
open private PrimeFactors.ExactBoundaryFactors.rounding from PrimeFactors.ExactBoundaryFactors

private theorem cosine_pair (z : ℝ) :
    1/2 ≤ |cos z| ∨ 1/2 ≤ |cos (2*z)| := by
  by_cases h : 1/2 ≤ |cos z|
  · exact Or.inl h
  right
  have b := abs_lt.mp (lt_of_not_ge h)
  rw [cos_two_mul]
  exact le_trans (by nlinarith [b.1,b.2]) (neg_le_abs _)

/-- Within one short interval at least one of the two sines separates
every pair of points. This includes intervals crossing a turning point. -/
private theorem separation {a b : ℝ} (le : a ≤ b) (near : b-a ≤ π/3) :
    (b-a)/π ≤ |sin b - sin a| ∨ (b-a)/π ≤ |sin (2*b) - sin (2*a)| := by
  have step {u v : ℝ} (pos : 0 ≤ (v-u)/2) (small : (v-u)/2 ≤ π/2)
      (mid : 1/2 ≤ |cos ((v+u)/2)|) :
      (v-u)/π ≤ |sin v - sin u| := by
    have sn : (v-u)/π ≤ |sin ((v-u)/2)| := by
      convert (Real.mul_le_sin pos small).trans (le_abs_self _) using 1
      ring
    have prod := mul_le_mul mid sn (div_nonneg (by linarith) Real.pi_pos.le) (abs_nonneg _)
    rw [Real.sin_sub_sin,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith only [prod]
  rcases cosine_pair ((b+a)/2) with h|h
  · exact Or.inl (step (by linarith) (by linarith [Real.pi_pos]) h)
  right
  rw [show 2*((b+a)/2)=(2*b+2*a)/2 by ring] at h
  exact (div_le_div_of_nonneg_right (by linarith : b-a ≤ 2*b-2*a) Real.pi_pos.le).trans
    (step (by linarith) (by linarith [Real.pi_pos]) h)

/-- The bounds refer to the normalized signed observations, after removing
the public phase. All indices at all scales can be queried in parallel. -/
def Fits (B K : ℕ) (read : ℕ → ℝ) (x : ℝ) : Prop :=
  -(π/6) ≤ x ∧ x ≤ π/6 ∧ ∀ i < K,
    |sin ((B:ℝ)^i*x)-read (B^i)| ≤ 1/(8*B) ∧
    |sin (2*((B:ℝ)^i*x))-read (2*B^i)| ≤ 1/(8*B)

private theorem shared {B : ℕ} {u v y : ℝ} (x : |u-y| ≤ 1/(8*B))
    (z : |v-y| ≤ 1/(8*B)) : |u-v| ≤ 1/(8*B)+1/(8*B) := by
  apply (abs_sub_le u y v).trans
  rw [abs_sub_comm y v]
  exact add_le_add x z

/-- Each pair of readings shrinks a compatible interval by a factor B.
The hypothesis on the incoming interval also permits taking its hull. -/
theorem contract {B : ℕ} (big : 2 ≤ B) {a b y z : ℝ} (le : a ≤ b) (near : b-a ≤ π/3)
    (a₁ : |sin a-y| ≤ 1/(8*B)) (a₂ : |sin (2*a)-z| ≤ 1/(8*B))
    (b₁ : |sin b-y| ≤ 1/(8*B)) (b₂ : |sin (2*b)-z| ≤ 1/(8*B)) :
    (B:ℝ)*(b-a) ≤ π/3 := by
  have bp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have bound : (b-a)/π ≤ 1/(8*B)+1/(8*B) := by
    rcases separation le near with h|h
    · exact h.trans (shared b₁ a₁)
    · exact h.trans (shared b₂ a₂)
  rw [←add_div] at bound
  have cross := (div_le_div_iff₀ Real.pi_pos (by positivity : 0 < 8*(B:ℝ))).mp bound
  linarith only [cross,Real.pi_pos]

theorem resolution {B K : ℕ} {read : ℕ → ℝ} {u v : ℝ} (big : 2 ≤ B)
    (fu : Fits B K read u) (fv : Fits B K read v) (ord : u ≤ v) :
    (B:ℝ)^K*(v-u) ≤ π/3 := by
  induction K with
  | zero =>
    rw [pow_zero,one_mul]
    linarith [fu.1,fv.2.1]
  | succ k ih =>
    have prev := ih ⟨fu.1,fu.2.1,fun i hi => fu.2.2 i (by omega)⟩
      ⟨fv.1,fv.2.1,fun i hi => fv.2.2 i (by omega)⟩
    rw [mul_sub] at prev
    have ord' := mul_le_mul_of_nonneg_left ord (by positivity : 0 ≤ (B:ℝ)^k)
    have x := fu.2.2 k (by omega)
    have y := fv.2.2 k (by omega)
    rw [pow_succ', mul_assoc, mul_sub ((B:ℝ)^k)]
    exact contract big ord' prev x.1 x.2 y.1 y.2

/-- The lower endpoint is determined by the readings alone. -/
noncomputable def left (B K : ℕ) (read : ℕ → ℝ) : ℝ := sInf {x | Fits B K read x}

theorem enclosure {B K : ℕ} {read : ℕ → ℝ} {v : ℝ} (big : 2 ≤ B)
    (fv : Fits B K read v) :
    left B K read ≤ v ∧ v ≤ left B K read + π/(3*(B:ℝ)^K) := by
  have bp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have width : 0 ≤ π/(3*(B:ℝ)^K) := by positivity
  refine ⟨csInf_le (show BddBelow {x | Fits B K read x} from
    ⟨-(π/6),fun _ h => h.1⟩) fv,?_⟩
  have lower : v-π/(3*(B:ℝ)^K) ≤ left B K read := by
    apply le_csInf (show ({x | Fits B K read x} : Set ℝ).Nonempty from ⟨v,fv⟩)
    intro u fu
    by_cases ord : u ≤ v
    · have h := resolution big fu fv ord
      have gap : v-u ≤ π/(3*(B:ℝ)^K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      linarith
    · linarith
  linarith

/-- At most two heights per scale, independently of the input and readings. -/
noncomputable def heights (B K : ℕ) : Finset ℕ :=
  let steps := Finset.range K
  steps.image (fun i => B^i) ∪ steps.image (fun i => 2*B^i)

theorem count (B K : ℕ) : (heights B K).card ≤ 2*K := by
  unfold heights
  refine (Finset.card_union_le _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (Finset.card_image_le.trans (Finset.card_range _).le)
    (Finset.card_image_le.trans (Finset.card_range _).le)

theorem height_bound {B K t : ℕ} (big : 2 ≤ B) (mem : t ∈ heights B K) :
    0 < t ∧ t ≤ 2*B^(K-1) := by
  have bp : 0 < B := by omega
  have bounds {i : ℕ} (hi : i ∈ Finset.range K) : 0 < B^i ∧ B^i ≤ B^(K-1) := by
    rw [Finset.mem_range] at hi
    exact ⟨by positivity, Nat.pow_le_pow_right bp (by omega)⟩
  rcases Finset.mem_union.mp mem with h|h <;>
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h <;> have := bounds hi <;> omega

/-- A signed phase handles either ordering of the character labels. -/
theorem signed_range {p q : ℕ} (pp : 0<p) (qp : 0<q) (b₁ : p ≤ 2*q) (b₂ : q ≤ 2*p) :
    -(π/6) ≤ (log q-log p)/2 ∧ (log q-log p)/2 ≤ π/6 := by
  have aux {a b : ℕ} (ap : 0<a) (bp : 0<b) (bal : b ≤ 2*a) :
      log b - log a ≤ π/3 := by
    have le := Real.log_le_log (by exact_mod_cast bp : (0:ℝ)<b)
      (by exact_mod_cast bal : (b:ℝ)≤2*a)
    rw [Real.log_mul (by norm_num) (by exact_mod_cast ap.ne')] at le
    linarith [Real.pi_gt_three,Real.log_two_lt_d9]
  constructor <;> linarith [aux pp qp b₂,aux qp pp b₁]

/-- Recover the minus-labelled odd prime by rounding a numerical lower
endpoint. The other factor follows by exact division. -/
theorem decode_fits {B K p q : ℕ} {read : ℕ → ℝ} (big : 2 ≤ B)
    (pp : 0 < p) (qp : 0 < q) (odd : Odd q) (cap : q ≤ B^K)
    (fit : Fits B K read ((log q-log p)/2)) {A : ℝ}
    (precision : |A-AnalyticDivisorWindow.lowerValue (p*q) (left B K read)| ≤ 1/4) :
    ExactBoundaryFactors.decode A = q ∧ (p*q)/ExactBoundaryFactors.decode A = p := by
  obtain ⟨lo,hi⟩ := enclosure big fit
  have phase : log q-log (p*q:ℕ)/2=(log q-log p)/2 := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast pp.ne') (by exact_mod_cast qp.ne')]
    ring
  rw [←phase] at lo hi
  obtain ⟨low,dist⟩ := AnalyticDivisorWindow.lowerValue_bounds (by exact_mod_cast qp)
    (by exact_mod_cast cap : (q:ℝ)≤(B:ℝ)^K) lo hi
  have bp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have scale : (B:ℝ)^K*(π/(3*(B:ℝ)^K))=π/3 := by field_simp; ring
  rw [scale] at dist
  have hit := PrimeFactors.ExactBoundaryFactors.rounding odd low dist precision
  exact ⟨hit,by rw [hit,Nat.mul_div_cancel _ qp]⟩


/-- Conditional factor recovery from the actual level-change measurements.
The minus-labelled prime can be either the smaller or the larger one. -/
theorem recover {m p q B K : ℕ} [NeZero m] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (nonprincipal : χ ≠ 1) (hp : p.Prime) (hq : q.Prime) (different : p≠q)
    (plus : χ p = 1) (minus : χ q = -1)
    (b₁ : p ≤ 2*q) (b₂ : q ≤ 2*p) (odd : Odd q) (cap : q ≤ B^K)
    (big : 2 ≤ B) (read : ℕ → ℝ)
    (accurate : ∀ t ∈ heights B K, |sample χ (p*q) t-read t| ≤ 1/(8*B))
    {A : ℝ} (precision : |A-AnalyticDivisorWindow.lowerValue (p*q) (left B K read)| ≤ 1/4) :
    ExactBoundaryFactors.decode A = q ∧ (p*q)/ExactBoundaryFactors.decode A = p := by
  apply decode_fits big hp.pos hq.pos odd cap _ precision
  obtain ⟨lo,hi⟩ := signed_range hp.pos hq.pos b₁ b₂
  refine ⟨lo,hi,?_⟩
  intro i hi'
  have step {t : ℕ} (mem : t ∈ heights B K) :
      |sin (t*((log q-log p)/2))-read t| ≤ 1/(8*B) := by
    have pos := (height_bound big mem).1
    have z := accurate t mem
    rw [sample_eq χ primitive realCharacter nonprincipal hp hq different plus minus
      (by exact_mod_cast pos : (0:ℝ)<t)] at z
    exact z
  have one : B^i ∈ heights B K := Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi',rfl⟩)
  have two : 2*B^i ∈ heights B K := Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi',rfl⟩)
  constructor
  · simpa only [Nat.cast_pow] using step one
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_assoc] using step two

/-- 64 blocks of sixteen factor bits, with normalized error 2⁻¹⁹. -/
theorem full_width :
    (2^16:ℕ)^64 = 2^1024 ∧ (heights (2^16) 64).card ≤ 128 ∧
    (∀ t ∈ heights (2^16) 64, 0 < t ∧ t ≤ 2^1009) ∧
    1/(8*(2:ℝ)^16) = 1/2^19 := by
  refine ⟨by decide +kernel,count _ _,?_,by norm_num⟩
  intro t mem
  have h := height_bound (by decide : 2 ≤ (2:ℕ)^16) mem
  exact ⟨h.1,h.2.trans (by decide +kernel)⟩

end PrimeFactors.SignedEulerSamples
