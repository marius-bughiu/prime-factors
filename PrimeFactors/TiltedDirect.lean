import Mathlib.Tactic.NormNum.Prime
import PrimeFactors.TiltedOrbits
import PrimeFactors.TiltedPivot

/-! A square tuple determines the tilt before signs are chosen. Equal
unsigned labels can be combined before expanding any of their sign words. -/
namespace PrimeFactors.TiltedDirect

/-- Over a prime field the two lifts of a nonzero square differ by sign. -/
theorem root_sign {r : ℕ} [Fact r.Prime] {x y : ZMod r} (eq : x^2=y^2) :
    x=y ∨ x= -y := sq_eq_sq_iff_eq_or_eq_neg.mp eq

/-- The first comparison which is not tied depends on the square, not on
the selected root. At that comparison exactly one root sign is allowed. -/
theorem tie {r : ℕ} [Fact r.Prime] {x y n : ZMod r} (unit : x ≠ 0) (pair : x*y=n) :
    x=y ↔ x^2=n := by
  rw [←pair,pow_two]
  exact ⟨fun h => by rw [h],mul_left_cancel₀ unit⟩

theorem orientation {r x y : ℕ} (lx : x ≤ r) (ly : y ≤ r) (ne : x ≠ y) (flip : Bool) :
    (if flip then r-x else x) < (if flip then r-y else y) ↔ flip = decide (y<x) := by
  cases flip <;> simp <;> omega

/-- The opposite digit and opposite inverse give the opposite local label,
including at a failed prime. -/
theorem opposite (a t N x b : ℤ) :
    (-x)*(-b)=x*b ∧ a*(-x)+t*N*(-b) = -(a*x+t*N*b) := by
  constructor <;> ring

/-- The two sign choices are distinct except at the zero label. -/
theorem unsigned {q c : ℕ} (odd : Odd q) (small : c<q) :
    (c=(-((c:ℤ)))%q ↔ c=0) := by
  obtain ⟨k,h⟩ := odd
  by_cases zero : c=0
  · simp [zero]
  have step : -(c:ℤ) % q = (q:ℤ) - c := by
    rw [←Int.add_emod_self_left]
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  rw [step]
  omega

variable {ι : Type*}

/-- On each nonzero coordinate, going to the opposite root toggles
the output sign relative to a chosen canonical label. -/
def project (active base roots : ι → Bool) (i : ι) :=
  if active i then xor (base i) (roots i) else false

/-- If all comparison digits tie, every visible sign word occurs. -/
theorem all_signs {active out : ι → Bool} (base : ι → Bool)
    (valid : ∀ i, active i=false → out i=false) :
    ∃ roots, project active base roots = out := by
  refine ⟨fun i => xor (base i) (out i),?_⟩
  funext i
  cases h : active i
  · simp [project,h,valid i h]
  · cases b : base i <;> cases o : out i <;> simp [project,h,b,o]

/-- At the first strict comparison the root sign is forced. This
constrains one output bit, or none if the local label is zero. -/
theorem one_literal {active out : ι → Bool} (base : ι → Bool)
    (valid : ∀ i, active i=false → out i=false) (i : ι) (bit : Bool) :
    (∃ roots, project active base roots = out ∧ roots i=bit) ↔
      active i=false ∨ out i=xor (base i) bit := by
  constructor
  · rintro ⟨roots,rfl,h⟩
    cases e : active i <;> simp [project,e,h]
  · intro h
    let roots (j : ι) := if active j then xor (base j) (out j) else bit
    refine ⟨roots,?_,?_⟩
    · funext j
      cases e : active j
      · simp [project,e,valid j e]
      · cases b : base j <;> cases o : out j <;> simp [project,roots,e,b,o]
    · cases e : active i
      · simp [roots,e]
      · have ho := h.resolve_left (by simp [e])
        cases b : base i <;> cases bit <;> simp [roots,e,ho,b]

/-- Grouping several slopes is a union of one-bit tests. Their complement
is a single subcube, empty if opposite requirements overlap. -/
theorem forbidden (need : ι → Bool → Prop) (out : ι → Bool) :
    ¬ (∃ i b, need i b ∧ out i=b) ↔ ∀ i b, need i b → out i=(!b) := by
  constructor
  · intro no i b h
    have ne : out i ≠ b := fun he => no ⟨i,b,h,he⟩
    cases e : out i <;> cases b <;> simp_all
  · rintro h ⟨i,b,hb,eq⟩
    have he := h i b hb
    cases b <;> simp_all

/-- Fixing the pivot either satisfies a literal outright or leaves
precisely the other literals. An empty disjunction contributes no walk. -/
theorem fix_pivot (need : ι → Bool → Prop) (out : ι → Bool) (p : ι) :
    (∃ i b, need i b ∧ out i=b) ↔
      need p (out p) ∨ ∃ i b, i ≠ p ∧ need i b ∧ out i=b := by
  constructor
  · rintro ⟨i,b,h,rfl⟩
    by_cases e : i = p
    · exact Or.inl (e ▸ h)
    · exact Or.inr ⟨i,_,e,h,rfl⟩
  · rintro (h|⟨i,b,_,h,e⟩)
    · exact ⟨p,_,h,rfl⟩
    · exact ⟨i,b,h,e⟩

/-- A fixed orientation makes the new giant one multiplication away.
The precomputed multiplier depends on the bit and the wrap test. -/
theorem advance {G : Type*} [Group G] (u : G) {F d B V : ℤ} (weight : ℤ)
    (low : V-B < F) (high : F ≤ V) (pos : 0 < d) (small : d < B) :
    let F' := if V < F+d then F+d-B else F+d
    V-B < F' ∧ F' ≤ V ∧
      u^(weight-F') = u^(weight-F) * (if V < F+d then u^(B-d) else u^(-d)) := by
  dsimp only
  split
  · exact ⟨by omega,by omega,by rw [← zpow_add]; congr 1; omega⟩
  · exact ⟨by omega,by omega,by rw [← zpow_add]; congr 1; omega⟩

/-- The Gray code lets the enumerator change one coordinate per step. -/
def gray (x : ℕ) := x ^^^ (x/2)

private theorem half (x : ℕ) : gray x / 2 = gray (x/2) := Nat.xor_div_two

theorem gray_injective : Function.Injective gray := by
  intro x y he
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    have eq := congrArg (fun z : ℕ => z/2) he
    change gray x / 2 = gray y / 2 at eq
    rw [half,half] at eq
    by_cases small : x=0
    · subst x
      have hy : 0 = y := by
        have z : y ^^^ (y/2) = 0 := he.symm
        have e := congrArg (fun t : ℕ => t ^^^ (y/2)) z
        simp only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at e
        omega
      exact hy
    have same := ih (x/2) (by omega) eq
    unfold gray at he
    rw [same] at he
    have e := congrArg (fun t : ℕ => t ^^^ (y/2)) he
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using e

theorem gray_cube (s : ℕ) : (Finset.range (2^s)).image gray = Finset.range (2^s) := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    apply Finset.mem_range.mpr
    exact Nat.xor_lt_two_pow (Finset.mem_range.mp hx)
      ((Nat.div_le_self x 2).trans_lt (Finset.mem_range.mp hx))
  · rw [Finset.card_image_of_injective _ gray_injective]

/-- Every sign mask outside the forbidden block occurs once. -/
theorem gray_allowed (free constrained : ℕ) :
    ((Finset.range (2^(free+constrained))) \ Finset.range (2^free)).image gray =
      Finset.range (2^(free+constrained)) \ Finset.range (2^free) := by
  rw [Finset.image_sdiff _ _ gray_injective,gray_cube,gray_cube]

/-- The transition into index 2^k times an odd number toggles just bit k. -/
theorem gray_step {n k a : ℕ} (form : n+1=2^k*(2*a+1)) :
    gray n ^^^ gray (n+1) = 2^k := by
  have bit : (gray n ^^^ gray (n+1)) % 2 = 1 ↔ n%2=0 := by
    simp only [gray,Nat.xor_mod_two_eq_one]
    omega
  have shift : (gray n ^^^ gray (n+1))/2 = gray (n/2) ^^^ gray ((n+1)/2) := by
    rw [Nat.xor_div_two,half,half]
  induction k generalizing n with
  | zero =>
    simp only [pow_zero,one_mul] at form ⊢
    rw [show (n+1)/2=n/2 by omega,Nat.xor_self] at shift
    omega
  | succ k ih =>
    rw [pow_succ, mul_right_comm] at form
    have form' : n/2+1=2^k*(2*a+1) := by omega
    rw [show (n+1)/2=n/2+1 by omega] at shift
    have prior := ih form' (by simp only [gray,Nat.xor_mod_two_eq_one]; omega)
      (by rw [Nat.xor_div_two,half,half])
    rw [prior] at shift
    rw [pow_succ]
    omega

/-- After ordering the constrained coordinates first and complementing
their default signs, the forbidden block has all leading bits zero. -/
theorem count (free constrained : ℕ) :
    ((Finset.range (2^(free+constrained))) \ Finset.range (2^free)).card =
      2^(free+constrained) - 2^free := by
  rw [Finset.card_sdiff (Finset.range_mono (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_right free constrained))),Finset.card_range,Finset.card_range]

/-- The same label class gives one and only one representative in the
chosen interval, even if its upper bound is negative. -/
theorem canonical {L top x y : ℤ} (lx : top-L < x) (hx : x ≤ top)
    (ly : top-L < y) (hy : y ≤ top) (same : L ∣ x-y) : x=y := by
  obtain ⟨k,hk⟩ := same
  have pos : 0 < L := by omega
  by_cases z : k=0
  · rw [z,mul_zero] at hk
    omega
  rcases lt_or_gt_of_ne z with neg|pos'
  · have := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) pos.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) pos.le
    nlinarith

/-- A good coordinate can be lifted one extra prime digit before the
global CRT. Here m=r*w, c is the signed global label, q the local lift,
d the local discriminant quotient and z its normalization by w². -/
theorem prelift {r w c q x d δ z g D η : ℤ} (rn : r ≠ 0) (lift : c = q+r^2*x)
    (globalDisc : c^2-D = r^2*w^2*δ) (digitDisc : q^2-D = r^2*d)
    (normalize : r ∣ w^2*z-d) (inverse : r ∣ 48*q*g-1) :
    r^3 ∣ (c-24*(r*w)^2*(δ*g+η)) - (q-24*(r*w)^2*(z*g+η)) := by
  have eq : w^2*δ-d = 2*q*x+r^2*x^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 rn)
    rw [lift] at globalDisc
    linear_combination digitDisc - globalDisc
  have e : r ∣ w^2*(δ-z)-2*q*x := by
    obtain ⟨k,hk⟩ := normalize
    refine ⟨r*x^2-k,?_⟩
    linear_combination eq - hk
  have b : r ∣ x-24*w^2*(δ-z)*g := by
    convert (dvd_mul_of_dvd_right inverse (-x)).sub (dvd_mul_of_dvd_right e (24*g)) using 1
    ring
  obtain ⟨k,hk⟩ := b
  refine ⟨k,?_⟩
  linear_combination lift + r^2*hk

/-- For either orientation the unique representative modulo LM in the
specified interval recovers a legal shift, including when top is negative. -/
theorem shift_range {C F L M top D Z : ℤ} (lp : 0 < L)
    (lo : top-L*D-L < C) (hi : C ≤ top-L*D) (flip : Bool)
    (flo : (if flip then L-1-top else top-L*D)-L*M < F)
    (fhi : F ≤ (if flip then L-1-top else top-L*D))
    (form : F = (if flip then -C-L*D else C) - L*Z) :
    0 ≤ Z ∧ Z < M := by
  have lower : 0 < L*(Z+1) := by
    cases flip <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> nlinarith
  have upper : L*Z < L*M := by
    cases flip <;> simp only [Bool.false_eq_true, if_false, if_true] at * <;> nlinarith
  have := pos_of_mul_pos_right lower lp.le
  exact ⟨by omega, lt_of_mul_lt_mul_left upper lp.le⟩

/-- A negative trace found on a reflected row after the digit at 11 failed. -/
theorem control :
    Nat.Prime 52310057 ∧ Nat.Prime 57420053 ∧
    52310057*57420053 = 3003646245373021 ∧ 52310057%385=107 ∧
    11*(52310057:ℤ)-11*57420053 = -1002478356+24*385^2*266 ∧
    11*(52310057:ℤ)-11*57420053 = -(-317317044+24*385^2*105) := by
  refine ⟨?_,?_,?_⟩
  · norm_num
  · norm_num
  · decide +kernel

end PrimeFactors.TiltedDirect
