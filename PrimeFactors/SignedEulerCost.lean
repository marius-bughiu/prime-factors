import PrimeFactors.SignedEulerSamples
import PrimeFactors.FourierAccess
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace PrimeFactors.SignedEulerCost
open Real DirichletCharacter

private theorem induced_coeff {m N : ℕ} [NeZero m] [NeZero (m*N)]
    (χ : DirichletCharacter ℂ m) (k : ℕ) :
    changeLevel (show m∣m*N from dvd_mul_right ..) χ (k:ZMod (m*N)) =
      if k.Coprime N then χ k else 0 := by
  let h : m∣m*N := dvd_mul_right ..
  by_cases cop : k.Coprime (m*N)
  · obtain ⟨_,right⟩ := Nat.coprime_mul_iff_right.mp cop
    have hu := (ZMod.isUnit_iff_coprime ..).mpr cop
    have eq := changeLevel_eq_cast_of_dvd χ h hu.unit
    rw [hu.unit_spec, ZMod.cast_natCast h] at eq
    simpa only [if_pos right] using eq
  · have nu : ¬IsUnit (k:ZMod (m*N)) := fun hu => cop ((ZMod.isUnit_iff_coprime ..).mp hu)
    rw [MulChar.map_nonunit _ nu]
    split_ifs with right
    · have low : ¬IsUnit (k:ZMod m) := fun hu =>
        cop (Nat.coprime_mul_iff_right.mpr ⟨(ZMod.isUnit_iff_coprime ..).mp hu,right⟩)
      rw [MulChar.map_nonunit _ low]
    · rfl

private theorem scaled {M a b : ℕ} [NeZero M] [NeZero a] [NeZero b]
    (sz : M=a*b) (x : ZMod a) (k : ℕ) :
    ZMod.stdAddChar (-((↑(b*x.val : ℕ) : ZMod M)*(k:ZMod M))) =
      ZMod.stdAddChar (-(x*(k : ZMod a))) := by
  rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv]
  congr 1
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  simp only [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  rw [sz]
  push_cast
  have ha : (a:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne a)
  have hb : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  field_simp
  ring

/-- At every Fourier index the induced transform is the base transform
times the transform of the principal mask and the fixed sign χ(N). -/
theorem induced_dft {m N : ℕ} [NeZero m] [NeZero N] [NeZero (m*N)]
    (χ : DirichletCharacter ℂ m) (cop : m.Coprime N) (k : ℕ) :
    ZMod.dft (fun j => changeLevel (show m∣m*N from dvd_mul_right ..) χ j) (k:ZMod (m*N)) =
    χ N * (ZMod.dft (fun j => χ j) (k:ZMod m) *
      ZMod.dft (fun j => (1 : DirichletCharacter ℂ N) j) (k:ZMod N)) := by
  classical
  let f (z : ZMod m × ZMod N) : ZMod (m*N) := ↑(N*z.1.val + m*z.2.val : ℕ)
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩
    intro x y he
    have left := congrArg (ZMod.castHom (show m∣m*N from dvd_mul_right ..) (ZMod m)) he
    have right := congrArg (ZMod.castHom (show N∣m*N from dvd_mul_left ..) (ZMod N)) he
    simp only [f,map_natCast] at left right
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_self,zero_mul,add_zero,zero_add] at left right
    exact Prod.ext (((ZMod.isUnit_iff_coprime ..).mpr cop.symm).mul_left_cancel left)
      (((ZMod.isUnit_iff_coprime ..).mpr cop).mul_left_cancel right)
  let A (x : ZMod m) := ZMod.stdAddChar (-(x*(k : ZMod m))) * χ x
  let B (y : ZMod N) := ZMod.stdAddChar (-(y*(k : ZMod N))) * (1 : DirichletCharacter ℂ N) y
  let C (z : ZMod (m*N)) := ZMod.stdAddChar (-(z*(k : ZMod (m*N)))) *
    changeLevel (show m∣m*N from dvd_mul_right ..) χ z
  have term (z : ZMod m × ZMod N) : χ N * (A z.1 * B z.2) = C (f z) := by
    have cp : (N*z.1.val + m*z.2.val).Coprime N ↔ IsUnit z.2 := by
      rw [add_comm,Nat.coprime_add_mul_left_left,Nat.coprime_mul_iff_left,
        and_iff_right cop,← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    dsimp only [A,B,C,f]
    simp only [induced_coeff,cp]
    rw [Nat.cast_add,add_mul,neg_add,AddChar.map_add_eq_mul,
      scaled (show m*N=m*N from rfl), scaled (Nat.mul_comm m N)]
    by_cases h : IsUnit z.2
    · rw [if_pos h,MulChar.one_apply h]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,ZMod.natCast_zmod_val,
        zero_mul,add_zero,map_mul]
      ring
    · rw [if_neg h,MulChar.map_nonunit _ h]
      ring
  simp only [ZMod.dft_apply, smul_eq_mul]
  change (∑ z, C z) = χ N * ((∑ x, A x) * ∑ y, B y)
  rw [← Fintype.sum_bijective f bij _ C term,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]


/-- The two choices are the direct coefficient table (false) and mathlib's
negative-sign Fourier transform (true). The weights can depend on the input. -/
noncomputable def weighted {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (dual : Bool) (S : Finset ℕ) (w : ℕ → ℂ) : ℂ :=
  ∑ k ∈ S, w k * (if dual then ZMod.dft (fun j => χ j) (k:ZMod m) else χ k)

/-- All weights can be arbitrary complex numbers, provided the same weights
are used at both levels. The support need not consist of consecutive indices. -/
theorem matched {m p q : ℕ} [NeZero m] [NeZero (p*q)] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (sign : χ (↑(p*q : ℕ)) = -1) (dual : Bool) {S : Finset ℕ}
    (clean : ∀ k ∈ S, k.Coprime (p*q)) (w : ℕ → ℂ) :
    weighted (changeLevel (show m∣m*(p*q) from dvd_mul_right ..) χ) dual S w =
      (if dual then -1 else 1) * weighted χ dual S w := by
  have cop : m.Coprime (p*q) := by
    refine Nat.Coprime.symm ((ZMod.isUnit_iff_coprime ..).mp ?_)
    by_contra ht
    rw [MulChar.map_nonunit _ ht] at sign
    norm_num at sign
  unfold weighted
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨pc,qc⟩ := Nat.coprime_mul_iff_right.mp (clean k hk)
  cases dual
  · simp [induced_coeff,clean k hk]
  · simp only [↓reduceIte, induced_dft χ cop,principal_dft_at_nat hp hq different,
      if_neg (hp.coprime_iff_not_dvd.mp pc.symm),if_neg (hq.coprime_iff_not_dvd.mp qc.symm),sign]
    ring

noncomputable def wave (c : ℝ) := Complex.exp ((c:ℂ)*Complex.I)

/-- A reflected ratio uses the quotient of the two level powers, N^(-it),
written in terms of the public phase c=t log N/2. -/
noncomputable def estimate {m N : ℕ} [NeZero m] [NeZero (m*N)]
    (χ : DirichletCharacter ℂ m) (dual : Bool) (S : Finset ℕ)
    (w : ℕ → ℂ) (c : ℝ) : ℝ :=
  let η := changeLevel (show m∣m*N from dvd_mul_right ..) χ
  let ratio := weighted η dual S w / weighted χ dual S w
  sin c - (wave c * ((if dual then wave (-2*c) else 1) * ratio)).im / 2

theorem estimate_eq {m p q : ℕ} [NeZero m] [NeZero (p*q)] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (sign : χ (↑(p*q : ℕ)) = -1) (dual : Bool) {S : Finset ℕ}
    (clean : ∀ k ∈ S, k.Coprime (p*q)) (w : ℕ → ℂ)
    (nz : weighted χ dual S w ≠ 0) (c : ℝ) :
    estimate (N:=p*q) χ dual S w c = sin c/2 := by
  unfold estimate
  dsimp only
  rw [matched χ hp hq different sign dual clean w, mul_div_cancel_right₀ _ nz]
  cases dual
  · simp [wave]
    ring
  · have rot : wave c * wave (-2*c) = wave (-c) := by
      unfold wave
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    change sin c - (wave c * (wave (-2*c) * (-1))).im / 2 = _
    have im (x : ℝ) : (wave x).im = sin x := by simp [wave]
    rw [mul_neg_one, mul_neg,rot,Complex.neg_im,im,Real.sin_neg,neg_neg]
    ring


/-- Two readings obtained by keeping only the common coefficient sequence
cannot be accurate simultaneously unless the public phase is near a sine zero. -/
theorem pair_error {u c E : ℝ} (one : |sin u - sin c/2| ≤ E)
    (two : |sin (2*u) - sin (2*c)/2| ≤ E) : |sin c|^3 ≤ 10*E := by
  rw [sin_two_mul, sin_two_mul, show 2*sin c*cos c/2 = sin c*cos c by ring] at two
  have step : |sin c*(cos u-cos c)| ≤ 3*E := by
    rw [show sin c*(cos u-cos c) =
      (2*sin u*cos u-sin c*cos c) + -(2*(sin u-sin c/2)*cos u) by ring]
    apply (abs_add_le ..).trans
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left one (by norm_num : (0:ℝ)≤2))
      (abs_cos_le_one u) (abs_nonneg _) (by linarith [(abs_nonneg _).trans one])
    linarith
  have a : |sin c*(cos u-cos c)*(cos u+cos c)| ≤ 6*E := by
    rw [abs_mul]
    have h := mul_le_mul step ((abs_add_le ..).trans
      (add_le_add (abs_cos_le_one u) (abs_cos_le_one c)))
      (abs_nonneg _) (by linarith [(abs_nonneg _).trans one])
    linarith
  have b : |sin c*(sin u-sin c/2)*(sin u+sin c/2)| ≤ 3/2*E := by
    rw [abs_mul,abs_mul]
    have hb : |sin c/2| ≤ 1/2 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (abs_sin_le_one c) (by norm_num)
    have h := mul_le_mul (mul_le_mul (abs_sin_le_one c) one (abs_nonneg _) zero_le_one)
      ((abs_add_le ..).trans (add_le_add (abs_sin_le_one u) hb))
      (abs_nonneg _) (by linarith [(abs_nonneg _).trans one])
    linarith
  have t := (abs_add_le ..).trans (add_le_add a b)
  rw [show sin c*(cos u-cos c)*(cos u+cos c) +
      sin c*(sin u-sin c/2)*(sin u+sin c/2) = 3/4 * sin c^3 by
        linear_combination sin c * (sin_sq_add_cos_sq u) - sin c * (sin_sq_add_cos_sq c),
      abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<3/4)] at t
  linarith

/-- The first center for every 2048-bit integer lies just below 113 full turns. -/
theorem public_phase {N : ℕ} (lo : 2^2047 ≤ N) (hi : N < 2^2048) :
    1/5 ≤ |sin (log N/2)| := by
  have l : (2:ℝ)^2047 ≤ N := by exact_mod_cast lo
  have h : (N:ℝ) < 2^2048 := by exact_mod_cast hi
  have ll := log_le_log (by positivity) l
  have hh := log_lt_log (by exact (by positivity : 0 < (2:ℝ)^2047).trans_le l) h
  rw [log_pow] at ll hh
  norm_num only [Nat.cast_ofNat] at ll hh
  have lb : 21/100 ≤ (113:ℕ)*(2*π)-log N/2 := by
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_lt_d9,pi_gt_d6]
  have ub : (113:ℕ)*(2*π)-log N/2 ≤ π/2 := by
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9,pi_lt_d6]
  have s := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos] : -(π/2) ≤ 21/100) ub lb
  rw [sin_nat_mul_two_pi_sub] at s
  apply le_trans _ (neg_le_abs _)
  linarith [sin_gt_sub_cube (by norm_num : (0:ℝ)<21/100) (by norm_num)]

/-- This lower bound does not require the unknown phase to be small. -/
theorem obstruction_2048 {N : ℕ} (lo : 2^2047 ≤ N) (hi : N < 2^2048) (u : ℝ) :
    1/1250 ≤ max |sin u - sin (log N/2)/2| |sin (2*u)-sin (2*(log N/2))/2| := by
  have h := pair_error (u:=u) (c:=log N/2)
    (le_max_left _ |sin (2*u)-sin (2*(log N/2))/2|) (le_max_right ..)
  have hl := pow_le_pow_left₀ (by norm_num) (public_phase lo hi) 3
  linarith


/-- On the 2048-bit range at least one of the first two signed readings incurs
this error. Each height can independently choose its weights, support and side. -/
theorem matched_error_2048 {m p q : ℕ} [NeZero m] [NeZero (p*q)] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (nonprincipal : χ ≠ 1) (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (plus : χ p = 1) (minus : χ q = -1) (lo : 2^2047 ≤ p*q) (hi : p*q < 2^2048)
    {d₁ d₂ : Bool} {S₁ S₂ : Finset ℕ} {w₁ w₂ : ℕ → ℂ}
    (clean₁ : ∀ k ∈ S₁, k.Coprime (p*q)) (clean₂ : ∀ k ∈ S₂, k.Coprime (p*q))
    (nz₁ : weighted χ d₁ S₁ w₁ ≠ 0) (nz₂ : weighted χ d₂ S₂ w₂ ≠ 0) :
    1/1250 ≤ max
      |SignedEulerSamples.sample χ (p*q) 1 - estimate (N:=p*q) χ d₁ S₁ w₁ (log ↑(p*q : ℕ)/2)|
      |SignedEulerSamples.sample χ (p*q) 2 - estimate (N:=p*q) χ d₂ S₂ w₂ (2*(log ↑(p*q : ℕ)/2))| := by
  have sign : χ (↑(p*q : ℕ)) = -1 := by rw [Nat.cast_mul,map_mul,plus,minus,one_mul]
  rw [SignedEulerSamples.sample_eq χ primitive realCharacter nonprincipal hp hq different
        plus minus (show (0:ℝ)<1 by norm_num),
      SignedEulerSamples.sample_eq χ primitive realCharacter nonprincipal hp hq different
        plus minus (show (0:ℝ)<2 by norm_num),
      estimate_eq χ hp hq different sign d₁ clean₁ w₁ nz₁,
      estimate_eq χ hp hq different sign d₂ clean₂ w₂ nz₂, one_mul]
  exact obstruction_2048 lo hi _


private noncomputable def kernel (parity s : ℂ) : ℂ :=
  (2 * (π:ℂ)) ^ (-s) * Complex.Gamma s *
  (Complex.exp (π * Complex.I * s / 2) + Complex.exp (-π * Complex.I * s / 2) * parity)

private theorem reflect {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {z : ℂ} (nz : z.im ≠ 0) :
    LFunction χ z = (m:ℂ)^(-z) * kernel (χ (-1)) (1-z) *
      ZMod.LFunction (ZMod.dft (fun j => χ j)) (1-z) := by
  have nneg (n : ℕ) : 1-z ≠ -(n:ℂ) := by
    intro h
    apply nz
    simpa using congrArg Complex.im h
  have no : 1-z ≠ 1 := by
    intro h
    apply nz
    simpa using congrArg Complex.im h
  have parity : (fun x => χ (-x)) = (χ (-1)) • (fun x => χ x) := by
    funext x
    simp only [Pi.smul_apply,smul_eq_mul,← map_mul,neg_one_mul]
  have scal (a : ℂ) (Φ : ZMod m → ℂ) :
      ZMod.LFunction (a • Φ) (1-z) = a * ZMod.LFunction Φ (1-z) := by
    simp only [ZMod.LFunction,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    ring
  have h := ZMod.LFunction_one_sub (fun x => χ x) nneg (.inr no)
  rw [sub_sub_cancel, parity, map_smul, scal, show 1 - z - 1 = -z by ring] at h
  unfold LFunction kernel
  rw [h]
  ring

/-- Exact dual formula including the quotient of the level powers. The
Archimedean factors cancel because the two characters agree at minus one. -/
theorem reflected_ratio {m N : ℕ} [NeZero m] [NeZero N] [NeZero (m*N)]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    {t : ℝ} (ht : 0 < t) :
    let η := changeLevel (show m∣m*N from dvd_mul_right ..) χ
    let z := (t:ℂ)*Complex.I
    LFunction η z / LFunction χ z =
      wave (-2*(t*log N/2)) * (ZMod.LFunction (ZMod.dft (fun j => η j)) (1-z) /
        ZMod.LFunction (ZMod.dft (fun j => χ j)) (1-z)) := by
  let η := changeLevel (show m∣m*N from dvd_mul_right ..) χ
  let z := (t:ℂ)*Complex.I
  have parity : η (-1) = χ (-1) := by
    let h : m∣m*N := dvd_mul_right ..
    have hc := changeLevel_eq_cast_of_dvd χ h (-1)
    rw [Units.val_neg,Units.val_one,ZMod.cast_neg h,ZMod.cast_one h] at hc
    exact hc
  have nz : z.im ≠ 0 := by simpa [z] using ht.ne'
  have nzχ : LFunction χ z ≠ 0 :=
    OppositeEulerBoundary.boundary_nonzero χ primitive realCharacter ht.ne'
  have split : ((m*N:ℕ):ℂ)^(-z) = wave (-2*(t*log N/2)) * (m:ℂ)^(-z) := by
    have hc : ((m*N:ℕ):ℂ)^(-z) = (m:ℂ)^(-z)*(N:ℂ)^(-z) := by
      simpa using Complex.mul_cpow_ofReal_nonneg (by positivity : 0 ≤ (m:ℝ))
        (by positivity : 0 ≤ (N:ℝ)) (-z)
    rw [hc,mul_comm]
    congr 1
    unfold wave z
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N)),
      ← Complex.natCast_log]
    push_cast
    congr 1
    ring
  rw [reflect χ nz] at nzχ
  have k := left_ne_zero_of_mul nzχ
  dsimp only
  rw [reflect η nz, reflect χ nz, parity, split, mul_assoc, mul_assoc]
  rw [mul_div_assoc, ← mul_assoc ((m:ℂ)^(-z)) (kernel (χ (-1)) (1-z)), mul_div_mul_left _ _ k]


/-- For supports strictly between zero and N, success at the prescribed
accuracy forces an explicitly present index that gives a proper divisor. -/
theorem witness_2048 {m p q : ℕ} [NeZero m] [NeZero (p*q)] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (primitive : χ.IsPrimitive) (realCharacter : χ⁻¹ = χ)
    (nonprincipal : χ ≠ 1) (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (plus : χ p = 1) (minus : χ q = -1) (lo : 2^2047 ≤ p*q) (hi : p*q < 2^2048)
    {d₁ d₂ : Bool} {S₁ S₂ : Finset ℕ} {w₁ w₂ : ℕ → ℂ}
    (inside : ∀ k ∈ S₁ ∪ S₂, 0 < k ∧ k < p*q)
    (nz₁ : weighted χ d₁ S₁ w₁ ≠ 0) (nz₂ : weighted χ d₂ S₂ w₂ ≠ 0)
    (accurate : max
      |SignedEulerSamples.sample χ (p*q) 1 - estimate (N:=p*q) χ d₁ S₁ w₁ (log ↑(p*q : ℕ)/2)|
      |SignedEulerSamples.sample χ (p*q) 2 - estimate (N:=p*q) χ d₂ S₂ w₂ (2*(log ↑(p*q : ℕ)/2))|
        ≤ 1/524288) :
    ∃ k ∈ S₁ ∪ S₂, min p q ≤ k ∧ 1 < k.gcd (p*q) ∧ k.gcd (p*q) < p*q := by
  have bad : ¬ ∀ k ∈ S₁ ∪ S₂, k.Coprime (p*q) := by
    intro clean
    have low := matched_error_2048 χ primitive realCharacter nonprincipal hp hq different
      plus minus lo hi (fun k hk => clean k (Finset.mem_union_left _ hk))
      (fun k hk => clean k (Finset.mem_union_right _ hk)) nz₁ nz₂
    exact not_le_of_gt (by norm_num : (1:ℝ)/524288 < 1/1250) (low.trans accurate)
  push_neg at bad
  obtain ⟨k,hk,nc⟩ := bad
  obtain ⟨pos,lt⟩ := inside k hk
  refine ⟨k,hk,?_,?_,(Nat.le_of_dvd pos (Nat.gcd_dvd_left k (p*q))).trans_lt lt⟩
  · by_contra! h
    have cop {r : ℕ} (hr : r.Prime) (small : k < r) : k.Coprime r :=
      (hr.coprime_iff_not_dvd.mpr fun d => not_le_of_gt small (Nat.le_of_dvd pos d)).symm
    exact nc (Nat.coprime_mul_iff_right.mpr
      ⟨cop hp (h.trans_le (min_le_left ..)),cop hq (h.trans_le (min_le_right ..))⟩)
  · change k.gcd (p*q) ≠ 1 at nc
    have dp := Nat.gcd_pos_of_pos_left (p*q) pos
    omega


/-- The denominator may instead be obtained separately. -/
noncomputable def independent {m N : ℕ} [NeZero m] [NeZero (m*N)]
    (χ : DirichletCharacter ℂ m) (dual : Bool) (S : Finset ℕ)
    (w : ℕ → ℂ) (c : ℝ) (D : ℂ) : ℝ :=
  let η := changeLevel (show m∣m*N from dvd_mul_right ..) χ
  sin c - (wave c * ((if dual then wave (-2*c) else 1) * (weighted η dual S w / D))).im / 2

/-- A relative bound on the discrepancy from an independent nonzero
denominator gives an absolute bound on the shift of the signed reading. -/
theorem independent_close {m p q : ℕ} [NeZero m] [NeZero (p*q)] [NeZero (m*(p*q))]
    (χ : DirichletCharacter ℂ m) (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (sign : χ (↑(p*q : ℕ)) = -1) (dual : Bool) {S : Finset ℕ}
    (clean : ∀ k ∈ S, k.Coprime (p*q)) (w : ℕ → ℂ) {D : ℂ} (nz : D ≠ 0)
    (close : ‖weighted χ dual S w - D‖ ≤ ‖D‖/1024) (c : ℝ) :
    |independent (N:=p*q) χ dual S w c D - sin c/2| ≤ 1/2048 := by
  have pos := norm_pos_iff.mpr nz
  have base : weighted χ dual S w ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg] at close
    linarith
  have wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave]
  let F : ℂ := if dual then wave (-2*c) else 1
  let a : ℂ := if dual then -1 else 1
  have hf : ‖F‖ = 1 := by cases dual <;> simp [F,wave_norm]
  have ha : ‖a‖ = 1 := by cases dual <;> simp [a]
  let b := weighted χ dual S w
  have err : ‖a*b/D-a*b/b‖ ≤ 1/1024 := by
    rw [mul_div_cancel_right₀ _ base, show a*b/D-a = a*((b-D)/D) by field_simp; ring,
      norm_mul,ha,one_mul,norm_div]
    exact (div_le_iff₀ pos).mpr (by dsimp only [b]; linarith)
  rw [← estimate_eq χ hp hq different sign dual clean w base c]
  unfold independent estimate
  dsimp only
  rw [matched χ hp hq different sign dual clean w]
  change |(sin c - (wave c*(F*(a*b/D))).im/2) - (sin c - (wave c*(F*(a*b/b))).im/2)| ≤ _
  rw [show (sin c - (wave c*(F*(a*b/D))).im/2) - (sin c - (wave c*(F*(a*b/b))).im/2) =
      -(wave c*(F*(a*b/D-a*b/b))).im/2 by rw [mul_sub,mul_sub,Complex.sub_im]; ring,
      abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Complex.abs_im_le_norm (wave c*(F*(a*b/D-a*b/b)))
  rw [norm_mul,norm_mul,wave_norm,hf,one_mul,one_mul] at h
  linarith

theorem robust_error_2048 {N : ℕ} (lo : 2^2047 ≤ N) (hi : N < 2^2048)
    (u : ℝ) {y₁ y₂ : ℝ}
    (h₁ : |y₁ - sin (log N/2)/2| ≤ 1/2048)
    (h₂ : |y₂ - sin (2*(log N/2))/2| ≤ 1/2048) :
    1/524288 < max |sin u - y₁| |sin (2*u)-y₂| := by
  by_contra! h
  obtain ⟨a,b⟩ := max_le_iff.mp h
  have top := max_le ((abs_sub_le ..).trans (add_le_add a h₁))
    ((abs_sub_le ..).trans (add_le_add b h₂))
  exact not_le_of_gt (by norm_num : (1:ℝ)/524288+1/2048 < 1/1250)
    ((obstruction_2048 lo hi u).trans top)

end PrimeFactors.SignedEulerCost
