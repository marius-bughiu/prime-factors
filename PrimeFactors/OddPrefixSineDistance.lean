import PrimeFactors.OddPrefixSineWave
import PrimeFactors.OddPrimePrefixRecovery

/-! # A positive relative distance for the odd-prime complete parity grid -/

namespace PrimeFactors.OddPrefixSineDistance
open Finset OddPrefixSineWave OddPrefixShiftKernel

private def plus {K : Type*} [Ring K] (a b c e : K) : Fin 8 → K :=
  ![a+b+c+e,a+b-c-e,a-b+c-e,a-b-c+e,-(a+b+c+e),-(a+b-c-e),-(a-b+c-e),-(a-b-c+e)]

private def minus {K : Type*} [Ring K] (a b c e : K) : Fin 8 → K :=
  ![a+b+c-e,a+b-c+e,a-b+c+e,a-b-c-e,-(a+b+c-e),-(a+b-c+e),-(a-b+c+e),-(a-b-c-e)]

/-- No positive-coefficient Fourier frequency can be zero for inequivalent
pairs of equal product. This argument only needs an integral domain. -/
private theorem nonzero_plus {K : Type*} [CommRing K] [IsDomain K] {a b c e : K}
    (prod : a*b = c*e) (distinct : ¬Equivalent a b c e) : ∀i, plus a b c e i≠0 := by
  have n0 : a+b+c+e≠0 := by
    intro z
    have root : (a+c)*(a+e)=0 := by linear_combination a*z-prod
    rcases mul_eq_zero.mp root with v|v
    · exact distinct (Or.inr (Or.inr (Or.inl ⟨eq_neg_iff_add_eq_zero.mpr v,by linear_combination z-v⟩)))
    · exact distinct (Or.inr (Or.inr (Or.inr ⟨eq_neg_iff_add_eq_zero.mpr v,by linear_combination z-v⟩)))
  have n1 : a+b-c-e≠0 := by
    intro z
    have root : (a-c)*(a-e)=0 := by linear_combination a*z-prod
    rcases mul_eq_zero.mp root with v|v
    · exact distinct (Or.inl ⟨sub_eq_zero.mp v,by linear_combination z-v⟩)
    · exact distinct (Or.inr (Or.inl ⟨sub_eq_zero.mp v,by linear_combination z-v⟩))
  have n2 : a-b+c-e≠0 := by
    intro z
    have root : (a-e)*(a+c)=0 := by linear_combination a*z+prod
    rcases mul_eq_zero.mp root with v|v
    · exact distinct (Or.inr (Or.inl ⟨sub_eq_zero.mp v,by linear_combination v-z⟩))
    · exact distinct (Or.inr (Or.inr (Or.inl ⟨eq_neg_iff_add_eq_zero.mpr v,by linear_combination v-z⟩)))
  have n3 : a-b-c+e≠0 := by
    intro z
    have root : (a-c)*(a+e)=0 := by linear_combination a*z+prod
    rcases mul_eq_zero.mp root with v|v
    · exact distinct (Or.inl ⟨sub_eq_zero.mp v,by linear_combination v-z⟩)
    · exact distinct (Or.inr (Or.inr (Or.inr ⟨eq_neg_iff_add_eq_zero.mpr v,by linear_combination v-z⟩)))
  intro i
  fin_cases i <;> first | exact n0 | exact n1 | exact n2 | exact n3 |
    exact neg_ne_zero.mpr n0 | exact neg_ne_zero.mpr n1 | exact neg_ne_zero.mpr n2 | exact neg_ne_zero.mpr n3

private noncomputable def tally {l : ℕ} (f : Fin 8 → ZMod l) (k : ZMod l) : ℤ :=
  ∑ i, if f i=k then 1 else 0

private theorem collection {l : ℕ} [NeZero l] (f : Fin 8 → ZMod l) (v : ZMod l → ℂ) :
    ∑ k : ZMod l, (tally f k : ℂ)*v k = ∑ i, v (f i) := by
  classical
  simp only [tally,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

private noncomputable def coefficient {l : ℕ} (a b c e k : ZMod l) : ℤ :=
  tally (plus a b c e) k - tally (minus a b c e) k

private noncomputable def wave {l : ℕ} [NeZero l] (t k : ZMod l) : ℂ :=
  ZMod.stdAddChar (t*k)

private theorem add_wave {l : ℕ} [NeZero l] (x a b : ZMod l) :
    wave x (a+b)=wave x a*wave x b := by simp [wave,mul_add,AddChar.map_add_eq_mul]

private theorem expansion {l : ℕ} [NeZero l] (a b c e t : ZMod l) :
    (16:ℂ)*(signal a b c e t : ℂ) = ∑ k, (coefficient a b c e k : ℂ)*wave t k := by
  simp only [coefficient,Int.cast_sub,sub_mul,sum_sub_distrib,collection]
  simp only [Fin.sum_univ_succ,Fin.zero_eta,Fin.succ_zero_eq_one,Fin.isValue,Fin.reduceFinMk,
    plus,minus,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_unique,Fin.default_eq_zero,
    Finset.sum_singleton,Finset.sum_empty,Finset.univ_eq_empty,add_zero]
  let z (x : ZMod l) := wave t x-wave t (-x)
  have ex (x : ZMod l) : z x=2*Complex.I*(sine (t*x):ℂ) := by
    simpa only [z,wave,mul_neg] using difference (t*x)
  calc
    _ = z a*z b*z c*z e := by
      simp only [ex,signal,Complex.ofReal_mul]
      linear_combination (norm := ring_nf) -16*(sine (t*a):ℂ)*(sine (t*b):ℂ)*(sine (t*c):ℂ)*(sine (t*e):ℂ)*
        (congrArg (·^2) Complex.I_sq)
    _ = _ := by
      simp only [z,sub_eq_add_neg,neg_add,neg_neg,add_wave]
      ring

private theorem extract {l : ℕ} [NeZero l] (a b c e k : ZMod l) :
    ∑ t : ZMod l, (16*(signal a b c e t : ℂ))*wave t (-k) = (l : ℂ)*(coefficient a b c e k : ℂ) := by
  simp_rw [expansion,sum_mul,mul_assoc,←add_wave]
  rw [sum_comm]
  simp only [←mul_sum,wave,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l),ZMod.card,
    add_neg_eq_zero,mul_ite,mul_zero]
  simp [mul_comm]

private theorem transfer_distinct {l : ℕ} (a b c e : (ZMod l)ˣ) (distinct : ¬Equivalent a b c e) :
    ¬Equivalent a.val b.val c.val e.val := by
  intro eq
  apply distinct
  rcases eq with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨Units.ext x,Units.ext y⟩
  · exact Or.inr (Or.inl ⟨Units.ext x,Units.ext y⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Units.ext x,Units.ext y⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨Units.ext x,Units.ext y⟩))

/-- The signed mean is nonpositive. Only negative frequencies may survive
at zero, since an even-sign additive relation would identify the two pairs. -/
theorem signed_sum {l : ℕ} [Fact l.Prime] (a b c e : (ZMod l)ˣ) (prod : a*b=c*e)
    (distinct : ¬Equivalent a b c e) :
    ∑ t : ZMod l, 16*signal a.val b.val c.val e.val t ≤ 0 := by
  classical
  have ne:=nonzero_plus (congrArg Units.val prod : a.val*b.val=c.val*e.val) (transfer_distinct a b c e distinct)
  have coeff : coefficient a.val b.val c.val e.val 0 ≤ 0 := by
    simp only [coefficient,tally,if_neg (ne _),sum_const_zero,zero_sub,neg_nonpos]
    exact sum_nonneg (fun _ _=>by split <;> decide)
  have mean : ∑ t : ZMod l,16*signal a.val b.val c.val e.val t =
      (l:ℝ)*(coefficient a.val b.val c.val e.val 0:ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    simpa only [wave,neg_zero,mul_zero,AddChar.map_zero_eq_one,mul_one] using extract a.val b.val c.val e.val 0
  rw [mean]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by exact_mod_cast coeff)

private theorem abs_mass {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ) :
    (l:ℝ) ≤ ∑ t : ZMod l, |16*signal a.val b.val c.val e.val t| := by
  classical
  have nz : signal a.val b.val c.val e.val 1≠0 := by
    simp only [signal,one_mul,mul_ne_zero_iff]
    exact ⟨⟨⟨sine_ne_zero lo a.ne_zero,sine_ne_zero lo b.ne_zero⟩,sine_ne_zero lo c.ne_zero⟩,sine_ne_zero lo e.ne_zero⟩
  obtain ⟨k,ck⟩ : ∃k,coefficient a.val b.val c.val e.val k≠0 := by
    by_contra! h
    have eq:=expansion a.val b.val c.val e.val 1
    simp [h,nz] at eq
  let C:=coefficient a.val b.val c.val e.val k
  have mag : (1:ℤ)≤|C| := by
    change C≠0 at ck
    rcases lt_or_gt_of_ne ck with neg|pos
    · rw [abs_of_neg neg]; omega
    · rw [abs_of_pos pos]; omega
  have normC : (1:ℝ)≤‖(C:ℂ)‖ := by
    rw [show (C:ℂ)=((C:ℝ):ℂ) by norm_cast,Complex.norm_real,Real.norm_eq_abs]
    exact_mod_cast mag
  have normW (t u : ZMod l) : ‖wave t u‖=1 := by simp [wave,ZMod.stdAddChar_apply]
  calc
    (l:ℝ) ≤ (l:ℝ)*‖(C:ℂ)‖ := le_mul_of_one_le_right (by positivity) normC
    _ = ‖(l:ℂ)*(C:ℂ)‖ := by simp [norm_mul]
    _ = ‖∑ t : ZMod l, (16*(signal a.val b.val c.val e.val t : ℂ))*wave t (-k)‖ :=
      congrArg norm (extract ..).symm
    _ ≤ _ := (norm_sum_le ..).trans_eq (by
      apply sum_congr rfl
      intro t _
      simp only [norm_mul,normW,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      norm_num)

private theorem negative_dominates (y : ℝ) (hy : |y|≤1) :
    |16*y|≤32*(if y<0 then (1:ℝ) else 0)+16*y := by
  by_cases z : y<0
  · rw [if_pos z,abs_of_neg (by linarith : 16*y<0)]
    linarith [(abs_le.mp hy).1]
  · rw [if_neg z,abs_of_nonneg (by linarith : 0≤16*y)]
    ring_nf
    rfl

/-- At least one of the integer Fourier coefficients of the nonzero
sixteen-term expansion has magnitude one or more. The signed sum has
nonpositive mean. Together they give at least l/32 negative complete sites. -/
theorem negative_count {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ)
    (prod : a*b=c*e) (distinct : ¬Equivalent a b c e) :
    l ≤ 32*((univ : Finset (ZMod l)).filter (fun t=>signal a.val b.val c.val e.val t<0)).card := by
  classical
  let P:=signal a.val b.val c.val e.val
  have point (t : ZMod l) := negative_dominates (P t) (signal_le_one ..)
  have bound:= (abs_mass lo a b c e).trans (sum_le_sum (fun t _=>point t))
  have mu:=signed_sum a b c e prod distinct
  change (∑t,16*P t)≤0 at mu
  simp only [sum_add_distrib,←mul_sum] at bound
  have b : (l:ℝ) ≤ 32*(∑t : ZMod l,if P t<0 then (1:ℝ) else 0) := by
    simp only [←mul_sum] at mu
    linarith
  simp only [Finset.sum_boole] at b
  exact_mod_cast b

end PrimeFactors.OddPrefixSineDistance
