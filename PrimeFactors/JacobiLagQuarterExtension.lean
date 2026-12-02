import PrimeFactors.JacobiLagQuarter

/-! # Exact freedom left by the two lag-grid relations

Any rational values on the initial proper quarter extend to the entire grid.
For integer values there is one parity condition at one sixth, when that site
exists. This is a sharpness theorem for the abstract linear relations. -/

namespace PrimeFactors.JacobiLagQuarterExtension

open JacobiLagQuarter

private def remaining (M j : ℕ) := 2*M-((3*j-2*M)+(2*M-3*j))

variable {R : Type*} [AddCommGroup R]

private noncomputable def lower (M : ℕ) (half : R→R) (v : ℕ→R) (j : ℕ) : R :=
  if 0<j ∧ j<M then
    if 2*j≤M then v j
    else if 3*j=2*M then half (v (M-j))
    else v (M-j)-lower M half v (2*M-2*j)
  else 0
termination_by remaining M j
decreasing_by simp only [remaining]; omega

private noncomputable def extend (M : ℕ) (half : R→R) (v : ℕ→R) (j : ℕ) : R :=
  if j≤M then lower M half v j else -lower M half v (2*M-j)

private theorem front (M : ℕ) (half : R→R) (v : ℕ→R) {j : ℕ} (jp : 0<j) (early : 2*j≤M) :
    extend M half v j=v j := by
  rw [extend,if_pos (by omega),lower,if_pos ⟨jp,by omega⟩,if_pos early]

private theorem mirror (M : ℕ) (half : R→R) (v : ℕ→R) {j : ℕ} (jp : 0<j) (end' : j<2*M) :
    extend M half v (2*M-j)= -extend M half v j := by
  by_cases mid : j=M
  · subst j
    rw [show 2*M-M=M by omega,extend,if_pos le_rfl,lower,if_neg (by omega)]
    simp
  by_cases h : j<M
  · rw [extend,if_neg (by omega),show 2*M-(2*M-j)=j by omega,extend,if_pos h.le]
  · rw [extend,if_pos (by omega),extend,if_neg (by omega),neg_neg]

private theorem high (M : ℕ) (half : R→R) (v : ℕ→R)
    (compatible : ∀r,0<r → 3*r=M → half (v r)+half (v r)=v r) {j : ℕ}
    (jp : 0<j) (off : j<M) (late : M<2*j) :
    extend M half v j+extend M half v (2*M-2*j)=extend M half v (M-j) := by
  rw [front _ _ _ (by omega : 0<M-j) (by omega),show extend M half v j=lower M half v j from if_pos off.le]
  by_cases center : 3*j=2*M
  · rw [show 2*M-2*j=j by omega,extend,if_pos off.le,lower,if_pos ⟨jp,off⟩,if_neg (not_le_of_gt late),if_pos center]
    exact compatible (M-j) (by omega) (by omega)
  · rw [show extend M half v (2*M-2*j)=lower M half v (2*M-2*j) from if_pos (by omega),
      lower.eq_1 M half v j,if_pos ⟨jp,off⟩,if_neg (not_le_of_gt late),if_neg center,sub_add_cancel]

private theorem coherent_extension (M : ℕ) (half : R→R) (v : ℕ→R)
    (compatible : ∀r,0<r → 3*r=M → half (v r)+half (v r)=v r) :
    Coherent M (extend M half v) := by
  refine ⟨fun _ h l=>mirror M half v h l,?_⟩
  intro j jp off
  by_cases late : M<2*j
  · exact high M half v compatible jp off late
  by_cases mid : 2*j=M
  · rw [show 2*M-2*j=M by omega,show M-j=j by omega,
      show extend M half v M=0 by rw [extend,if_pos le_rfl,lower,if_neg (by omega)],add_zero]
  · have opposite:=high M half v compatible (by omega : 0<M-j) (by omega) (by omega)
    rw [show 2*M-2*(M-j)=2*j by omega,show M-(M-j)=j by omega] at opposite
    rw [mirror _ _ _ (by omega : 0<2*j) (by omega),←opposite,add_neg_cancel_right]

/-- Every assignment is possible over the rationals. A restriction on fewer
than all first-quarter sites cannot uniquely determine the profile from these
two relations alone. Values at zero and outside the proper grid are free. -/
theorem rational_extension (M : ℕ) (v : ℕ→ℚ) :
    ∃f : ℕ→ℚ, Coherent M f ∧ ∀j,0<j → 2*j≤M → f j=v j := by
  exact ⟨extend M (·/2) v,coherent_extension M _ v (fun _ _ _=>by ring),fun _ h l=>front _ _ _ h l⟩

/-- An integer array has the specified initial quarter exactly when its
one-sixth reading is even, if this site exists. -/
theorem integral_extension (M : ℕ) (v : ℕ→ℤ) :
    (∃f : ℕ→ℤ, Coherent M f ∧ ∀j,0<j → 2*j≤M → f j=v j) ↔
      ∀r,0<r → 3*r=M → Even (v r) := by
  constructor
  · rintro ⟨f,valid,first⟩ r rp eq
    have h:=valid.fold (2*r) (by omega) (by omega)
    rw [show 2*M-2*(2*r)=2*r by omega,show M-2*r=r by omega,first r rp (by omega)] at h
    exact ⟨f (2*r),h.symm⟩
  · intro split
    refine ⟨extend M (·/2) v,coherent_extension M _ v ?_,fun _ h l=>front _ _ _ h l⟩
    intro r hp eq; obtain ⟨a,ha⟩:=split r hp eq
    change v r/2+v r/2=v r
    omega

/-- If two coherent real arrays differ by at most eps on the first quarter,
the entire proper grid differs by at most s·eps whenever 2^s exceeds its
width. This bound refers to errors in the furnished early slopes. -/
theorem stability {M steps : ℕ} {f g : ℕ→ℝ} (hf : Coherent M f) (hg : Coherent M g)
    {eps : ℝ} (ep : 0≤eps) (frontier : ∀j,0<j → 2*j≤M → |f j-g j|≤eps)
    (room : 2*M<2^steps) (mp : 0<M) : ∀j,0<j → j<2*M → |f j-g j|≤steps*eps := by
  let D (j : ℕ):=(3*j-2*M)+(2*M-3*j)
  have recursive (s : ℕ) : ∀j,0<j → j≤M → 2*M < D j*2^s → |f j-g j|≤s*eps := by
    induction s with
    | zero =>
      intro j pos end' impossible
      simp only [pow_zero,mul_one,D] at impossible; omega
    | succ s ih =>
      intro j pos bound long
      by_cases early : 2*j≤M
      · have val:=frontier j pos early
        push_cast
        nlinarith only [val,mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) ep]
      by_cases mid : j=M
      · have a:=hf.reflect j pos (by omega)
        have b:=hg.reflect j pos (by omega)
        rw [show 2*M-j=j by omega] at a b
        rw [show f j-g j=0 by linarith only [a,b],abs_zero]
        positivity
      have off : j<M:=by omega
      have scale : D (2*M-2*j)=2*D j:=by dsimp [D]; omega
      have pass : 2*M<D (2*M-2*j)*2^s:=by
        rw [scale]; rw [pow_succ] at long
        convert long using 1; ring
      have next:=ih (2*M-2*j) (by omega) (by omega) pass
      have fr:=frontier (M-j) (by omega) (by omega)
      have a:=hf.fold j pos off
      have b:=hg.fold j pos off
      have id : f j-g j=(f (M-j)-g (M-j))-(f (2*M-2*j)-g (2*M-2*j)):=by linarith only [a,b]
      rw [id,Nat.cast_succ,add_mul,one_mul]
      exact (abs_sub ..).trans (by linarith only [fr,next])
  have sp : 0<steps:=by
    by_contra! h
    have z : steps=0:=by omega
    simp only [z,pow_zero] at room
    omega
  have above : eps≤steps*eps:=by
    linarith only [mul_le_mul_of_nonneg_right (show (1:ℝ)≤steps by exact_mod_cast sp) ep]
  have low (j : ℕ) (pos : 0<j) (bound : j≤M) : |f j-g j|≤steps*eps:=by
    by_cases zero : 3*j=2*M
    · have off : j<M:=by omega
      have a:=hf.fold j pos off
      have b:=hg.fold j pos off
      rw [show 2*M-2*j=j by omega] at a b
      have fr:=frontier (M-j) (by omega) (by omega)
      have id : f (M-j)-g (M-j)=2*(f j-g j):=by linarith only [a,b]
      rw [id,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at fr
      linarith only [fr,above,ep]
    · have dist : 1≤D j:=by dsimp [D]; omega
      exact recursive steps j pos bound (room.trans_le (by simpa only [one_mul] using Nat.mul_le_mul_right (2^steps) dist))
  intro j pos end'
  by_cases a : j≤M
  · exact low j pos a
  · have eq:=low (2*M-j) (by omega) (by omega)
    rw [hf.reflect j pos end',hg.reflect j pos end',neg_sub_neg,abs_sub_comm] at eq
    exact eq

end PrimeFactors.JacobiLagQuarterExtension
