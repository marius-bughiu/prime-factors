import PrimeFactors.SharpJacobiAbsoluteTail

/-! # Exact mean-square error across endpoint locations

The DC coefficient is kept. Each omitted unit frequency contributes one
reciprocal squared chord to the unnormalized endpoint energy. Nonunits
contribute zero. Orthogonal projection realizes the minimum over the support. -/

namespace PrimeFactors.JacobiPrefixMeanSquare

open Finset JacobiPrefixFourierBudget
open scoped Classical
open private PrimeFactors.DivisorWindowSignal.translate from PrimeFactors.DivisorWindowSignal
open private PrimeFactors.JacobiPrefixFourierBudget.spectral
  PrimeFactors.JacobiPrefixFourierBudget.integer_correlation
  PrimeFactors.JacobiPrefixFourierBudget.ordinary_increment from PrimeFactors.JacobiPrefixFourierBudget

variable {N : ℕ} [NeZero N]

noncomputable def chordWeight (k : ZMod N) : ℝ := (‖1-ZMod.stdAddChar (-k)‖^2)⁻¹

/-- Specify the projection by its actual Fourier coefficients. -/
noncomputable def projection (S : ZMod N→ℂ) (A : Finset (ZMod N)) : ZMod N→ℂ :=
  ZMod.dft.symm (fun k=>if k∈A then ZMod.dft S k else 0)

theorem difference (S : ZMod N→ℂ) (k : ZMod N) :
    ZMod.dft (fun x=>S x-S (x-1)) k=(1-ZMod.stdAddChar (-k))*ZMod.dft S k := by
  change ZMod.dft (S-(fun x=>S (x-1))) k=_
  rw [map_sub,Pi.sub_apply,PrimeFactors.DivisorWindowSignal.translate,one_mul]; ring

private theorem factor (k : ZMod N) (nz : k≠0) : 1-ZMod.stdAddChar (-k)≠0 := by
  intro zero
  have eq : ZMod.stdAddChar (-k)=ZMod.stdAddChar (0:ZMod N) := by
    rw [AddChar.map_zero_eq_one]; exact (sub_eq_zero.mp zero).symm
  exact nz (neg_eq_zero.mp (ZMod.injective_stdAddChar eq))

private theorem gauss {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (k : ZMod (p*q)) :
    ‖ZMod.dft (fun x=>(jacobi (p*q) x:ℂ)) k‖^2=if IsUnit k then ((p*q:ℕ):ℝ) else 0 := by
  let f (x : ZMod (p*q)) : ℂ:=jacobi (p*q) x
  let u (x : ZMod (p*q)) : ℂ:=(1:DirichletCharacter ℂ (p*q)) x
  have equ : correlation f = ZMod.dft u := by
    funext h
    have corr:=PrimeFactors.JacobiPrefixFourierBudget.integer_correlation ne op oq h
    have ram:=principal_dft_at_nat hp.out hq.out ne h.val
    rw [ZMod.natCast_zmod_val] at ram
    simpa [f,correlation,apply_ite] using (congrArg (Int.castRingHom ℂ) corr).trans (by rw [ram]; simp [u,apply_ite])
  have ps:=PrimeFactors.JacobiPrefixFourierBudget.spectral f k
  rw [equ,ZMod.dft_dft] at ps
  change ((p*q:ℕ):ℂ)*u (-k)=_ at ps
  by_cases unit : IsUnit k
  · rw [if_pos unit]
    rw [show u (-k)=1 from MulChar.one_apply unit.neg,mul_one] at ps
    exact_mod_cast ps.symm
  · rw [if_neg unit]
    rw [show u (-k)=0 from MulChar.map_nonunit _ (fun h=>unit (by simpa only [neg_neg] using h.neg)),mul_zero] at ps
    exact_mod_cast ps.symm

/-- Squared Fourier magnitude of an ordinary signed prefix away from DC. -/
theorem prefix_spectrum {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) {k : ZMod (p*q)} (nz : k≠0) :
    ‖ZMod.dft (ordinary (p*q)) k‖^2=
      (p*q:ℕ)*(if IsUnit k then chordWeight k else (0:ℝ)) := by
  have inc:=funext (PrimeFactors.JacobiPrefixFourierBudget.ordinary_increment ne op oq)
  have change':=difference (ordinary (p*q)) k
  rw [inc] at change'
  have mag:=congrArg (fun w : ℂ=>‖w‖^2) change'
  simp only [norm_mul,mul_pow,gauss ne op oq k] at mag
  have pos := pow_ne_zero 2 (norm_ne_zero_iff.mpr (factor k nz))
  split_ifs at mag ⊢ with unit
  · rw [chordWeight,←div_eq_mul_inv]
    apply (eq_div_iff pos).mpr; simpa only [mul_comm] using mag.symm
  · rw [mul_zero]; exact (mul_eq_zero.mp mag.symm).resolve_left pos

theorem projection_energy (S : ZMod N→ℂ) (A : Finset (ZMod N)) :
    (N:ℝ)*∑x,‖S x-projection S A x‖^2=∑k∈Aᶜ,‖ZMod.dft S k‖^2 := by
  have eq:=parseval (S-projection S A)
  change (N:ℝ)*∑x,‖(S-projection S A) x‖^2=_
  rw [←eq]; simp only [map_sub,Pi.sub_apply,projection,LinearEquiv.apply_symm_apply]
  rw [←sum_add_sum_compl A (fun k=>‖ZMod.dft S k-(if k∈A then ZMod.dft S k else 0)‖^2)]
  have hit : ∑k∈A,‖ZMod.dft S k-(if k∈A then ZMod.dft S k else 0)‖^2=0:=
    sum_eq_zero (fun k hk=>by simp [hk])
  rw [hit,zero_add]
  exact sum_congr rfl (fun k hk=>by simp [mem_compl.mp hk])

theorem optimal (S P : ZMod N→ℂ) (A : Finset (ZMod N)) (support : ∀k∉A,ZMod.dft P k=0) :
    ∑x,‖S x-projection S A x‖^2≤∑x,‖S x-P x‖^2 := by
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by exact_mod_cast NeZero.pos N)
  rw [projection_energy]
  have en:=parseval (S-P)
  change _≤(N:ℝ)*∑x,‖(S-P) x‖^2
  rw [←en]
  calc
    _ = ∑k∈Aᶜ,‖ZMod.dft (S-P) k‖^2 := sum_congr rfl (fun k hk=>by simp [support _ (mem_compl.mp hk)])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)

/-- Exact residual energy. Dividing by N gives the mean over the N actual
endpoint locations, with no character, input, or endpoint randomness assumed. -/
theorem exact_tail {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (A : Finset (ZMod (p*q))) (dc : 0∈A) :
    let S:=ordinary (p*q)
    ∑x,‖S x-projection S A x‖^2=∑k∈Aᶜ.filter IsUnit,chordWeight k := by
  let S:=ordinary (p*q)
  apply mul_left_cancel₀ (show ((p*q:ℕ):ℝ)≠0 by exact_mod_cast NeZero.ne (p*q))
  rw [projection_energy,sum_filter,mul_sum]
  apply sum_congr rfl; intro k hk
  have nz : k≠0:=by rintro rfl; exact mem_compl.mp hk dc
  rw [prefix_spectrum ne op oq nz]

end PrimeFactors.JacobiPrefixMeanSquare
