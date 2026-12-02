import PrimeFactors.OddGridWindowedSineMass

/-! # Locating a sum or difference from an incomplete odd grid

The masked transform discards sites outside the observed arc and its reflection.
At least one true frequency is large unless one of the two endings already
belongs to the explicit, short near-zero list. -/

namespace PrimeFactors.OddGridWindowedLocator

open Finset OddPrefixFejerWindow OddPrefixFejerResonance OddPrefixSineWave OddPrefixShiftKernel
open OddGridWindowedSineMass OddGridProfileMultiplicity OddGridSpectralReading
open private PrimeFactors.OddGridSpectralReading.C PrimeFactors.OddGridSpectralReading.cos_sum
  PrimeFactors.OddGridSpectralReading.cos_sub PrimeFactors.OddGridSpectralReading.signs_product
  from PrimeFactors.OddGridSpectralReading
open scoped Classical ComplexConjugate

variable {d : ℕ} [NeZero d]

def seen (J : ℕ) (t : ZMod d) : Prop := (2*t).val≤J ∨ (-(2*t)).val≤J

noncomputable def masked (J L : ℕ) (w : ZMod d→Bit) (t : ZMod d) : ℝ :=
  if seen J t then weight L t*signs w t else 0

noncomputable def peaks (J L : ℕ) (w : ZMod d→Bit) : Finset (ZMod d) :=
  univ.filter (fun k=>(d:ℝ)*L≤8*‖ZMod.dft (fun t=>(masked J L w t:ℂ)) k‖)

private theorem correlation {d : ℕ} [Fact d.Prime] (lo : Odd d) {J L : ℕ} (jp : 0<J) (size : L≤d)
    (room : 4*d≤L*J) (a b : (ZMod d)ˣ) (an : a.val∉offsets d (L-1)) (bn : b.val∉offsets d (L-1)) :
    (d:ℝ)*L≤8*∑t : ZMod d,masked J L (word a b) t*(sine (t*a.val)*sine (t*b.val)) := by
  let f (t : ZMod d):=sine (t*a.val)*sine (t*b.val)
  have each (t : ZMod d) : weight L t*(f t)^2≤masked J L (word a b) t*f t+OddPrefixFejerTailMass.major J t := by
    have V : 0≤weight L t:=by dsimp only [weight]; positivity
    have bound : |f t|≤1 := (abs_mul ..).trans_le ((mul_le_mul (sine_le_one _) (sine_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    have cap : (f t)^2≤|f t| := by
      have m:=mul_nonneg (abs_nonneg (f t)) (sub_nonneg.mpr bound)
      rw [←sq_abs]; nlinarith only [m]
    by_cases keep : seen J t
    · have eq : masked J L (word a b) t*f t=weight L t*|f t| := by
        rw [masked,if_pos keep,mul_assoc]
        exact congrArg (weight L t*·) (PrimeFactors.OddGridSpectralReading.signs_product lo a b t)
      rw [eq]
      exact (mul_le_mul_of_nonneg_left cap V).trans (le_add_of_nonneg_right (OddPrefixFejerTailMass.major_nonneg jp t))
    · have late : J<(2*t).val ∧ J<(-(2*t)).val := by simpa [seen,not_or] using keep
      have charge:=OddPrefixFejerTailMass.outside (L:=L) jp t late.1 late.2
      rw [masked,if_neg keep,zero_mul,zero_add]
      exact (mul_le_mul_of_nonneg_left (cap.trans bound) V).trans (by simpa only [mul_one] using charge)
  have mass:=square_mass lo size a.val b.val an bn
  have cap:=sum_le_sum (s:=univ) (fun t _=>each t)
  rw [sum_add_distrib] at cap
  have jpR : 0<(J:ℝ):=by exact_mod_cast jp
  have dpR : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  have hR : 4*(d:ℝ)≤L*J:=by exact_mod_cast room
  have tail : 8*((d:ℝ)^2/2*(J:ℝ)⁻¹)≤d*L := by
    rw [show 8*((d:ℝ)^2/2*(J:ℝ)⁻¹)=(4*(d:ℝ)^2)/(J:ℝ) by ring,div_le_iff₀ jpR]
    nlinarith only [mul_le_mul_of_nonneg_left hR dpR.le]
  change (d:ℝ)*L≤4*∑t,weight L t*(f t)^2 at mass
  change (d:ℝ)*L≤8*∑t,masked J L (word a b) t*f t
  linarith only [cap,mass,tail,OddPrefixFejerTailMass.total_major (d:=d) lo jp]

private theorem real_part (g : ZMod d→ℝ) (k : ZMod d) :
    ∑t : ZMod d,g t*cosMode (t*k)=(ZMod.dft (fun t=>(g t:ℂ)) k).re := by
  simp only [ZMod.dft_apply,smul_eq_mul,Complex.re_sum,←conjugate,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.conj_re,mul_zero,zero_mul,sub_zero,cosMode,PrimeFactors.OddGridSpectralReading.C,mul_comm]

/-- Observable frequencies suffice whenever the two endings are outside
the known near-zero menu. This includes equal and opposite endings. -/
theorem sum_or_difference {d : ℕ} [Fact d.Prime] (lo : Odd d) {J L : ℕ} (jp : 0<J) (size : L≤d)
    (room : 4*d≤L*J) (a b : (ZMod d)ˣ) (an : a.val∉offsets d (L-1)) (bn : b.val∉offsets d (L-1)) :
    a.val-b.val∈peaks J L (word a b) ∨ a.val+b.val∈peaks J L (word a b) := by
  classical
  let g:=masked J L (word a b)
  let r (k : ZMod d):=∑t : ZMod d,g t*cosMode (t*k)
  have eq : r (a.val-b.val)-r (a.val+b.val)=2*∑t : ZMod d,g t*(sine (t*a.val)*sine (t*b.val)) := by
    dsimp only [r]; rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intro t _
    simp only [mul_sub,mul_add,cosMode,PrimeFactors.OddGridSpectralReading.cos_sub,
      PrimeFactors.OddGridSpectralReading.cos_sum]; ring
  have re (k : ZMod d) : |r k|≤‖ZMod.dft (fun t=>(g t:ℂ)) k‖:=by
    dsimp only [r]; rw [real_part]; exact Complex.abs_re_le_norm _
  by_contra absent
  obtain ⟨neg,pos⟩:=not_or.mp absent
  have miss (k : ZMod d) (out : k∉peaks J L (word a b)) : 8*‖ZMod.dft (fun t=>(g t:ℂ)) k‖<(d:ℝ)*L :=
    lt_of_not_ge (fun high=>out (mem_filter.mpr ⟨mem_univ _,high⟩))
  have read:=correlation lo jp size room a b an bn
  change (d:ℝ)*L≤8*∑t,g t*(sine (t*a.val)*sine (t*b.val)) at read
  linarith only [eq,read,(le_abs_self _).trans (re (a.val-b.val)),(neg_le_abs _).trans (re (a.val+b.val)),
    miss _ neg,miss _ pos]

theorem masked_abs (J L : ℕ) (w : ZMod d→Bit) (t : ZMod d) :
    |masked J L w t|≤weight L t := by
  have V : 0≤weight L t:=by dsimp only [weight]; positivity
  dsimp only [masked,signs]
  split_ifs <;> simp only [mul_one,mul_neg,abs_neg,abs_zero,abs_of_nonneg V] <;> first | exact V | rfl

theorem masked_square (J L : ℕ) (w : ZMod d→Bit) (t : ZMod d) :
    ‖(masked J L w t:ℂ)‖^2≤(L:ℝ)^2*weight L t := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  have V : 0≤weight L t:=by dsimp only [weight]; positivity
  have h:=pow_le_pow_left₀ (abs_nonneg _) (masked_abs J L w t) 2
  exact h.trans (by simpa only [pow_two] using (mul_le_mul_of_nonneg_right (weight_cap L t) V))

/-- The returned list is short for *any* furnished bit vector. -/
theorem card_peaks (lo : Odd d) {J L : ℕ} (lp : 0<L) (size : L≤d) (w : ZMod d→Bit) :
    (peaks J L w).card≤64*L := by
  let g (t : ZMod d) : ℂ:=masked J L w t
  let S:=peaks J L w
  have en : ∑k : ZMod d,‖ZMod.dft g k‖^2≤(d:ℝ)^2*L^3 := by
    rw [JacobiPrefixFourierBudget.parseval]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun t _=>masked_square J L w t)) (Nat.cast_nonneg d)).trans
    rw [←mul_sum,weight_sum lo size]; ring_nf; rfl
  have count : (S.card:ℝ)*((d:ℝ)*L)^2≤64*((d:ℝ)^2*L^3) := by
    calc
      _ = ∑_k∈S,((d:ℝ)*L)^2 := by simp
      _ ≤ ∑k∈S,(8*‖ZMod.dft g k‖)^2 := sum_le_sum (fun k hk=>pow_le_pow_left₀ (by positivity) (mem_filter.mp hk).2 2)
      _ ≤ ∑k : ZMod d,(8*‖ZMod.dft g k‖)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := by simp only [mul_pow,←mul_sum]; simpa only [show (8:ℝ)^2=64 by norm_num] using mul_le_mul_of_nonneg_left en (by norm_num : (0:ℝ)≤64)
  have dp : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  have lpos : 0<(L:ℝ):=by exact_mod_cast lp
  have final : (S.card:ℝ)≤64*L:=by
    apply le_of_mul_le_mul_right (a:=((d:ℝ)*L)^2) _ (by positivity)
    nlinarith only [count]
  exact_mod_cast final

end PrimeFactors.OddGridWindowedLocator
