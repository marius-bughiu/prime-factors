import PrimeFactors.OddGridSpectralReading
import PrimeFactors.SharpJacobiAbsoluteTail
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The sum of the normalized Fourier magnitudes of a supplied sign word -/

namespace PrimeFactors.OddGridSpectralNorm
open Finset BoxSmoothedJacobiPrefix OddGridSpectralReading OddGridProfileMultiplicity OddPrefixShiftKernel
open scoped Classical
open private PrimeFactors.SharpJacobiAbsoluteTail.chord_bound from PrimeFactors.SharpJacobiAbsoluteTail

variable {l : ℕ} [NeZero l]

/-- Normalized coefficient and sum of magnitudes, with the cyclic DFT sign convention. -/
noncomputable def coefficient (f : ZMod l→ℂ) (k : ZMod l) : ℂ := ZMod.dft f k/(l:ℂ)
noncomputable def mass (f : ZMod l→ℂ) : ℝ := ∑k, ‖coefficient f k‖

private theorem invert (f : ZMod l→ℂ) (t : ZMod l) :
    ∑a,coefficient f a*ZMod.stdAddChar (t*a)=f t := by
  have inv:=congrFun (ZMod.dft_dft f) (-t)
  change ZMod.dft (ZMod.dft f) (-t)=(l:ℂ)*f (- -t) at inv
  simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg] at inv
  simp only [coefficient,div_mul_eq_mul_div,←sum_div]
  apply (div_eq_iff (NeZero.ne (l:ℂ))).mpr
  simpa only [ZMod.dft_apply,smul_eq_mul,mul_comm] using inv

private theorem convolution (f g : ZMod l→ℂ) (k : ZMod l) :
    coefficient (fun t=>f t*g t) k=∑a,coefficient f a*coefficient g (k-a) := by
  let c:=coefficient f
  have term (t : ZMod l) :
      ZMod.stdAddChar (-(t*k))*(f t*g t) =
        ∑a, c a*(ZMod.stdAddChar (-(t*(k-a)))*g t) := by
    conv_lhs => rw [←invert f t]
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [show -(t*(k-a))= -(t*k)+t*a by ring,AddChar.map_add_eq_mul]
    dsimp [c]; ring
  simp only [coefficient,ZMod.dft_apply,smul_eq_mul,term,sum_comm,←mul_sum,mul_div_assoc,←sum_div,c]
  rw [sum_div]
  apply sum_congr rfl
  intros; ring

/-- The normalized Fourier mass is submultiplicative under pointwise product. -/
theorem mass_product (f g : ZMod l→ℂ) :
    mass (fun t=>f t*g t)≤mass f*mass g := by
  simp only [mass,convolution]
  calc
    _ ≤ ∑k : ZMod l,∑a : ZMod l,‖coefficient f a‖*‖coefficient g (k-a)‖ :=
      sum_le_sum (fun k _=>(norm_sum_le ..).trans_eq (by simp only [norm_mul]))
    _ = _ := by
      rw [sum_comm]
      simp only [←mul_sum]
      have shift (a : ZMod l) : ∑k : ZMod l,‖coefficient g (k-a)‖=∑k : ZMod l,‖coefficient g k‖ :=
        Equiv.sum_comp (Equiv.subRight a) (fun k : ZMod l=>‖coefficient g k‖)
      simp only [shift,←sum_mul]

private noncomputable def half (x : ZMod l) : ℂ := if x.val<(l+1)/2 then 1 else -1

private theorem half_bit (lo : Odd l) (x : ZMod l) :
    half x=if ((2*x).val:Bit)=0 then 1 else -1 := by
  have dbl : (2*x).val = (2*x.val)%l := by
    rw [←show ((2*x.val:ℕ):ZMod l)=2*x by simp,ZMod.val_natCast]
  rw [half,dbl]
  have xv:=x.val_lt
  have parity:=Nat.odd_iff.mp lo
  by_cases low : x.val<(l+1)/2
  · rw [if_pos low,Nat.mod_eq_of_lt (by omega : 2*x.val<l)]
    simp [show (2:Bit)=0 by decide]
  · have le : l≤2*x.val := by omega
    rw [if_neg low,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by omega : 2*x.val-l<l),
      Nat.cast_sub le,Nat.cast_mul,Nat.cast_ofNat,show (2:Bit)=0 by decide,zero_mul,zero_sub,
      show (l:Bit)=1 from (ZMod.natCast_eq_natCast_iff ..).mpr parity]
    simp

private theorem factor (lo : Odd l) (a b : (ZMod l)ˣ) :
    (fun t=>(signs (word a b) t:ℂ))=(fun t=>half (a.val*t)*half (b.val*t)) := by
  funext t
  rw [half_bit lo,half_bit lo]
  have eq (x y : Bit) : Complex.ofReal (if x+y=0 then (1:ℝ) else -1) =
      (if x=0 then 1 else -1)*(if y=0 then 1 else -1) := by
    fin_cases x <;> fin_cases y <;> norm_num
    decide
  unfold signs word column
  rw [show (2*t)*a.val=2*(a.val*t) by ring,show (2*t)*b.val=2*(b.val*t) by ring]
  exact eq ..

private theorem dilate (f : ZMod l→ℂ) (a : (ZMod l)ˣ) :
    mass (fun t=>f (a.val*t))=mass f := by
  simp only [mass,coefficient,ZMod.dft_comp_unitMul]
  exact Equiv.sum_comp a⁻¹.mulLeft (fun k : ZMod l=>‖ZMod.dft f k/(l:ℂ)‖)

private theorem half_transform {k : ZMod l} (nz : k≠0) :
    ZMod.dft half k=2*ZMod.dft (interval ((l+1)/2)) k := by
  let L:=(l+1)/2
  have form (t : ZMod l) : half t=2*interval L t-1 := by
    dsimp [half,interval,L]; split_ifs <;> norm_num
  have cancel : ∑t : ZMod l,ZMod.stdAddChar (-(t*k))=0 := by
    simp_rw [←mul_neg]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l),if_neg (neg_ne_zero.mpr nz)]
    simp
  simp only [ZMod.dft_apply,smul_eq_mul,form,mul_sub,mul_one,sum_sub_distrib,cancel,sub_zero,L,mul_sum]
  apply sum_congr rfl
  intro t _
  ring

private theorem decays {k : ZMod l} (nz : k≠0) :
    ‖coefficient half k‖≤(SharpJacobiAbsoluteTail.radius k:ℝ)⁻¹ := by
  let L:=(l+1)/2
  let r:=SharpJacobiAbsoluteTail.radius k
  let z:=ZMod.stdAddChar (-k)
  let I:=ZMod.dft (interval L) k
  have lp : 0<(l:ℝ) := by exact_mod_cast NeZero.pos l
  have pos (x : ZMod l) (non : x≠0) : 0<x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr non)
  have rp : (0:ℝ)<r := by exact_mod_cast lt_min (pos k nz) (pos (-k) (neg_ne_zero.mpr nz))
  have chord : 4*(r:ℝ)≤‖z-1‖*(l:ℝ) := (div_le_iff₀ lp).mp (PrimeFactors.SharpJacobiAbsoluteTail.chord_bound k)
  have geom : ‖I‖*‖z-1‖≤2 := by
    rw [←norm_mul]
    dsimp only [I,z]
    rw [interval_dft (by dsimp [L]; omega : L≤l),geom_sum_mul]
    simpa [ZMod.stdAddChar_apply,one_add_one_eq_two] using norm_sub_le (ZMod.stdAddChar (-k)^L) (1:ℂ)
  rw [coefficient,half_transform nz,norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,←one_div]
  change 2*‖I‖/(l:ℝ) ≤ 1/(r:ℝ)
  rw [div_le_div_iff₀ lp rp]
  nlinarith only [mul_le_mul_of_nonneg_left chord (norm_nonneg I),mul_le_mul_of_nonneg_right geom lp.le]

private theorem at_zero : ‖coefficient (half (l:=l)) 0‖≤1 := by
  rw [coefficient,ZMod.dft_apply_zero,norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast NeZero.pos l)]
  apply (norm_sum_le ..).trans
  have one (k : ZMod l) : ‖half k‖=(1:ℝ) := by simp only [half]; split_ifs <;> norm_num
  simp [one]

private theorem val_sum : ∑k : ZMod l,(k.val:ℝ)⁻¹≤(harmonic l:ℝ) := by
  let ids := (univ : Finset (ZMod l)).image ZMod.val
  have cover : ids⊆insert 0 (Icc 1 l) := by
    intro v hv
    obtain ⟨k,_,rfl⟩:=mem_image.mp hv
    by_cases zero : k.val=0
    · simp [zero]
    · exact mem_insert_of_mem (mem_Icc.mpr ⟨Nat.pos_of_ne_zero zero,k.val_lt.le⟩)
  calc
    _ = ∑n∈ids,(n:ℝ)⁻¹ := (sum_image (fun _ _ _ _ eq=>ZMod.val_injective l eq)).symm
    _ ≤ ∑n∈insert 0 (Icc 1 l),(n:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg cover (by intros; positivity)
    _ = _ := by simp [harmonic_eq_sum_Icc]

private theorem half_mass : mass (half (l:=l))≤3+2*Real.log l := by
  let R (k : ZMod l):=SharpJacobiAbsoluteTail.radius k
  have low (k : ZMod l) : ‖coefficient half k‖ ≤ (if k=0 then (1:ℝ) else 0)+(R k:ℝ)⁻¹ := by
    by_cases z : k=0
    · subst k; simpa [R,SharpJacobiAbsoluteTail.radius] using (at_zero (l:=l))
    · simpa only [if_neg z,zero_add,R] using decays z
  have term (k : ZMod l) : (R k:ℝ)⁻¹≤(k.val:ℝ)⁻¹+((-k).val:ℝ)⁻¹ := by
    rcases le_total k.val (-k).val with h|h
    · simp only [R,SharpJacobiAbsoluteTail.radius,min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    · simp only [R,SharpJacobiAbsoluteTail.radius,min_eq_right h]; exact le_add_of_nonneg_left (by positivity)
  have rsum:=sum_le_sum (fun k (_ : k∈univ)=>term k)
  rw [sum_add_distrib,show (∑k : ZMod l,((-k).val:ℝ)⁻¹)=∑k : ZMod l,(k.val:ℝ)⁻¹ from
    Equiv.sum_comp (Equiv.neg _) (fun k : ZMod l=>(k.val:ℝ)⁻¹)] at rsum
  have bound:=sum_le_sum (fun k (_ : k∈univ)=>low k)
  rw [sum_add_distrib] at bound
  simp only [sum_ite_eq',mem_univ,if_true] at bound
  unfold mass
  linarith only [bound,rsum,val_sum (l:=l),harmonic_le_one_add_log l]

/-- Every actual two-column sign word has normalized spectral mass at most
(3+2 log l)², including coincident and opposite endings. -/
theorem word_mass (lo : Odd l) (a b : (ZMod l)ˣ) :
    mass (fun t=>(signs (word a b) t:ℂ))≤(3+2*Real.log l)^2 := by
  rw [factor lo a b]
  apply (mass_product ..).trans
  rw [dilate,dilate,pow_two]
  have low : 0≤mass (half (l:=l)) := sum_nonneg (fun _ _=>norm_nonneg _)
  exact mul_le_mul half_mass half_mass low (low.trans half_mass)

/-- The exact premises used in the literature's significant-frequency
normalization. A true sum or difference carries at least one tenth of the
total spectral energy, and the sum of magnitudes is logarithmically bounded. -/
theorem oracle_parameters {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) :
    let f (t : ZMod l) : ℂ:=signs (word a b) t
    (∑k : ZMod l,‖coefficient f k‖^2)=1 ∧ mass f≤(3+2*Real.log l)^2 ∧
      (1/10 ≤ ‖coefficient f (a.val-b.val)‖^2 ∨ 1/10 ≤ ‖coefficient f (a.val+b.val)‖^2) := by
  let f (t : ZMod l) : ℂ:=signs (word a b) t
  have lp : 0<(l:ℝ) := by exact_mod_cast NeZero.pos l
  have one (t : ZMod l) : ‖f t‖^2=1 := by dsimp only [f,signs]; split_ifs <;> norm_num
  have energy : ∑k : ZMod l,‖coefficient f k‖^2=1 := by
    simp only [coefficient,norm_div,div_pow,Complex.norm_natCast,←sum_div,JacobiPrefixFourierBudget.parseval,one,
      sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    rw [pow_two]
    exact div_self (mul_ne_zero lp.ne' lp.ne')
  have high (k : ZMod l) (hk:k∈frequencies (word a b)) : 1/10 ≤ ‖coefficient f k‖^2 := by
    have big : 81*(l:ℝ)≤256*‖ZMod.dft f k‖ := (mem_filter.mp hk).2
    have threshold : 81/256≤‖coefficient f k‖ := by
      rw [coefficient,norm_div,Complex.norm_natCast,le_div_iff₀ lp]
      linarith only [big]
    have sq:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤81/256) threshold 2
    exact (by norm_num : (1:ℝ)/10≤(81/256)^2).trans sq
  exact ⟨energy,word_mass lo a b,(sum_or_difference lo a b).imp (high _) (high _)⟩

end PrimeFactors.OddGridSpectralNorm
