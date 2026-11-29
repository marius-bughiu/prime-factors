import PrimeFactors.JacobiPrefixFourierBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite Fourier smoothing and a local correction for one cyclic interval.
The omitted frequencies are charged in absolute units of the sharp sum. -/

namespace PrimeFactors.BoxSmoothedJacobiPrefix

open Finset
open private PrimeFactors.DivisorWindowSignal.translate from PrimeFactors.DivisorWindowSignal

variable {N : ℕ} [NeZero N]

/-- Average over translations by 0 through H−1, with cyclic coordinates. -/
noncomputable def box (H : ℕ) (g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  (H:ℂ)⁻¹ * ∑ j∈range H, g (x-(j:ZMod N))

noncomputable def multiplier (H : ℕ) (k : ZMod N) : ℂ :=
  (H:ℂ)⁻¹ * ∑ j∈range H, ZMod.stdAddChar (-((j:ZMod N)*k))

private theorem dft_box (H : ℕ) (g : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (box H g) k = multiplier H k * ZMod.dft g k := by
  unfold box multiplier
  rw [ZMod.dft_const_mul, mul_assoc]
  change (H:ℂ)⁻¹ * _ = (H:ℂ)⁻¹ * _
  apply congrArg ((H:ℂ)⁻¹ * ·)
  calc
    _ = ∑ j∈range H, ZMod.dft (fun x => g (x-(j:ZMod N))) k := by
      simp only [ZMod.dft_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [PrimeFactors.DivisorWindowSignal.translate, sum_mul]

theorem iterate_multiplier (H r : ℕ) (g : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft ((box H)^[r] g) k = (multiplier H k)^r * ZMod.dft g k := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply',dft_box,ih,pow_succ']; ring

private theorem fourier_pair (f g : ZMod N → ℂ) :
    ∑ k, ZMod.dft f (-k)*ZMod.dft g k = (N:ℂ)*∑ x, f x*g x := by
  calc
    _ = ∑ x, f x * ZMod.dft (ZMod.dft g) (-x) := by
      conv_lhs => enter [2,k,1]; rw [ZMod.dft_apply]
      simp only [smul_eq_mul,sum_mul,mul_neg,neg_neg]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [ZMod.dft_apply,mul_sum]
      apply sum_congr rfl
      intro k _
      simp [smul_eq_mul,mul_comm,mul_left_comm,mul_assoc]
    _ = _ := by simp [ZMod.dft_dft,smul_eq_mul,mul_sum,mul_left_comm]

private theorem energy (f : ZMod N → ℂ) (small : ∀ x, ‖f x‖ ≤ 1) :
    ∑ k, ‖ZMod.dft f k‖^2 ≤ (N:ℝ)^2 := by
  rw [JacobiPrefixFourierBudget.parseval,pow_two]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _ : ZMod N, (1:ℝ) := sum_le_sum fun x _ => by
      simpa using (pow_le_pow_left₀ (norm_nonneg _) (small x) 2)
    _ = _ := by simp

/-- Two bounded functions give total absolute spectral product at most N². -/
private theorem pair_energy (f g : ZMod N → ℂ) (sf : ∀ x, ‖f x‖≤1)
    (sg : ∀ x, ‖g x‖≤1) :
    ∑ k, ‖ZMod.dft f (-k)‖*‖ZMod.dft g k‖ ≤ (N:ℝ)^2 := by
  have ef : ∑ k, ‖ZMod.dft f (-k)‖^2 ≤ (N:ℝ)^2 :=
    (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => ‖ZMod.dft f k‖^2)).le.trans (energy f sf)
  have eg := energy g sg
  have h := sum_le_sum (s:=univ) (fun (k : ZMod N) _ =>
    show 2*(‖ZMod.dft f (-k)‖*‖ZMod.dft g k‖) ≤
      ‖ZMod.dft f (-k)‖^2+‖ZMod.dft g k‖^2 by nlinarith [sq_nonneg (‖ZMod.dft f (-k)‖-‖ZMod.dft g k‖)])
  rw [←mul_sum,sum_add_distrib] at h
  linarith

/-- Real-space corrections are exact; only frequencies outside A are discarded. -/
noncomputable def reading (H r : ℕ) (A : Finset (ZMod N)) (f g : ZMod N → ℂ) : ℂ :=
  (∑ x, f x * (g x - ((box H)^[r] g) x)) +
    (N:ℂ)⁻¹ * ∑ k∈A, ZMod.dft f (-k)*ZMod.dft g k*(multiplier H k)^r

/-- The tail in the unnormalized integer sum is at most N/2ʳ. -/
theorem tail_bound (H r : ℕ) (A : Finset (ZMod N)) (f g : ZMod N → ℂ)
    (sf : ∀ x, ‖f x‖≤1) (sg : ∀ x, ‖g x‖≤1)
    (cut : ∀ k∉A, ‖multiplier H k‖≤1/2) :
    ‖(∑ x, f x*g x) - reading H r A f g‖ ≤ (N:ℝ)*(1/2)^r := by
  let b := (box H)^[r] g
  let t (k : ZMod N) := ZMod.dft f (-k)*ZMod.dft g k*(multiplier H k)^r
  have eq : (∑ x, f x*g x) - reading H r A f g = (N:ℂ)⁻¹*∑ k∈Aᶜ, t k := by
    have full : ∑ k, t k = (N:ℂ)*∑ x, f x*b x := by
      rw [←fourier_pair f b]
      apply sum_congr rfl
      intro k _
      simp only [t,b,iterate_multiplier]
      ring
    rw [←sum_add_sum_compl A t] at full
    change _ - ((∑ x, f x*(g x-b x)) + (N:ℂ)⁻¹*∑ k∈A,t k) = _
    simp only [mul_sub,sum_sub_distrib]
    have iz : (N:ℂ) ≠ 0 := NeZero.ne _
    apply (mul_right_injective₀ iz)
    ring_nf
    simp only [mul_inv_cancel₀ iz,one_mul]
    linear_combination -full
  have limit : ‖∑ k∈Aᶜ,t k‖ ≤ (N:ℝ)^2*(1/2)^r := by
    calc
      _ ≤ ∑ k∈Aᶜ,‖t k‖ := norm_sum_le ..
      _ ≤ ∑ k∈Aᶜ, (‖ZMod.dft f (-k)‖*‖ZMod.dft g k‖)*(1/2)^r := by
        apply sum_le_sum
        intro k hk
        simp only [t,norm_mul,norm_pow]
        gcongr
        exact cut k (mem_compl.mp hk)
      _ = (∑ k∈Aᶜ, ‖ZMod.dft f (-k)‖*‖ZMod.dft g k‖)*(1/2)^r := (sum_mul ..).symm
      _ ≤ _ := by
        gcongr
        exact (sum_le_univ_sum_of_nonneg (fun k => by positivity)).trans (pair_energy f g sf sg)
  rw [eq,norm_mul,norm_inv,Complex.norm_natCast]
  have pos : (0:ℝ)<N := by exact_mod_cast NeZero.pos N
  calc
    _ ≤ (N:ℝ)⁻¹ * (N^2*(1/2)^r) := mul_le_mul_of_nonneg_left limit (by positivity)
    _ = _ := by field_simp; ring


/-- The possible correction sites consist of forward offsets from the
two jumps of the interval. This definition also allows overlap or wrap. -/
noncomputable def edges (a b : ZMod N) (T : ℕ) : Finset (ZMod N) :=
  ((range T).image fun j : ℕ => a+(j:ZMod N)) ∪ ((range T).image fun j : ℕ => b+(j:ZMod N))

omit [NeZero N] in
theorem edges_card (a b : ZMod N) (T : ℕ) : (edges a b T).card ≤ 2*T := by
  unfold edges
  refine (card_union_le ..).trans ?_
  have l := card_image_le (s:=range T) (f:=fun j : ℕ => a+(j:ZMod N))
  have r := card_image_le (s:=range T) (f:=fun j : ℕ => b+(j:ZMod N))
  rw [card_range] at l r
  omega

omit [NeZero N] in
private theorem constant_box {H r : ℕ} (pos : 0<H) (g : ZMod N → ℂ) (x : ZMod N) (z : ℂ)
    (flat : ∀ j≤r*(H-1), g (x-(j:ZMod N))=z) : ((box H)^[r] g) x = z := by
  induction r generalizing x with
  | zero => simpa using flat 0 (by simp)
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change (H:ℂ)⁻¹ * (∑ j∈range H, ((box H)^[r] g) (x-(j:ZMod N)))=z
    have ev (j : ℕ) (hj : j∈range H) : ((box H)^[r] g) (x-(j:ZMod N))=z := by
      apply ih
      intro i hi
      have jl := mem_range.mp hj
      have ij : j+i≤(r+1)*(H-1) := by rw [Nat.succ_mul]; omega
      simpa only [Nat.cast_add, sub_sub] using flat (j+i) ij
    rw [sum_congr rfl ev, sum_const,card_range,nsmul_eq_mul,←mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast pos.ne' : (H:ℂ)≠0),one_mul]

omit [NeZero N] in
/-- Outside the two boundary strips, smoothing leaves the value exactly intact. -/
theorem outside_edges {H : ℕ} (pos : 0<H) (r : ℕ) (g : ZMod N → ℂ) (a b x : ZMod N)
    (jumps : ∀ y, y≠a → y≠b → g y=g (y-1)) (outside : x∉edges a b (r*(H-1))) :
    ((box H)^[r] g) x = g x := by
  apply constant_box pos
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have jl : j<r*(H-1) := by omega
    have avoid (c : ZMod N) (h : x-(j:ZMod N)=c) : x=c+(j:ZMod N) := sub_eq_iff_eq_add.mp h
    have noA : x-(j:ZMod N)≠a := fun h => outside (mem_union_left _ (mem_image.mpr
      ⟨j,mem_range.mpr jl,(avoid a h).symm⟩))
    have noB : x-(j:ZMod N)≠b := fun h => outside (mem_union_right _ (mem_image.mpr
      ⟨j,mem_range.mpr jl,(avoid b h).symm⟩))
    simpa [sub_sub] using (jumps _ noA noB).symm.trans (ih jl.le)

/-- Indicator of the half-open interval of length L starting at residue zero. -/
noncomputable def interval (L : ℕ) (x : ZMod N) : ℂ := if x.val<L then 1 else 0

theorem interval_jumps (large : 1<N) (L : ℕ) (x : ZMod N) (nx : x≠0)
    (edge : x≠(L:ZMod N)) : interval L x=interval L (x-1) := by
  have one : (1:ZMod N).val=1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt large]
  have pos : 0<x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nx)
  have diff : x.val≠L := fun h => edge (by rw [←h,ZMod.natCast_zmod_val])
  unfold interval
  rw [ZMod.val_sub (by simpa [one] using pos),one]
  split_ifs <;> first | rfl | omega


/-- Distance of a unit complex exponential from 1, with the half angle. -/
private theorem chord (t : ℝ) : ‖Complex.exp ((2*(t:ℂ))*Complex.I)-1‖ = 2*|Real.sin t| := by
  have id : Complex.exp ((2*(t:ℂ))*Complex.I)-1 =
      Complex.exp ((t:ℂ)*Complex.I)*((2:ℂ)*Real.sin t*Complex.I) := by
    have phi : (2*(t:ℂ))*Complex.I=t*Complex.I+t*Complex.I := by ring
    have inv : Complex.exp ((t:ℂ)*Complex.I) * Complex.exp ((-(t:ℂ))*Complex.I)=1 := by
      rw [←Complex.exp_add]; ring_nf; simp
    have delta : Complex.exp ((t:ℂ)*Complex.I)-Complex.exp ((-(t:ℂ))*Complex.I) =
        2*Real.sin t*Complex.I := by
      rw [Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_sin]
      ring
    rw [phi,Complex.exp_add,←delta]
    linear_combination inv
  rw [id,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,norm_mul,norm_mul,
    Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

private theorem half_chord (k : ZMod N) (half : 2*k.val≤N) :
    4*(k.val:ℝ)/N ≤ ‖ZMod.stdAddChar k-1‖ := by
  let t : ℝ := Real.pi*k.val/N
  have pos : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have th : t≤Real.pi/2 := by
    change Real.pi*k.val/N ≤ _
    rw [div_le_iff₀ pos]
    have hk : 2*(k.val:ℝ)≤N := by exact_mod_cast half
    nlinarith only [mul_le_mul_of_nonneg_left hk Real.pi_pos.le]
  have lower := Real.mul_le_sin (x:=t) (by dsimp [t]; positivity) th
  have xy : ZMod.stdAddChar k = Complex.exp ((2*(t:ℂ))*Complex.I) := by
    have id := ZMod.stdAddChar_coe (N:=N) (k.val:ℤ)
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at id
    rw [id]
    push_cast [t]
    congr 1
    ring
  rw [xy,chord]
  have cancel : 2/Real.pi*t = 2*k.val/N := by dsimp [t]; field_simp; ring
  rw [cancel] at lower
  calc
    4*(k.val:ℝ)/N = 2*(2*(k.val:ℝ)/N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower.trans (le_abs_self _)) (by norm_num)

private theorem char_reflect (k : ZMod N) :
    ‖ZMod.stdAddChar (-k)-1‖ = ‖ZMod.stdAddChar k-1‖ := by
  have id : ZMod.stdAddChar (-k)-1 = (starRingEnd ℂ) (ZMod.stdAddChar k-1) := by
    change (ZMod.toCircle (-k):ℂ)-1 = (starRingEnd ℂ) ((ZMod.toCircle k:ℂ)-1)
    rw [AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj,map_sub,map_one]
  rw [id,Complex.norm_conj]

/-- The positive and negative initial segments of the discrete frequencies. -/
noncomputable def lows (K : ℕ) : Finset (ZMod N) :=
  ((range K).image fun j : ℕ => (j:ZMod N)) ∪
  ((range (K-1)).image fun j : ℕ => -((j+1:ℕ):ZMod N))

omit [NeZero N] in
theorem lows_card {K : ℕ} (kp : 0<K) : (lows (N:=N) K).card ≤ 2*K-1 := by
  unfold lows
  refine (card_union_le ..).trans ?_
  have l := card_image_le (s:=range K) (f:=fun j : ℕ => (j:ZMod N))
  have r := card_image_le (s:=range (K-1)) (f:=fun j : ℕ => -((j+1:ℕ):ZMod N))
  rw [card_range] at l r
  omega

private theorem chord_outside {K : ℕ} (kp : 0<K) (k : ZMod N) (out : k∉lows K) :
    4*(K:ℝ)/N ≤ ‖ZMod.stdAddChar (-k)-1‖ := by
  have low : K≤k.val := by
    by_contra! h
    exact out (mem_union_left _ (mem_image.mpr ⟨k.val,mem_range.mpr h,ZMod.natCast_zmod_val k⟩))
  have non : k≠0 := by intro eq; simp [eq] at low; omega
  have loNeg : K≤(-k).val := by
    by_contra! h
    have nz : 0<(-k).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr (neg_ne_zero.mpr non))
    have rep : -((((-k).val-1)+1:ℕ):ZMod N)=k := by
      rw [Nat.sub_add_cancel nz,ZMod.natCast_zmod_val,neg_neg]
    exact out (mem_union_right _ (mem_image.mpr ⟨(-k).val-1,mem_range.mpr (show (-k).val-1<K-1 by omega),rep⟩))
  rcases le_or_gt (2*k.val) N with half|half
  · rw [char_reflect]
    exact (by gcongr : 4*(K:ℝ)/N≤4*k.val/N).trans (half_chord k half)
  · have small : 2*(-k).val≤N := by rw [ZMod.neg_val,if_neg non]; omega
    exact (by gcongr : 4*(K:ℝ)/N≤4*(-k).val/N).trans (half_chord (-k) small)

/-- Explicit frequency cutoff for the averaging kernel. -/
theorem box_cutoff {H K : ℕ} (kp : 0<K) (room : N≤H*K) (k : ZMod N) (out : k∉lows K) :
    ‖multiplier H k‖ ≤ 1/2 := by
  let z := ZMod.stdAddChar (-k)
  have npos : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp : 0<H := by by_contra! hz; have := NeZero.pos N; simp [Nat.eq_zero_of_le_zero hz] at room; omega
  have hz : ‖z‖=1 := Circle.norm_coe _
  have term (j : ℕ) : ZMod.stdAddChar (-((j:ZMod N)*k))=z^j := by
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]
  have e : multiplier H k = (H:ℂ)⁻¹ * ∑ j∈range H,z^j := by
    simp only [multiplier,term]
  have prod : ‖∑ j∈range H,z^j‖ * ‖z-1‖ ≤ 2 := by
    rw [←norm_mul,geom_sum_mul]
    simpa [norm_pow,hz,one_add_one_eq_two] using norm_sub_le (z^H) 1
  have D := chord_outside kp k out
  have ht : N≤(H:ℝ)*K := by exact_mod_cast room
  have D' : (4:ℝ)≤H*‖z-1‖ := by
    change 4*(K:ℝ)/N≤‖z-1‖ at D
    rw [div_le_iff₀ npos] at D
    apply le_of_mul_le_mul_right (a:= (N:ℝ)) _ npos
    nlinarith only [mul_le_mul_of_nonneg_left D (by positivity : 0≤(H:ℝ)),ht]
  rw [e,norm_mul,norm_inv,Complex.norm_natCast,←div_eq_inv_mul,div_le_iff₀ (by exact_mod_cast hp : (0:ℝ)<H)]
  have dz : 0<‖z-1‖ := by
    by_contra hn
    have hz0 := le_antisymm (le_of_not_gt hn) (norm_nonneg _)
    rw [hz0,mul_zero] at D'
    norm_num at D'
  apply le_of_mul_le_mul_right (a:=‖z-1‖) _ dz
  nlinarith only [prod,D']


private theorem interval_sum {L : ℕ} (le : L≤N) (f : ZMod N → ℂ) :
    ∑ x, f x*interval L x=∑ j∈range L, f (j:ZMod N) := by
  have rep (j : Fin N) : ZMod.finEquiv N j=(j.val:ZMod N) := by
    rw [←map_natCast (ZMod.finEquiv N) j.val]
    simp
  calc
    _ = ∑ j : Fin N, f (ZMod.finEquiv N j)*interval L (ZMod.finEquiv N j) :=
      (Equiv.sum_comp (ZMod.finEquiv N).toEquiv (fun x => f x*interval L x)).symm
    _ = ∑ j : Fin N, if j.val<L then f j.val else 0 := by
      apply sum_congr rfl
      intro j _
      simp [rep,interval,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt,mul_ite]
    _ = ∑ j∈range N, if j<L then f j else 0 := Fin.sum_univ_eq_sum_range (fun j : ℕ => if j<L then f j else 0) N
    _ = _ := by
      rw [←Finset.sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      omega

/-- Fourier coefficient of the sharp interval as a finite geometric sum. -/
theorem interval_dft {L : ℕ} (le : L≤N) (k : ZMod N) :
    ZMod.dft (interval L) k=∑ j∈range L,(ZMod.stdAddChar (-k))^j := by
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul]
  rw [interval_sum le (fun x => ZMod.stdAddChar (-(x*k)))]
  simp only [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]

/-- The implementable smooth reading: the first sum only visits the two edges.
The frequency function G is the positive-sign Fourier coefficient. -/
noncomputable def localReading (H r K L : ℕ) (f G : ZMod N → ℂ) : ℂ :=
  (∑ x∈edges 0 (L:ZMod N) (r*(H-1)), f x*(interval L x-((box H)^[r] (interval L)) x)) +
  (N:ℂ)⁻¹ * ∑ k∈lows K, G k*(∑ j∈range L,(ZMod.stdAddChar (-k))^j)*(multiplier H k)^r

/-- For the actual finite prefix, including wrap near zero, use only the
listed sites. A closed Gauss formula for G supplies the retained coefficients. -/
theorem local_tail {H K L : ℕ} (large : 1<N) (hp : 0<H) (kp : 0<K)
    (room : N≤H*K) (le : L≤N) (r : ℕ) (f G : ZMod N → ℂ) (sf : ∀ x, ‖f x‖≤1)
    (gauss : ∀ k∈lows K, G k=ZMod.dft f (-k)) :
    ‖(∑ j∈range L, f (j:ZMod N))-localReading H r K L f G‖ ≤ (N:ℝ)*(1/2)^r := by
  have sg (x : ZMod N) : ‖interval L x‖≤1 := by by_cases h : x.val<L <;> simp [interval,h]
  have tail := tail_bound H r (lows K) f (interval L) sf sg (box_cutoff kp room)
  rw [interval_sum le] at tail
  convert tail using 3
  unfold localReading reading
  congr 1
  · apply sum_subset (subset_univ _)
    intro x _ outside
    rw [outside_edges hp r _ 0 (L:ZMod N) x (interval_jumps large L) outside,sub_self,mul_zero]
  · congr 1
    apply sum_congr rfl
    intro k hk
    rw [gauss _ hk,interval_dft le]


/-- A half-unit rounded approximate local reading under one eighth total
numerical error and a sufficient cutoff. The closed Gauss formula is supplied
only on the retained modes. -/
theorem jacobi_rounding {H K L : ℕ} (large : 1<N) (hp : 0<H) (kp : 0<K)
    (room : N≤H*K) (le : L≤N) (r : ℕ) (precision : 8*N≤2^r)
    (G : ZMod N → ℂ) (gauss : ∀ k∈lows K, G k=ZMod.dft
      (fun x => (JacobiPrefixFourierBudget.jacobi N x:ℂ)) (-k))
    (observed : ℂ) (numeric : ‖localReading H r K L
      (fun x => (JacobiPrefixFourierBudget.jacobi N x:ℂ)) G - observed‖≤1/8) :
    round observed.re=JacobiProgressionWeights.prefixSum N L := by
  let f (x : ZMod N) : ℂ := JacobiPrefixFourierBudget.jacobi N x
  have bounded (x) : ‖f x‖≤1 := by
    change ‖((jacobiSym (x.val:ℤ) N:ℤ):ℂ)‖≤1
    rcases jacobiSym.trichotomy (x.val:ℤ) N with h|h|h <;> rw [h] <;> norm_num
  have err := local_tail large hp kp room le r f G bounded gauss
  have sum : ∑ j∈range L, f (j:ZMod N)=(JacobiProgressionWeights.prefixSum N L:ℂ) := by
    unfold JacobiProgressionWeights.prefixSum
    push_cast
    apply sum_congr rfl
    intro j hj
    change ((jacobiSym ((j:ZMod N).val:ℤ) N:ℤ):ℂ)=_
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp hj).trans_le le)]
  rw [sum] at err
  have small : (N:ℝ)*(1/2)^r≤1/8 := by
    rw [one_div,inv_pow,←div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : N*8≤1*2^r)
  have tri := norm_sub_le_norm_sub_add_norm_sub (JacobiProgressionWeights.prefixSum N L:ℂ)
    (localReading H r K L f G) observed
  have real := Complex.abs_re_le_norm ((JacobiProgressionWeights.prefixSum N L:ℂ)-observed)
  simp only [Complex.sub_re,Complex.intCast_re] at real
  have a := (abs_le.mp (real.trans (tri.trans (add_le_add (err.trans small) numeric))))
  rw [round_eq,Int.floor_eq_iff]
  constructor <;> linarith


/-- Choose the integer box width and frequency radius without factors.
The combined nominal site count is at most 4⌊√(Nr)⌋+1. -/
theorem schedule {N r : ℕ} (np : 0<N) (rp : 0<r) :
    let H := ((N-1)/r).sqrt+1
    let K := (N-1)/H+1
    N≤H*K ∧ 2*(r*(H-1)) + (2*K-1) ≤ 4*(N*r).sqrt+1 := by
  let h := ((N-1)/r).sqrt
  let H := h+1
  let k := (N-1)/H
  change N≤H*(k+1) ∧ 2*(r*(H-1))+(2*(k+1)-1)≤_
  have hp : 0<H := by dsimp [H]; omega
  have small : h^2*r≤N-1 := (Nat.le_div_iff_mul_le rp).mp (Nat.sqrt_le' _)
  have high : N-1<H^2*r := (Nat.div_lt_iff_lt_mul rp).mp (Nat.lt_succ_sqrt' _)
  have jk : k*H≤N-1 := Nat.div_mul_le_self ..
  have big := Nat.lt_mul_div_succ (N-1) hp
  have room : N≤H*(k+1) := by change N-1<H*(k+1) at big; omega
  have hk : k≤r*H := by
    have hk' : k<r*H := (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith only [high])
    exact hk'.le
  have t : r*h≤(N*r).sqrt := Nat.le_sqrt'.mpr (by
    nlinarith only [Nat.mul_le_mul_left r (small.trans (Nat.sub_le N 1))])
  have lim : k≤(N*r).sqrt := Nat.le_sqrt'.mpr (by
    nlinarith only [Nat.mul_le_mul_left k hk, Nat.mul_le_mul_left r (jk.trans (Nat.sub_le N 1))])
  exact ⟨room,by dsimp [H]; omega⟩

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
/-- A concrete full-width schedule, including both endpoint strips and
the positive/negative frequency budget before any sharing. -/
theorem full_schedule {N : ℕ} (small : N<2^2048) :
    8*N≤2^2051 ∧ N≤2^1019*2^1029 ∧
    2*(2051*(2^1019-1))+(2*2^1029-1)<2^1032 ∧ 2^1030<2*(2051*(2^1019-1)) := by
  constructor
  · have h : (8:ℕ)*2^2048=2^2051 := by norm_num1
    exact (Nat.mul_le_mul_left 8 small.le).trans h.le
  constructor
  · exact small.le.trans (by norm_num1)
  · constructor <;> norm_num1

end PrimeFactors.BoxSmoothedJacobiPrefix
