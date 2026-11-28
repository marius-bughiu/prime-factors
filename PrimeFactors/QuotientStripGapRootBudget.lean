import PrimeFactors.QuotientStripMultiplierSupport
import Mathlib.Tactic

/-! Count all integer labels in the part of Lehman's search where the lifted
residue need not yet give a unique signed root. This counts candidates for a
discriminant square root. Window endpoints and modular arithmetic have their
own cost. -/
namespace PrimeFactors.QuotientStripGapRootBudget

open Finset QuotientStripMultiplierSupport

/-- The window bounds the discriminant before any square or residue test. -/
theorem window_discriminant_lt {N r k z : ℕ} (top : N<(r+1)^3) (win : Window N r k z) :
    z^2-4*k*N < (r+2)^2 := by
  let D := z^2-4*k*N
  change D < _
  have delta : D+4*k*N=z^2 := Nat.sub_add_cancel win.2.2.1
  have kp := win.1
  have upper := win.2.2.2
  rw [mul_pow,←delta] at upper
  unfold denominator at upper
  have gap : 16*k*(r+1)^2*D ≤ N*(16*k*(r+1)+1) := by
    apply Nat.le_of_mul_le_mul_left (c:=4*k) _ (by positivity)
    nlinarith only [upper]
  by_contra! big
  have low := Nat.mul_le_mul_left (16*k*(r+1)^2) big
  have strict := Nat.mul_lt_mul_of_pos_right top (show 0<16*k*(r+1)+1 by omega)
  have tail := Nat.mul_le_mul_right ((r+1)^3) (show 1≤32*k by omega)
  nlinarith only [low,gap,strict,tail]

theorem suffix_discriminant_lt {N r k z : ℕ} (top : N<(r+1)^3) (win : Window N r k z)
    (late : r+1<k^2) : z^2-4*k*N<k^4 := by
  calc
    _ < (r+2)^2 := window_discriminant_lt top win
    _ ≤ (k^2)^2 := Nat.pow_le_pow_left (by omega) 2
    _ = k^4 := by ring

/-- The reader's second distinct magnitude for a residue t modulo 2k².
At the midpoint the two nearest representatives have equal magnitude. -/
def secondMagnitude (k t : ℕ) : ℕ :=
  let M := 2*k^2
  let m := min t (M-t)
  if 2*m=M then M+m else M-m

theorem secondMagnitude_ge (k t : ℕ) : k^2≤secondMagnitude k t := by
  have half : min t (2*k^2-t) ≤ k^2 := by
    by_cases h : t≤k^2
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by omega)
  dsimp only [secondMagnitude]
  split <;> omega

/-- Even a nonsquare window label in the suffix is settled by comparing the
discriminant to the nearest candidate's square for each admissible allocation. -/
theorem suffix_below_second {N r k z : ℕ} (top : N<(r+1)^3) (win : Window N r k z)
    (late : r+1<k^2) (t : ℕ) : z^2-4*k*N < (secondMagnitude k t)^2 := by
  calc
    _ < k^4 := suffix_discriminant_lt top win late
    _ = (k^2)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (secondMagnitude_ge k t) 2

/-- A necessary condition for a generic square root in the lifted reader.
It handles k=1 directly. For k>1, a call requires some allocation's second
candidate square to lie strictly below the discriminant. -/
def MayNeedRoot (N k z : ℕ) : Prop :=
  k=1 ∨ ∃ t<2*k^2, (secondMagnitude k t)^2 < z^2-4*k*N

theorem fallback_in_prefix {N r k z : ℕ} (top : N<(r+1)^3) (win : Window N r k z)
    (need : MayNeedRoot N k z) : k^2≤r+1 := by
  rcases need with rfl | ⟨t,_,small⟩
  · simp
  · by_contra! late
    exact (suffix_below_second top win late t).asymm small

theorem width_sq {N r k z Z δ : ℕ} (top : N<(r+1)^3) (wz : Window N r k z)
    (wZ : Window N r k Z) (eqn : z+δ=Z) : 16*k*δ^2<r+1 := by
  let T : ℝ := Real.sqrt (4*(k:ℝ)*N)
  let S : ℝ := denominator r k
  have kp := wz.1
  have Sp : 0<S := by dsimp [S,denominator]; positivity
  have Tp : 0≤T := Real.sqrt_nonneg _
  have sq : T^2=4*(k:ℝ)*N := Real.sq_sqrt (by positivity)
  have lower : T≤z := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by exact_mod_cast wz.2.2.1⟩
  have upper : (Z:ℝ)*S≤T*(S+1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [mul_pow T,sq]
    dsimp only [S]
    exact_mod_cast wZ.2.2.2
  have shift : (z:ℝ)+δ=Z := by exact_mod_cast eqn
  have short : (δ:ℝ)*S≤T := by nlinarith only [upper,mul_le_mul_of_nonneg_right lower Sp.le,shift ▸ upper]
  have size := (sq_le_sq₀ (by positivity : 0≤(δ:ℝ)*S) Tp).mpr short
  rw [sq] at size
  dsimp only [S] at size
  have cap : (δ*denominator r k)^2≤4*k*N := by exact_mod_cast size
  have simple : 16*k*(r+1)^2*δ^2≤N := by
    apply Nat.le_of_mul_le_mul_left (c:=4*k) _ (by positivity)
    unfold denominator at cap
    nlinarith only [cap]
  apply Nat.lt_of_mul_lt_mul_left (a:=(r+1)^2)
  nlinarith only [simple.trans_lt top]

noncomputable def labels (N r k : ℕ) : Finset ℕ :=
  Icc ((4*k*N-1).sqrt+1) ((4*k*N*(denominator r k+1)^2).sqrt / denominator r k)

noncomputable def columns (r s : ℕ) : Finset ℕ :=
  (Ico (s^2) ((s+1)^2)).filter (fun k => k≤r ∧ k^2≤r+1)

noncomputable def early (N r H : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Icc 1 H).biUnion (fun s => (columns r s).biUnion (fun k =>
    (labels N r k).image (fun z => (k,z))))

theorem mem_early {N r H k z : ℕ} (Np : 0<N) (height : r+1≤H^4) :
    (k,z)∈early N r H ↔ Window N r k z ∧ k^2≤r+1 := by
  classical
  simp only [early,mem_biUnion,mem_image,columns,mem_filter,mem_Ico,mem_Icc,labels]
  constructor
  · rintro ⟨s,⟨sp,_⟩,j,⟨⟨sj,_⟩,jr,cap⟩,v,bounds,eqn⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
    have jp : 0<_ := (pow_pos sp 2).trans_le sj
    exact ⟨(integer_endpoints Np jp jr).mpr bounds,cap⟩
  · rintro ⟨win,cap⟩
    have sp : 1≤k.sqrt := Nat.le_sqrt'.mpr (by simpa using win.1)
    have sh : k.sqrt≤H := by
      apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
      have x := Nat.pow_le_pow_left (Nat.sqrt_le' k) 2
      nlinarith only [x,cap.trans height]
    exact ⟨k.sqrt,⟨sp,sh⟩,k,⟨⟨Nat.sqrt_le' k,Nat.lt_succ_sqrt' k⟩,win.2.1,cap⟩,
      z,(integer_endpoints Np win.1 win.2.1).mp win,rfl⟩

theorem row_cap {N r H s k : ℕ} (Np : 0<N) (top : N<(r+1)^3)
    (height : r+1≤H^4) (sp : 0<s) (member : k∈columns r s) :
    (labels N r k).card ≤ 1+H^2/(4*s) := by
  obtain ⟨interval,kr,_⟩ := mem_filter.mp member
  have sk := (mem_Ico.mp interval).1
  have kp := (pow_pos sp 2).trans_le sk
  let lo := (4*k*N-1).sqrt+1
  let hi := (4*k*N*(denominator r k+1)^2).sqrt / denominator r k
  change (Icc lo hi).card ≤ _
  rw [Nat.card_Icc]
  by_cases h : lo≤hi
  · have diff := width_sq (δ:=hi-lo) top ((integer_endpoints (z:=lo) Np kp kr).mpr ⟨le_rfl,h⟩)
      ((integer_endpoints (z:=hi) Np kp kr).mpr ⟨h,le_rfl⟩) (by omega)
    have scaled := Nat.mul_le_mul_right ((hi-lo)^2) (Nat.mul_le_mul_left 16 sk)
    have bound : 4*s*(hi-lo)≤H^2 := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      nlinarith only [scaled.trans_lt (diff.trans_le height)]
    have div := (Nat.le_div_iff_mul_le (by positivity : 0<4*s)).mpr
      (show (hi-lo)*(4*s)≤H^2 by simpa [mul_comm] using bound)
    omega
  · rw [Nat.sub_eq_zero_of_le (show hi+1≤lo by omega)]
    exact Nat.zero_le _

private theorem band_cap {N r H s : ℕ} (Np : 0<N) (top : N<(r+1)^3)
    (height : r+1≤H^4) (Hlo : 12≤H) (sp : 0<s) (sh : s≤H) :
    ((columns r s).biUnion (fun k => (labels N r k).image (fun z => (k,z)))).card≤H^2 := by
  classical
  have count : (columns r s).card≤2*s+1 := by
    have h := card_le_card (filter_subset (fun k => k≤r ∧ k^2≤r+1) (Ico (s^2) ((s+1)^2)))
    change (columns r s).card ≤ _ at h
    rw [Nat.card_Ico,show (s+1)^2=s^2+(2*s+1) by ring,Nat.add_sub_cancel_left] at h
    exact h
  let D := H^2/(4*s)
  have quot : D*(4*s)≤H^2 := Nat.div_mul_le_self _ _
  have ds : D≤s*D := Nat.le_mul_of_pos_left D sp
  have spare : 8*H+4≤H^2 := by nlinarith only [Nat.mul_le_mul_right H Hlo,Hlo]
  calc
    _ ≤ ∑ k ∈ columns r s, ((labels N r k).image (fun z => (k,z))).card := card_biUnion_le
    _ ≤ ∑ _k ∈ columns r s, (1+D) := sum_le_sum (fun k hk =>
      card_image_le.trans (row_cap Np top height sp hk))
    _ = (columns r s).card*(1+D) := by simp
    _ ≤ (2*s+1)*(1+D) := Nat.mul_le_mul_right _ count
    _ ≤ H^2 := by nlinarith only [quot,ds,spare,sh]

/-- Every possible fallback square-root call lies in this set when the lifted
decoder considers each admissible allocation. The count includes labels
before the congruence, coprimality and perfect-square filters. -/
theorem prefix_count {N r H : ℕ} (Np : 0<N) (top : N<(r+1)^3)
    (height : r+1≤H^4) (Hlo : 12≤H) : (early N r H).card≤H^3 := by
  classical
  unfold early
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _s ∈ Icc 1 H, H^2 := sum_le_sum (fun s hs =>
      band_cap Np top height Hlo (mem_Icc.mp hs).1 (mem_Icc.mp hs).2)
    _ = H^3 := by simp [Nat.card_Icc]; ring

set_option exponentiation.threshold 4096 in
/-- At 2,048 bits, all labels in the potentially unresolved prefix together
number at most 2^513, even if we scan every multiplier and retain all residues. -/
theorem full_width_prefix {N r : ℕ} (Np : 0<N) (bits : N<2^2048)
    (cube : r^3≤N) (top : N<(r+1)^3) : (early N r (2^171)).card≤2^513 ∧
    ∀ k z, (k,z)∈early N r (2^171) ↔ Window N r k z ∧ k^2≤r+1 := by
  have cap : r<2^683 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp
    exact (cube.trans_lt bits).trans_le (by decide +kernel)
  have height : r+1≤((2:ℕ)^171)^4 :=
    (show r+1≤2^683 by omega).trans (by decide +kernel)
  exact ⟨(prefix_count Np top height (by decide +kernel)).trans (by decide +kernel),
    fun _ _ => mem_early Np height⟩

/-- Count distinct labels that could trigger a generic square root, even if
the search visits every multiplier. Allocation-dependent modular costs and
the square roots used to compute window endpoints are counted separately. -/
theorem full_width_fallback_count {N r : ℕ} (Np : 0<N) (bits : N<2^2048)
    (cube : r^3≤N) (top : N<(r+1)^3) (rows : Finset (ℕ × ℕ))
    (calls : ∀ x ∈ rows, Window N r x.1 x.2 ∧ MayNeedRoot N x.1 x.2) :
    rows.card≤2^513 := by
  obtain ⟨budget,membership⟩ := full_width_prefix Np bits cube top
  apply (card_le_card ?_).trans budget
  rintro ⟨k,z⟩ h
  obtain ⟨win,need⟩ := calls (k,z) h
  exact (membership k z).mpr ⟨win,fallback_in_prefix top win need⟩

end PrimeFactors.QuotientStripGapRootBudget
