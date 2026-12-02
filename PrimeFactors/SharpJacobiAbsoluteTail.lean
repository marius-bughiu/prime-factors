import PrimeFactors.BoxSmoothedJacobiPrefix
import PrimeFactors.JacobiPrefixFourierBudget
import PrimeFactors.RationalPrefixOffsetParity

/-! # The absolute Fourier tail at one sharp Jacobi endpoint -/

namespace PrimeFactors.SharpJacobiAbsoluteTail
open Finset BoxSmoothedJacobiPrefix JacobiPrefixFourierBudget
open private PrimeFactors.BoxSmoothedJacobiPrefix.half_chord PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect from PrimeFactors.BoxSmoothedJacobiPrefix
open private PrimeFactors.JacobiPrefixFourierBudget.spectral PrimeFactors.JacobiPrefixFourierBudget.integer_correlation from PrimeFactors.JacobiPrefixFourierBudget

/-- Distance of a residue to zero on the cyclic grid. -/
def radius {N : ℕ} (x : ZMod N) := min x.val (-x).val

private theorem rank_cost {A : Type*} [DecidableEq A] (T : Finset A) (d : A→ℕ)
    (cap : ∀x∈T,(T.filter (fun y=>d y≤d x)).card ≤ 2*d x) :
    T.card^2 ≤ 4*∑x∈T,d x := by
  classical
  let before (x y : A) : ℕ := if d y≤d x then 1 else 0
  have double : T.card^2 ≤ ∑x∈T,∑y∈T,(before x y+before y x) := by
    calc
      _ = ∑_x∈T,∑_y∈T,(1:ℕ) := by simp [pow_two]
      _ ≤ _ := sum_le_sum (fun x _=>sum_le_sum (fun y _=>by
        dsimp [before]
        split_ifs <;> omega))
  have flipped : (∑x∈T,∑y∈T,before y x)=∑x∈T,∑y∈T,before x y := sum_comm
  simp only [sum_add_distrib,flipped] at double
  have one : (∑x∈T,∑y∈T,before x y) ≤ 2*∑x∈T,d x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    simpa only [before,sum_boole] using cap x hx
  omega

/-- At most two nonzero frequencies attain each positive radius after a
unit dilation. -/
theorem radius_count {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (nz : ∀x∈T,x≠0)
    (L : (ZMod N)ˣ) (M : ℕ) :
    (T.filter (fun y=>radius (L.val*y)≤M)).card≤2*M := by
  classical
  let A:=(Icc 1 M).image (fun j : ℕ=>(j:ZMod N))
  let B:=A.image Neg.neg
  have cover (y : ZMod N) (hy : y∈T.filter (fun j=>radius (L.val*j)≤M)) : L.val*y∈ A∪B := by
    obtain ⟨yi,yr⟩:=mem_filter.mp hy
    let z:=L.val*y
    have non : z≠0 := by
      intro zero
      apply nz y yi
      exact L.isUnit.mul_right_eq_zero.mp zero
    have pos (v : ZMod N) (vn : v≠0) : 0<v.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr vn)
    change min z.val (-z).val≤M at yr
    rcases (min_le_iff.mp yr) with left|right
    · exact mem_union_left _ (mem_image.mpr ⟨z.val,mem_Icc.mpr ⟨pos z non,left⟩,ZMod.natCast_zmod_val _⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨-z,mem_image.mpr ⟨(-z).val,mem_Icc.mpr ⟨pos _ (neg_ne_zero.mpr non),right⟩,
        ZMod.natCast_zmod_val _⟩,neg_neg _⟩
  have inj := card_le_card_of_injOn (fun y : ZMod N=>L.val*y) cover
    (fun _ _ _ _ eq=>L.isUnit.mul_left_cancel eq)
  have sizeA : A.card≤M := (card_image_le).trans (by simp)
  have sizeB : B.card≤M := card_image_le.trans sizeA
  exact inj.trans ((card_union_le ..).trans (by omega))

private theorem mapped_ranks {N : ℕ} [NeZero N] (T : Finset (ZMod N)) (nz : ∀x∈T,x≠0)
    (L : (ZMod N)ˣ) : T.card^2≤4*∑x∈T,radius (L.val*x) :=
  rank_cost T _ (fun _ _=>radius_count T nz L _)

private theorem chord_bound {N : ℕ} [NeZero N] (x : ZMod N) :
    4*(radius x:ℝ)/(N:ℝ)≤‖ZMod.stdAddChar (-x)-1‖ := by
  by_cases z : x=0
  · simp [z,radius]
  have neg:=ZMod.neg_val x
  rw [if_neg z] at neg
  by_cases h : x.val≤(-x).val
  · rw [radius,min_eq_left h,PrimeFactors.BoxSmoothedJacobiPrefix.char_reflect]
    exact PrimeFactors.BoxSmoothedJacobiPrefix.half_chord x (by omega)
  · rw [radius,min_eq_right (by omega : (-x).val≤x.val)]
    exact PrimeFactors.BoxSmoothedJacobiPrefix.half_chord (-x) (by omega)

private theorem interval_lower {N L : ℕ} [NeZero N] (bound : L≤N) (k : ZMod N) :
    2*(radius ((L:ZMod N)*k):ℝ)/(N:ℝ)≤‖ZMod.dft (interval L) k‖ := by
  let z:=ZMod.stdAddChar (-k)
  have cap : ‖z-1‖≤2 := by
    have h:=norm_sub_le z 1
    simpa [z,ZMod.stdAddChar_apply,one_add_one_eq_two] using h
  have product : ‖ZMod.dft (interval L) k‖*‖z-1‖=‖ZMod.stdAddChar (-((L:ZMod N)*k))-1‖ := by
    rw [interval_dft bound,←norm_mul,geom_sum_mul]
    simp only [z,←AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]
  have a:=chord_bound ((L:ZMod N)*k)
  rw [←product] at a
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos N : 0<(N:ℝ))] at a ⊢
  nlinarith only [a,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cap (norm_nonneg (ZMod.dft (interval L) k))) (Nat.cast_nonneg (α:=ℝ) N)]

private theorem gauss_norm {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (k : ZMod (p*q)) (unit : IsUnit k) :
    ‖ZMod.dft (fun x=> (jacobi (p*q) x:ℂ)) (-k)‖=Real.sqrt (p*q) := by
  let f (x : ZMod (p*q)) : ℂ:=jacobi (p*q) x
  let u (x : ZMod (p*q)) : ℂ:=(1:DirichletCharacter ℂ (p*q)) x
  have equ : correlation f = ZMod.dft u := by
    funext h
    have corr:=PrimeFactors.JacobiPrefixFourierBudget.integer_correlation ne op oq h
    have ram:=principal_dft_at_nat hp.out hq.out ne h.val
    rw [ZMod.natCast_zmod_val] at ram
    rw [ram]
    simpa [f,correlation,apply_ite] using congrArg (Int.castRingHom ℂ) corr
  have ps:=PrimeFactors.JacobiPrefixFourierBudget.spectral f (-k)
  rw [equ,ZMod.dft_dft] at ps
  change ((p*q:ℕ):ℂ)*u (- -k)=_ at ps
  rw [neg_neg,show u k=1 from MulChar.one_apply unit,mul_one] at ps
  have eq : ‖ZMod.dft f (-k)‖^2=(p:ℝ)*q := by exact_mod_cast ps.symm
  rw [←eq,Real.sqrt_sq (norm_nonneg _)]

/-- The sum of the actual per-mode magnitudes after inverse-transform
normalization. A triangle-inequality rounding certificate requires this
quantity to be below 1/2 for the set of discarded modes. -/
noncomputable def absoluteTail {N : ℕ} [NeZero N] (L : ℕ) (T : Finset (ZMod N)) : ℝ :=
  (∑ k∈T, ‖ZMod.dft (fun x=>(jacobi N x:ℂ)) (-k)*ZMod.dft (interval L) k‖)/(N:ℝ)

/-- The number m of discarded unit modes obeys m² < N√N for every
sharp interval with unit length whose absolute tail certifies rounding. -/
theorem omitted {p q L : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (le : L≤p*q) (cop : L.Coprime (p*q))
    (T : Finset (ZMod (p*q))) (units : ∀k∈T,IsUnit k) (round : absoluteTail L T<1/2) :
    (T.card:ℝ)^2 < (p:ℝ)*q*Real.sqrt (p*q) := by
  let N:=p*q
  let B:ℝ:=N
  let X:=Real.sqrt B
  have bp : 0<B := by dsimp [B,N]; exact_mod_cast Nat.mul_pos hp.out.pos hq.out.pos
  haveI : Fact (1<p*q) := ⟨by nlinarith [hp.out.two_le,hq.out.two_le]⟩
  haveI : Nontrivial (ZMod (p*q)) := ZMod.nontrivial_iff.mpr (Nat.ne_of_gt (Fact.out : 1<p*q))
  have xp : 0<X := Real.sqrt_pos.mpr bp
  have xs : X^2=B := Real.sq_sqrt bp.le
  let u:=ZMod.unitOfCoprime L cop
  have rank:=mapped_ranks T (fun k hk=>(units k hk).ne_zero) u
  let R (k : ZMod N):=radius ((L:ZMod N)*k)
  have rank' : (T.card:ℝ)^2≤4*(∑k∈T,(R k:ℝ)) := by
    exact_mod_cast rank
  have allk (k : ZMod N) (hk:k∈T) :
      2*(R k:ℝ)/B * X ≤ ‖ZMod.dft (fun x=>(jacobi N x:ℂ)) (-k)*ZMod.dft (interval L) k‖ := by
    rw [norm_mul,gauss_norm ne op oq k (units k hk),mul_comm]
    have h:=mul_le_mul_of_nonneg_right (interval_lower le k) xp.le
    simpa only [X,B,N,R,Nat.cast_mul,mul_comm (Real.sqrt _)] using h
  have tot:=sum_le_sum allk
  simp only [←sum_mul,←sum_div,←mul_sum] at tot
  change (∑k∈T,_) / B < 1/2 at round
  rw [div_lt_iff₀ bp] at round
  have line : 2*(∑k∈T,(R k:ℝ))*X < B^2/2 := by
    have w:=tot.trans_lt round
    rw [div_mul_eq_mul_div,div_lt_iff₀ bp] at w
    linarith
  have h : (T.card:ℝ)^2 * X < B^2 := by nlinarith only [line,mul_le_mul_of_nonneg_right rank' xp.le]
  have out : (T.card:ℝ)^2 < B*X := by
    apply (lt_of_mul_lt_mul_right (a:=X) ?_ xp.le)
    nlinarith only [h,congrArg (B*·) xs]
  simpa only [B,N,Nat.cast_mul,X] using out

open private PrimeFactors.RationalPrefixOffsetParity.unit_in_window
  PrimeFactors.RationalPrefixOffsetParity.residue_pos from PrimeFactors.RationalPrefixOffsetParity

/-- Both possible interval lengths at a proper rational endpoint are units
whenever the denominator is coprime to N and below the least factor. -/
theorem rational_lengths {N d j : ℕ} (cop : d.Coprime N) (jp : 0<j) (proper : j<d)
    (small : d<N.minFac) : (j*N/d).Coprime N ∧ (j*N/d+1).Coprime N := by
  let A:=j*N/d
  have rempos:=PrimeFactors.RationalPrefixOffsetParity.residue_pos cop jp proper
  have window (x : ℕ) (low : A<x+1) (high : x≤A+1) : x.Coprime N :=
    PrimeFactors.RationalPrefixOffsetParity.unit_in_window (jp.trans proper) rfl rempos
      (by simpa using small.le : d*1≤N.minFac) low high
  exact ⟨window A (by omega) (by omega),window (A+1) (by omega) le_rfl⟩

/-- At the first-eighth endpoint for 697 at most 135 of 640 unit modes
can be omitted under the unpaired absolute certificate. -/
theorem first_eighth_697 (T : Finset (ZMod 697)) (units : ∀k∈T, IsUnit k)
    (round : absoluteTail 88 T<1/2) : T.card≤135 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  letI : Fact (Nat.Prime 41) := ⟨by decide⟩
  have b:=omitted (p:=17) (q:=41) (L:=88) (by decide) (by decide) (by decide)
    (by decide) (by decide) T units round
  norm_num only [Nat.cast_ofNat,Nat.reduceMul, Nat.ofNat_pos, Nat.ofNat_nonneg] at b
  have small : Real.sqrt 697 < (53:ℝ)/2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  by_contra! h
  have sz : (136:ℝ)≤T.card := by exact_mod_cast h
  have hi := b.trans (mul_lt_mul_of_pos_left small (by norm_num : (0:ℝ)<697))
  have low := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤136) sz 2
  norm_num at hi low
  linarith

end PrimeFactors.SharpJacobiAbsoluteTail
