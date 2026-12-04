import PrimeFactors.SignedBandResidueGrid
import PrimeFactors.SignedBandResidueSieve
import PrimeFactors.OddPrefixThirdWindow

/-! # Mixing of actual ternary assignments of a fixed signed word

Each indexed digit independently goes to the first group, the second group,
or the residual. The histogram counts all three choices, including repeated
endpoints. Every signed power of two acts by a unit at an odd modulus. -/
namespace PrimeFactors.SignedBandResidueMixing
open Finset SignedBinaryWeight
open private PrimeFactors.OddPrefixThirdWindow.phase from PrimeFactors.OddPrefixThirdWindow
open scoped Classical
set_option exponentiation.threshold 16384

abbrev Grid (m : ℕ) := ZMod m × ZMod m
variable {m : ℕ} [NeZero m]

private noncomputable abbrev χ (x : ZMod m) := ZMod.stdAddChar x
private theorem char_norm (x : ZMod m) : ‖χ x‖=1 := by simp [χ,ZMod.stdAddChar_apply]

/-- Largest possible real part of any nonidentity m-th root of unity. -/
private theorem real_le {x : ZMod m} (nz : x≠0) :
    (χ x).re≤Real.cos (2*Real.pi/m) := by
  have pos : (0:ℝ)<m := by exact_mod_cast NeZero.pos m
  have one {y : ZMod m} (live : y≠0) (first : 2*y.val≤m) :
      (χ y).re≤Real.cos (2*Real.pi/m) := by
    have low : 1≤(y.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_eq_zero y).not.mpr live)
    have hi : 2*(y.val:ℝ)≤m := by exact_mod_cast first
    rw [χ,PrimeFactors.OddPrefixThirdWindow.phase]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · apply (div_le_iff₀ pos).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le]
    · apply div_le_div_of_nonneg_right _ pos.le
      nlinarith only [mul_le_mul_of_nonneg_left low (show 0≤2*Real.pi by positivity)]
  by_cases small : 2*x.val≤m
  · exact one nz small
  · haveI : NeZero x := ⟨nz⟩
    have neg := ZMod.val_neg_of_ne_zero x
    have other := one (neg_ne_zero.mpr nz) (by omega)
    simpa only [χ,←OddPrefixSineWave.conjugate,Complex.conj_re] using other

private theorem chord (x : ZMod m) :
    ‖χ x-1‖^2=2-2*(χ x).re := by
  have norm := congrArg (·^2) (char_norm x)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.one_re,Complex.sub_im,
    Complex.one_im,sub_zero,one_pow] at norm ⊢
  nlinarith only [norm]

private theorem between (x y : ZMod m) : ‖χ x-χ y‖=‖χ (x-y)-1‖ := by
  have eq : χ x-χ y=(χ (x-y)-1)*χ y := by
    rw [sub_mul,one_mul,χ,χ,←AddChar.map_add_eq_mul,sub_add_cancel]
  rw [eq,norm_mul,char_norm,mul_one]

private theorem three_chords (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    ‖1+a+b‖^2+‖a-1‖^2+‖b-1‖^2+‖a-b‖^2=9 := by
  replace ha := congrArg (·^2) ha
  replace hb := congrArg (·^2) hb
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im,one_pow] at ha hb ⊢
  nlinarith only [ha,hb]

/-- Unnormalized multiplier. Dividing by 3 gives the per-digit rate. -/
noncomputable def scale (m : ℕ) : ℝ := Real.sqrt (5+4*Real.cos (2*Real.pi/m))

private theorem multiplier {x y : ZMod m} (live : x≠0 ∨ y≠0) :
    ‖1+χ x+χ y‖≤scale m := by
  let c := Real.cos (2*Real.pi/m)
  have bound {u : ZMod m} (h : u≠0) : 2-2*c≤‖χ u-1‖^2 := by rw [chord]; linarith only [real_le h]
  have budget := three_chords (χ x) (χ y) (char_norm _) (char_norm _)
  rw [between] at budget
  have enough : ‖1+χ x+χ y‖^2≤5+4*c := by
    by_cases left : x=0
    · have right := live.resolve_left (by simp [left])
      have different : x-y≠0 := sub_ne_zero.mpr (by simpa [left] using Ne.symm right)
      linarith only [budget,bound right,bound different,sq_nonneg ‖χ x-1‖]
    by_cases right : y=0
    · have different : x-y≠0 := by simpa [right] using left
      linarith only [budget,bound left,bound different,sq_nonneg ‖χ y-1‖]
    linarith only [budget,bound left,bound right,sq_nonneg ‖χ (x-y)-1‖]
  exact Real.le_sqrt_of_sq_le enough

private noncomputable def wave (k z : Grid m) : ℂ := χ (k.1*z.1)*χ (k.2*z.2)
private theorem wave_norm (k z : Grid m) : ‖wave k z‖=1 := by simp only [wave,norm_mul,char_norm,mul_one]

private theorem wave_add (k a b : Grid m) : wave k (a+b)=wave k a*wave k b := by
  simp only [wave,Prod.fst_add,Prod.snd_add,mul_add,χ,AddChar.map_add_eq_mul]; ring

private noncomputable def reduce (z : ℤ×ℤ) : Grid m := (z.1,z.2)

private noncomputable def transform (k : Grid m) (rows : List (ℤ×ℤ)) : ℂ :=
  (rows.map (fun x=>wave k (reduce x))).sum

private theorem transfer (k : Grid m) (d : Digit) (w : List Digit) :
    transform k (SignedBandResidueSieve.integerEndpoints (d::w))=
      (1+χ (k.1*(term d:ZMod m))+χ (k.2*(term d:ZMod m)))*
        transform k (SignedBandResidueSieve.integerEndpoints w) := by
  let rows := SignedBandResidueSieve.integerEndpoints w
  have left (x : ℤ×ℤ) : wave k (reduce (x.1+term d,x.2))=wave k (reduce x)*χ (k.1*(term d:ZMod m)) := by
    have eq : reduce (x.1+term d,x.2) = reduce x+((term d:ZMod m),0) := by simp [reduce]
    rw [eq,wave_add]; simp [wave,χ]
  have right (x : ℤ×ℤ) : wave k (reduce (x.1,x.2+term d))=wave k (reduce x)*χ (k.2*(term d:ZMod m)) := by
    have eq : reduce (x.1,x.2+term d) = reduce x+(0,(term d:ZMod m)) := by simp [reduce]
    rw [eq,wave_add]; simp [wave,χ]
  simp only [transform,SignedBandResidueSieve.integerEndpoints,List.map_append,List.map_map,List.sum_append,
    Function.comp_def,left,right,List.sum_map_mul_right]
  ring

omit [NeZero m] in

private theorem unit_digit (odd : Odd m) (d : Digit) : IsUnit (term d:ZMod m) := by
  have two : IsUnit (2:ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr odd.coprime_two_left
  cases h : d.2 <;> simpa [term,sign,h] using two.pow d.1

private theorem spectral (odd : Odd m) (w : List Digit) {k : Grid m} (nz : k≠0) :
    ‖transform k (SignedBandResidueSieve.integerEndpoints w)‖≤(scale m)^w.length := by
  induction w with
  | nil => simp [transform,SignedBandResidueSieve.integerEndpoints,reduce,wave,χ]
  | cons d w ih =>
    rw [transfer,norm_mul,List.length_cons,pow_succ,mul_comm ((scale m)^w.length)]
    apply mul_le_mul _ ih (norm_nonneg _) (Real.sqrt_nonneg _)
    apply multiplier
    by_contra! contra
    have unit := unit_digit odd d
    have kill {a : ZMod m} (h : a*(term d:ZMod m)=0) : a=0 :=
      unit.mul_right_cancel (by simpa only [zero_mul] using h)
    exact nz (Prod.ext (kill contra.1) (kill contra.2))

private theorem ortho (z : Grid m) : ∑ k : Grid m,wave k z = if z=0 then (m:ℂ)^2 else 0 := by
  rcases z with ⟨x,y⟩
  simp only [Fintype.sum_prod_type,wave,←mul_sum,←sum_mul,χ,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m),ZMod.card]
  by_cases a : x=0 <;> by_cases b : y=0 <;> simp [a,b,Prod.ext_iff,sq]

private noncomputable def hist (m : ℕ) [NeZero m] (rows : List (ℤ×ℤ)) (z : Grid m) :=
  (rows.map (reduce (m:=m))).count z

private theorem inversion (rows : List (ℤ×ℤ)) (z : Grid m) :
    ∑ k : Grid m, transform k rows * wave k (-z)=(m:ℂ)^2*(hist m rows z:ℕ) := by
  induction rows with
  | nil => simp [transform,hist]
  | cons x rows ih =>
    simp only [transform,List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,←wave_add] at ih ⊢
    rw [ortho,ih]
    simp only [hist,List.map_cons,List.count_cons,beq_iff_eq,add_neg_eq_zero]
    by_cases same : reduce x=z <;> simp [same,add_comm,mul_add]

private theorem at_zero (w : List Digit) (z : Grid m) :
    transform (0 : Grid m) (SignedBandResidueSieve.integerEndpoints w)*wave 0 (-z)=(3:ℂ)^w.length := by
  have zero (u : Grid m) : wave 0 u=1 := by simp [wave,χ]
  rw [zero,mul_one]
  induction w with
  | nil => simp [transform,SignedBandResidueSieve.integerEndpoints,zero]
  | cons d w ih => rw [transfer,ih]; simp [χ,pow_succ]; ring

/-- Each cell count is for the colorings of this exact word. No assumption
on the distribution of exponents or signs is used. -/
noncomputable def ways (m : ℕ) [NeZero m] (w : List Digit) (z : Grid m) :=
  hist m (SignedBandResidueSieve.integerEndpoints w) z

theorem pointwise (odd : Odd m) (w : List Digit) (z : Grid m) :
    |(m:ℝ)^2*ways m w z-3^w.length|≤((m:ℝ)^2-1)*(scale m)^w.length := by
  let G : Finset (Grid m) := univ.erase 0
  let A (k : Grid m) := transform k (SignedBandResidueSieve.integerEndpoints w)*wave k (-z)
  have cut : ∑ k∈G,A k=(m:ℂ)^2*(ways m w z:ℕ)-(3:ℂ)^w.length := by
    have split := sum_erase_add (s:=univ) A (mem_univ 0)
    have dc := at_zero w z
    have inv := inversion (SignedBandResidueSieve.integerEndpoints w) z
    change ∑ k∈G,A k + A 0 = ∑ k, A k at split
    change A 0=_ at dc
    change ∑ k, A k = (m:ℂ)^2*(ways m w z:ℕ) at inv
    rw [dc,inv] at split
    exact eq_sub_of_add_eq split
  have cap : ‖∑ k∈G,A k‖≤∑ _k∈G,(scale m)^w.length := by
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro k hk
    simpa only [A,norm_mul,wave_norm,mul_one] using spectral odd w (mem_erase.mp hk).1
  have card : (G.card:ℝ)=(m:ℝ)^2-1 := by
    simp [G,card_erase_of_mem,Grid,Fintype.card_prod,ZMod.card,
      Nat.cast_sub (show 1≤m*m from Nat.mul_pos (NeZero.pos m) (NeZero.pos m)),sq]
  rw [cut,sum_const,nsmul_eq_mul,card] at cap
  change ‖((m:ℝ)^2*ways m w z-3^w.length:ℝ)‖≤_
  simpa only [←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using cap

private noncomputable def cells (m n : ℕ) [NeZero m] : Finset (Grid m) :=
  univ.filter (fun z => IsSquare (SignedBandResidueGrid.disc (n:ZMod m) z.1 z.2))

private theorem cells_card (n : ℕ) : (cells m n).card=SignedBandResidueGrid.count m n := by
  classical
  simp only [SignedBandResidueGrid.count,Nat.card_eq_fintype_card,Fintype.card_subtype,cells]

/-- Number of passing colorings, preserving their multiplicities. -/
noncomputable def accepted (m n : ℕ) [NeZero m] (w : List Digit) := ∑ z∈cells m n, ways m w z

/-- The survivor count is exactly the number of listed integer colorings
whose reduced discriminant is a square. -/
theorem accepted_eq_filter (n : ℕ) (w : List Digit) :
    accepted m n w=((SignedBandResidueSieve.integerEndpoints w).filter (fun x=>
      decide (IsSquare (SignedBandResidueGrid.disc (n:ZMod m) x.1 x.2)))).length := by
  let G := cells m n
  have count (rows : List (ℤ×ℤ)) : (∑ z∈G,hist m rows z)=
      (rows.filter (fun x=>decide (reduce (m:=m) x∈G))).length := by
    induction rows with
    | nil => simp [hist]
    | cons x rows ih =>
      simp only [hist,List.map_cons,List.count_cons,beq_iff_eq,
        sum_add_distrib,Finset.sum_ite_eq,Pi.one_apply] at ih ⊢
      by_cases good : reduce (m:=m) x∈G <;> simp [ih,good,List.filter_cons]
  change ∑ z∈G,hist m (SignedBandResidueSieve.integerEndpoints w) z=_
  rw [count]
  simp [G,cells,reduce]

noncomputable def fraction (m n : ℕ) [NeZero m] (w : List Digit) : ℝ :=
  (accepted m n w:ℝ)/(3:ℝ)^w.length

/-- All colorings of the given word versus the uniform full-grid square rate.
The upper bound is valid for every word, including repeated positions. -/
theorem error (odd : Odd m) (n : ℕ) (w : List Digit) :
    |fraction m n w-(SignedBandResidueGrid.count m n:ℝ)/(m:ℝ)^2| ≤
      (SignedBandResidueGrid.count m n:ℝ)*(scale m/3)^w.length := by
  let C := (SignedBandResidueGrid.count m n:ℝ)
  let T := (3:ℝ)^w.length
  let M := (m:ℝ)^2
  have pm : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have hm : 0<M := by positivity
  have ht : 0<T := by positivity
  have cap : |M*(accepted m n w:ℝ)-C*T|≤C*(M-1)*(scale m)^w.length := by
    have expand : M*(accepted m n w:ℝ)-C*T =
        ∑ z∈cells m n,(M*ways m w z-T) := by
      rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,cells_card]
      simp only [accepted,Nat.cast_sum,C]
    rw [expand]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (fun z (_ : z∈cells m n) => pointwise odd w z)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,cells_card]
    dsimp only [C,M]; ring
  have eq : fraction m n w-C/M = (M*(accepted m n w:ℝ)-C*T)/(M*T) := by
    change (accepted m n w:ℝ)/T-C/M=_
    field_simp; ring
  rw [show (SignedBandResidueGrid.count m n:ℝ)/(m:ℝ)^2=C/M from rfl,eq,abs_div,abs_of_pos (mul_pos hm ht)]
  apply (div_le_iff₀ (mul_pos hm ht)).mpr
  rw [div_pow]
  change _ ≤ (C*((scale m)^w.length/T))*(M*T)
  have hc : 0≤C:=by dsimp only [C]; positivity
  have hs : 0≤(scale m)^w.length := pow_nonneg (Real.sqrt_nonneg _) _
  calc
    _ ≤ C*(M-1)*(scale m)^w.length := cap
    _ ≤ C*M*(scale m)^w.length := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) hs
    _ = _ := by field_simp; ring

omit [NeZero m] in
theorem contracting (h : 2≤m) : scale m/3<1 := by
  have large : 2≤(m:ℝ) := by exact_mod_cast h
  have pos : 0<(m:ℝ) := by linarith
  have strict := Real.strictAntiOn_cos (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show 2*Real.pi/m∈Set.Icc 0 Real.pi from ⟨by positivity,(div_le_iff₀ pos).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left large Real.pi_pos.le])⟩) (by positivity)
  rw [Real.cos_zero] at strict
  have bound : 0≤5+4*Real.cos (2*Real.pi/m) := by linarith [Real.neg_one_le_cos (2*Real.pi/m)]
  dsimp only [scale]
  nlinarith only [Real.sq_sqrt bound,strict,Real.sqrt_nonneg (5+4*Real.cos (2*Real.pi/m))]

private theorem at15 {n : ℕ} (cop : n.Coprime 15) : SignedBandResidueGrid.count 15 n=90 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nod (p : ℕ) (big : 1<p) (d : p∣15) : ¬p∣n := by
    intro w
    have h := Nat.dvd_gcd w d
    rw [cop.gcd_eq_one] at h
    exact (by omega : p≠1) (Nat.dvd_one.mp h)
  have h3 := SignedBandResidueGrid.unit_count (ℓ:=3) (by decide) (nod 3 (by decide) (by decide))
  have h5 := SignedBandResidueGrid.unit_count (ℓ:=5) (by decide) (nod 5 (by decide) (by decide))
  have free : Squarefree 15 := (Nat.squarefree_mul (by decide : Nat.Coprime 3 5)).mpr
    ⟨Nat.prime_three.squarefree,(show Nat.Prime 5 by decide).squarefree⟩
  have factors : (15:ℕ).primeFactors={3,5} := by
    rw [show (15:ℕ)=3*5 by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors,(show Nat.Prime 5 by decide).primeFactors]; rfl
  rw [SignedBandResidueGrid.wheel free,prod_coe_sort (15:ℕ).primeFactors
    (fun p => SignedBandResidueGrid.count p n),factors]
  simp [h3,h5]

private theorem rate15 : scale 15/3≤(983/1000:ℝ) := by
  have step := Real.cos_le_cos_of_nonneg_of_le_pi (x:=Real.pi/8) (y:=2*Real.pi/15)
    (by positivity) (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  rw [Real.cos_pi_div_eight] at step
  have lo : 0≤(2:ℝ)+Real.sqrt 2 := by positivity
  have r : Real.sqrt 2≤1415/1000 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have r' : Real.sqrt (2+Real.sqrt 2)≤1848/1000 := by nlinarith only [r,Real.sq_sqrt lo]
  have ok : 0≤5+4*Real.cos (2*Real.pi/15) := by linarith [Real.neg_one_le_cos (2*Real.pi/15)]
  change Real.sqrt (5+4*Real.cos (2*Real.pi/15))/3≤983/1000
  nlinarith only [step,r',Real.sq_sqrt ok]

private theorem cap {m n h : ℕ} [NeZero m] {R : ℝ} (odd : Odd m) (w : List Digit)
    (enough : h≤w.length) (rate : scale m/3≤R) (above : R≤1) :
    |fraction m n w-(SignedBandResidueGrid.count m n:ℝ)/(m:ℝ)^2| ≤
      (SignedBandResidueGrid.count m n:ℝ)*R^h := by
  have positive : 0≤scale m/3 := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  exact (error odd n w).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ positive rate _).trans (pow_le_pow_of_le_one (positive.trans rate) above enough))
    (Nat.cast_nonneg _))

/-- Every fixed word of this weight gives between 39.9% and 40.1%
survival at modulus 15 when the input is coprime to 15. -/
theorem fifteen_672 {n : ℕ} (cop : n.Coprime 15) (w : List Digit) (enough : 672≤w.length) :
    |fraction 15 n w-2/5|<1/1000 := by
  have bound := cap (m:=15) (n:=n) (by decide) w enough rate15 (by norm_num)
  rw [at15 cop] at bound
  norm_num1 at bound
  exact bound.trans_lt (by norm_num1)

/-- At 512 occupied digits, the certified interval is 38.6%–41.4%. -/
theorem fifteen_512 {n : ℕ} (cop : n.Coprime 15) (w : List Digit) (enough : 512≤w.length) :
    |fraction 15 n w-2/5|<14/1000 := by
  have bound := cap (m:=15) (n:=n) (by decide) w enough rate15 (by norm_num)
  rw [at15 cop] at bound
  norm_num1 at bound
  exact bound.trans_lt (by norm_num1)

private theorem rate5 : scale 5/3≤(883/1000:ℝ) := by
  have step := Real.cos_le_cos_of_nonneg_of_le_pi (x:=Real.pi/3) (y:=2*Real.pi/5)
    (by positivity) (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
  rw [Real.cos_pi_div_three] at step
  have ok : 0≤5+4*Real.cos (2*Real.pi/5) := by linarith [Real.neg_one_le_cos (2*Real.pi/5)]
  change Real.sqrt (5+4*Real.cos (2*Real.pi/5))/3≤883/1000
  nlinarith only [step,Real.sq_sqrt ok]

/-- At modulus five, 64 digits already place survival between 59% and 61%. -/
theorem five_64 {n : ℕ} (unit : ¬5∣n) (w : List Digit) (enough : 64≤w.length) :
    |fraction 5 n w-3/5|<1/100 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have bound := cap (m:=5) (n:=n) (by decide) w enough rate5 (by norm_num)
  rw [SignedBandResidueGrid.unit_count (ℓ:=5) (by decide) unit] at bound
  norm_num1 at bound
  exact bound.trans_lt (by norm_num1)

end PrimeFactors.SignedBandResidueMixing
