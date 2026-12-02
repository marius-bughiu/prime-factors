import PrimeFactors.OddGridCubicSmooth
import PrimeFactors.OddGridCosineMoment
import PrimeFactors.OddPrefixSineSites

/-! # Comparisons with no short odd relation disagree near half the time -/

namespace PrimeFactors.OddGridNearHalf
open Finset OddGridHarmonics OddGridCubicSmooth OddPrefixSineWave OddPrefixShiftKernel

private noncomputable def mark (x : ℝ) : ℝ := if x<0 then -1 else 1

private theorem abs_mark (x : ℝ) : |mark x|=1 := by unfold mark; split <;> norm_num

private theorem mark_mul {x y : ℝ} (nx : x≠0) (ny : y≠0) : mark (x*y)=mark x*mark y := by
  rcases lt_or_gt_of_ne nx with xneg|xpos <;> rcases lt_or_gt_of_ne ny with yneg|ypos <;>
    simp_all [mark,mul_neg_iff,not_lt_of_gt,not_lt_of_ge]

private theorem error_one (n : ℕ) {x : ℝ} (hx : |x|≤1) (nz : x≠0) :
    |mark x-smooth n x| ≤ (1-x^2)^(2^n) := by
  let y:=smooth n x
  have b : |y|≤1 := (bounds n hx).1
  have sq : y^2≤|y| := by
    simpa [←sq, sq_abs] using mul_le_of_le_one_right (abs_nonneg y) b
  have eq : |mark x-y|=1-|y| := by
    rcases lt_or_gt_of_ne nz with h|h
    · have h' : y<0 := (signs n hx).1.mpr h
      rw [mark,if_pos h,abs_of_neg h',abs_of_nonpos (by linarith [(abs_le.mp b).1] : -1-y≤0)]
      ring
    · have h' : 0<y := (signs n hx).2.mpr h
      rw [mark,if_neg (not_lt_of_gt h),abs_of_pos h',abs_of_nonneg (by linarith [(abs_le.mp b).2] : 0≤1-y)]
  change |mark x-y|≤_
  rw [eq]
  exact (by linarith : 1-|y|≤1-y^2).trans (bounds n hx).2

private theorem product_error {x y u v : ℝ} (hx : |x|≤1) (hv : |v|≤1) :
    |x*y-u*v|≤|x-u|+|y-v| := by
  calc
    _ = |x*(y-v)+(x-u)*v| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (by
      rw [abs_mul,abs_mul]
      linarith [mul_le_of_le_one_left (abs_nonneg (y-v)) hx,
        mul_le_of_le_one_right (abs_nonneg (x-u)) hv])

private theorem smooth_zero (n : ℕ) : smooth n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [smooth,ih]

private theorem compare {l : ℕ} [Fact l.Prime] (lo : Odd l) (n : ℕ) (u v w z : (ZMod l)ˣ)
    {t : ZMod l} (nz : t≠0) :
    let a:=sine (t*u.val); let b:=sine (t*v.val); let c:=sine (t*w.val); let e:=sine (t*z.val)
    |mark (a*b*c*e)-smooth n a*smooth n b*smooth n c*smooth n e|≤
      (1-a^2)^(2^n)+(1-b^2)^(2^n)+(1-c^2)^(2^n)+(1-e^2)^(2^n) := by
  dsimp only
  have non (x : (ZMod l)ˣ) := sine_ne_zero lo (mul_ne_zero nz x.ne_zero)
  rw [mark_mul (mul_ne_zero (mul_ne_zero (non u) (non v)) (non w)) (non z),
    mark_mul (mul_ne_zero (non u) (non v)) (non w), mark_mul (non u) (non v)]
  have ep (x : (ZMod l)ˣ) := error_one n (sine_le_one (t*x.val)) (non x)
  have bd (x : (ZMod l)ˣ) := (bounds n (sine_le_one (t*x.val))).1
  let a:=sine (t*u.val); let b:=sine (t*v.val); let c:=sine (t*w.val); let e:=sine (t*z.val)
  have h1:=product_error (x:=mark a) (y:=mark b) (u:=smooth n a) (v:=smooth n b) (abs_mark _).le (bd v)
  have h2:=product_error (x:=mark a*mark b) (y:=mark c) (u:=smooth n a*smooth n b) (v:=smooth n c)
    (by simp [abs_mul,abs_mark]) (bd w)
  have h3:=product_error (x:=mark a*mark b*mark c) (y:=mark e) (u:=smooth n a*smooth n b*smooth n c)
    (v:=smooth n e) (by simp [abs_mul,abs_mark]) (bd z)
  exact h3.trans (add_le_add (h2.trans (add_le_add (h1.trans (add_le_add (ep u) (ep v))) (ep w))) (ep z))

/-- Hamming distance on the positive half of the grid. -/
noncomputable def distance {l : ℕ} (a b c e : (ZMod l)ˣ) : ℕ :=
  ((Icc 1 (l/2)).filter (fun j : ℕ=>column a j+column b j≠column c j+column e j)).card

/-- The discrepancy between twice the negative-site count and the number of
nonzero sites is bounded by four explicit cosine moments. -/
theorem finite_bound {l : ℕ} [Fact l.Prime] (lo : Odd l) (n : ℕ) (a b c e : (ZMod l)ˣ)
    (large : 2*2^n<l) (free : NoRelation (3^n) a.val b.val c.val e.val) :
    let m:=2^n
    (4:ℝ)^m*|(l:ℝ)-1-4*(distance a b c e:ℝ)| ≤
      4*((l:ℝ)*((2*m).choose m:ℕ)-4^m) := by
  classical
  let m:=2^n
  let S:=(univ : Finset (ZMod l)).erase 0
  let P:=signal a.val b.val c.val e.val
  let F (t : ZMod l):=smooth n (sine (t*a.val))*smooth n (sine (t*b.val))*
    smooth n (sine (t*c.val))*smooth n (sine (t*e.val))
  let C (x : (ZMod l)ˣ) (t : ZMod l):=(1-sine (t*x.val)^2)^m
  have calcF : ∑t∈S,F t=0 := by
    have eq:=sum_erase_add univ F (mem_univ (0 : ZMod l))
    have z : F 0=0 := by simp [F,sine,smooth_zero]
    rw [z,add_zero] at eq
    exact eq.trans (signed_sum n free)
  have cardS : (S.card:ℝ)=(l:ℝ)-1 := by
    have pos:=(Fact.out : l.Prime).pos
    simp [S,card_erase_of_mem,ZMod.card,Nat.cast_sub (by omega : 1≤l)]
  have pc : (S.filter (fun t=>P t<0)).card = 2*distance a b c e := by
    have eq : S.filter (fun t=>P t<0)=univ.filter (fun t=>P t<0) := by
      ext t
      by_cases h : t=0
      · simp [S,h,P,signal,sine]
      · simp [S,h]
    rw [eq]
    exact OddPrefixSineSites.negative_sites lo a b c e
  have marks : ∑t∈S,mark (P t)=(l:ℝ)-1-4*(distance a b c e:ℝ) := by
    calc
      _ = ∑t∈S,(1-2*(if P t<0 then (1:ℝ) else 0)) := by
        apply sum_congr rfl
        intro t _
        unfold mark
        split <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,cardS,pc]
        push_cast
        ring
  have momentC (x : (ZMod l)ˣ) :
      (4:ℝ)^m*(∑t∈S,C x t)=(l:ℝ)*((2*m).choose m:ℕ)-4^m := by
    have eq:=sum_erase_add univ (C x) (mem_univ (0:ZMod l))
    have z : C x 0=1 := by simp [C,sine]
    rw [z] at eq
    have full:=OddGridCosineMoment.moment large x
    change 4^m*(∑t,C x t)=_ at full
    rw [←eq,mul_add,mul_one] at full
    linarith
  have diff : |(l:ℝ)-1-4*(distance a b c e:ℝ)| ≤
      ∑t∈S,(C a t+C b t+C c t+C e t) := by
    rw [←marks,←sub_zero (∑t∈S,mark (P t)),←calcF,←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro t ht
    exact compare lo n a b c e (ne_of_mem_erase ht)
  change 4^m* _ ≤ _
  simp only [sum_add_distrib] at diff
  have h:=mul_le_mul_of_nonneg_left diff (by positivity : 0≤(4:ℝ)^m)
  simp only [mul_add,momentC] at h
  linarith

/-- For every eligible comparison the fraction of half-grid sites disagreeing
is within twice the normalized central binomial coefficient of one half. -/
theorem relative {l : ℕ} [Fact l.Prime] (lo : Odd l) (n : ℕ) (a b c e : (ZMod l)ˣ)
    (large : 2*2^n<l) (free : NoRelation (3^n) a.val b.val c.val e.val) :
    let m:=2^n
    |(distance a b c e : ℝ)/(l/2 : ℕ)-1/2| ≤ 2*((2*m).choose m : ℕ)/(4:ℝ)^m := by
  let m:=2^n
  let M:ℝ:=(l/2:ℕ)
  let D:ℝ:=distance a b c e
  let B:ℝ:=4^m
  let C:ℝ:=(2*m).choose m
  have Bp : 0<B := by dsimp [B]; positivity
  have Mp : 0<M := by
    have := (Fact.out : l.Prime).two_le
    dsimp [M]
    exact_mod_cast (show 0<l/2 by omega)
  have parity : (l:ℝ)-1=2*M := by
    have rem:=Nat.odd_iff.mp lo
    have eq : l=2*(l/2)+1 := by omega
    dsimp [M]
    have e : (l:ℝ)=2*((l/2:ℕ):ℝ)+1 := by exact_mod_cast eq
    linarith
  have cm : C≤B := by
    have pos : 0<2*m := by dsimp [m]; positivity
    have h:=(Nat.choose_le_two_pow (2*m) m pos).le
    rw [pow_mul,show (2:ℕ)^2=4 by decide] at h
    dsimp [C,B]
    exact_mod_cast h
  have bound:=finite_bound lo n a b c e large free
  change B*|(l:ℝ)-1-4*D|≤4*((l:ℝ)*C-B) at bound
  change |D/M-1/2|≤2*C/B
  have eq : D/M-1/2= -((l:ℝ)-1-4*D)/(4*M) := by
    rw [parity]
    field_simp
    ring
  rw [eq,abs_div,abs_neg,abs_of_pos (by positivity : 0<4*M),div_le_div_iff₀ (by positivity) Bp]
  nlinarith only [bound,cm,congrArg (·*C) parity]

/-- At seven cubic iterations, exclusion of every four-term relation with
signed odd multipliers through 2187 puts the distance strictly between
two fifths and three fifths of the half-grid. -/
theorem two_fifths {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b c e : (ZMod l)ˣ)
    (large : 256<l) (free : NoRelation 2187 a.val b.val c.val e.val) :
    2*(l/2) < 5*distance a b c e ∧ 5*distance a b c e < 3*(l/2) := by
  have tol : 20*(256:ℕ).choose 128 < 4^128 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 128≤256)]
    decide +kernel
  have bound:=relative lo 7 a b c e large free
  change |(distance a b c e:ℝ)/(l/2:ℕ)-1/2|≤2*((256:ℕ).choose 128:ℕ)/(4:ℝ)^128 at bound
  have ep : 2*((256:ℕ).choose 128:ℝ)/(4:ℝ)^128<1/10 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show 2*(256:ℕ).choose 128*10<1*4^128 by omega)
  have close:=(abs_lt.mp (bound.trans_lt ep))
  have pos : 0<((l/2:ℕ):ℝ) := by exact_mod_cast (show 0<l/2 by omega)
  have left : 2/5 < (distance a b c e:ℝ)/(l/2:ℕ) := by linarith
  have right : (distance a b c e:ℝ)/(l/2:ℕ)<3/5 := by linarith
  rw [div_lt_div_iff₀ (by norm_num) pos] at left
  rw [div_lt_div_iff₀ pos (by norm_num)] at right
  exact_mod_cast (show (2:ℝ)*(l/2:ℕ)<5*(distance a b c e:ℝ) ∧
    5*(distance a b c e:ℝ)<3*(l/2:ℕ) by constructor <;> linarith)

/-- The equal-product residue pairs (1,8) and (2,4) satisfy the full
short-relation hypothesis at every modulus above 15R. -/
theorem powers_of_two {l R : ℕ} (size : 15*R<l) : NoRelation R (1:ZMod l) 8 2 4 := by
  intro i j k m hi hj hk hm eq
  obtain ⟨⟨il,ih⟩,⟨s,se⟩⟩:=mem_harmonics.mp hi
  obtain ⟨⟨jl,jh⟩,_⟩:=mem_harmonics.mp hj
  obtain ⟨⟨kl,kh⟩,_⟩:=mem_harmonics.mp hk
  obtain ⟨⟨ml,mh⟩,_⟩:=mem_harmonics.mp hm
  let v:=i+8*j+2*k+4*m
  have z : (v:ZMod l)=0 := by
    dsimp [v]
    push_cast
    linear_combination eq
  have dv:=(ZMod.intCast_zmod_eq_zero_iff_dvd v l).mp z
  have large : 15*(R:ℤ)<l := by exact_mod_cast size
  have vl : -(l:ℤ)<v ∧ v<(l:ℤ) := by dsimp [v]; omega
  have vz : v=0 := by
    by_cases nonneg : 0≤v
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt nonneg vl.2 dv
    · have h:=Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega : 0 ≤ -v) (by omega : -v < (l:ℤ)) (dvd_neg.mpr dv)
      omega
  dsimp [v] at vz
  omega

end PrimeFactors.OddGridNearHalf
