import PrimeFactors.SignedBandResidueMixing
import PrimeFactors.SignedSliceHitPopulation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The 105-wheel on a signed word with exponents between 0 and 2048.
Nonadjacency makes a neighboring pair of positions usable only once. -/
namespace PrimeFactors.SignedBandWheelSpacing
open Finset SignedBinaryWeight SignedBandResidueMixing

set_option exponentiation.threshold 16384

/-- Squared distance to a multiple of 105, truncated at distance 26. -/
def weight (a i : ℕ) : ℕ :=
  let v := a*2^(i%12)%105
  (min 26 (min v (105-v)))^2

private def penalty (a s c t : ℕ) :=
  max (c-weight a (2*t+12-s)) (c-weight a (2*t+13-s))

/-- Maximum total loss over the six neighboring pairs in a full period. -/
noncomputable def pairPenalty (a s c : ℕ) := ∑ t∈range 6, penalty a s c t

private def good (a s c : ℕ) := 39160+172*pairPenalty a s c ≤544*c

private theorem certificate (a : Fin 105) (nz : a.val≠0) :
    good a.val 0 256 ∨ good a.val 1 256 ∨ good a.val 0 676 ∨ good a.val 1 676 := by
  have check : ∀ a : Fin 105, a.val=0 ∨
      (39160+172*pairPenalty a.val 0 256 ≤544*256 ∨ 39160+172*pairPenalty a.val 1 256 ≤544*256 ∨
       39160+172*pairPenalty a.val 0 676 ≤544*676 ∨ 39160+172*pairPenalty a.val 1 676 ≤544*676) := by
    decide +kernel
  exact (check a).resolve_left nz

private theorem penalty_step (a s c t : ℕ) (shift : s≤1) :
    penalty a s c (t+6)=penalty a s c t := by
  have l : (2*(t+6)+12-s)%12=(2*t+12-s)%12 := by omega
  have r : (2*(t+6)+13-s)%12=(2*t+13-s)%12 := by omega
  simp only [penalty,weight,l,r]

private theorem penalty_period (a s c t k : ℕ) (shift : s≤1) :
    penalty a s c (6*k+t)=penalty a s c t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 6*(k+1)+t=(6*k+t)+6 by omega,penalty_step a s c _ shift,ih]

private theorem blocks (a s c k : ℕ) (shift : s≤1) :
    ∑ t∈range (6*k), penalty a s c t = k*pairPenalty a s c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [penalty_period a s c _ _ shift]
    change k*pairPenalty a s c+pairPenalty a s c=(k+1)*pairPenalty a s c
    simp [Nat.add_mul]

private theorem weight_loss (a s c i : ℕ) (shift : s≤1) :
    c≤weight a i+penalty a s c ((i+s)/2) := by
  let t := (i+s)/2
  have e : (2*t+12-s)%12=i%12 ∨ (2*t+13-s)%12=i%12 := by dsimp [t]; omega
  rcases e with l|r
  · have eq : weight a (2*t+12-s)=weight a i := by simp only [weight,l]
    have b := le_max_left (c-weight a (2*t+12-s)) (c-weight a (2*t+13-s))
    rw [eq] at b
    change c≤weight a i+max (c-weight a (2*t+12-s)) (c-weight a (2*t+13-s))
    rw [eq]; omega
  · have eq : weight a (2*t+13-s)=weight a i := by simp only [weight,r]
    change c≤weight a i+max (c-weight a (2*t+12-s)) (c-weight a (2*t+13-s))
    rw [eq]; omega

private theorem pairs {w : List Digit} {s : ℕ} (shift : s≤1)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048) :
    (w.map (fun d=>(d.1+s)/2)).Nodup ∧ ∀ t∈w.map (fun d=>(d.1+s)/2), t<6*172 := by
  constructor
  · change (w.map _).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact ord.imp (fun {x y} h eq => by omega)
  · intro t ht
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ht
    have := width d hd
    omega

/-- A supplied parity and threshold give one certificate for the
cost of a coordinate, using only the number of selected digits. -/
theorem coordinate_certificate {w : List Digit} (a s c : ℕ) (sh : s≤1)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048) :
    w.length*c ≤ (w.map (fun d=>weight a d.1)).sum+172*pairPenalty a s c := by
  let ps := w.map (fun d=>(d.1+s)/2)
  obtain ⟨unique,limit⟩ := pairs sh ord width
  have sub : ps.toFinset⊆range (6*172) := fun t ht => mem_range.mpr (limit t (List.mem_toFinset.mp ht))
  have cap : (ps.map (penalty a s c)).sum≤172*pairPenalty a s c := by
    rw [←blocks a s c 172 sh]
    exact (List.sum_toFinset (penalty a s c) unique).symm.le.trans (sum_le_sum_of_subset_of_nonneg sub (by intros; omega))
  have sum (xs : List Digit) : xs.length*c≤(xs.map (fun d=>weight a d.1)).sum+
      (xs.map (fun d=>penalty a s c ((d.1+s)/2))).sum := by
    induction xs with
    | nil => simp
    | cons d xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := weight_loss a s c d.1 sh
      omega
  have enough := sum w
  simp only [ps,List.map_map,Function.comp_def] at cap
  omega

private theorem coordinate {w : List Digit} (a : Fin 105) (nz : a.val≠0)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048)
    (long : 544≤w.length) :
    39160+256*(w.length-544) ≤ (w.map (fun d=>weight a.val d.1)).sum := by
  have use {s c : ℕ} (sh : s≤1) (cp : 256≤c) (cf : good a.val s c) :
      39160+256*(w.length-544) ≤ (w.map (fun d=>weight a.val d.1)).sum := by
    have enough := coordinate_certificate a.val s c sh ord width
    have v := Nat.mul_le_mul_right (w.length-544) cp
    have partition : w.length*c=544*c + c*(w.length-544) := by
      rw [mul_comm c,←Nat.add_mul, Nat.add_sub_of_le long]
    dsimp [good] at cf
    rw [partition] at enough
    omega
  rcases certificate a nz with h|h|h|h
  · exact use (by decide) (by decide) h
  · exact use (by decide) (by decide) h
  · exact use (by decide) (by decide) h
  · exact use (by decide) (by decide) h

private def radius (x : ZMod 105) := min 26 (min x.val (105-x.val))

private theorem radius_neg (x : ZMod 105) : radius (-x)=radius x := by
  by_cases z : x=0
  · simp [z]
  haveI : NeZero x := ⟨z⟩
  simp only [radius,ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt x
  omega

private theorem radius_digit (a : ZMod 105) (d : Digit) :
    radius (a*(term d:ZMod 105))^2=weight a.val d.1 := by
  have period : (2:ZMod 105)^d.1=(2:ZMod 105)^(d.1%12) := by
    conv_lhs => rw [←Nat.mod_add_div d.1 12,pow_add,pow_mul,show (2:ZMod 105)^12=1 by decide,one_pow,mul_one]
  have lift : a*(2:ZMod 105)^d.1=((a.val*2^(d.1%12):ℕ):ZMod 105) := by
    rw [period]; push_cast; simp
  have pos : radius (a*(2:ZMod 105)^d.1)^2=weight a.val d.1 := by
    rw [lift]; simp only [radius,weight,ZMod.val_natCast]
  cases b : d.2 <;> simpa only [term,sign,b,Bool.false_eq_true,if_false,if_true,neg_one_mul,one_mul,
    Int.cast_neg,Int.cast_pow,Int.cast_ofNat,mul_neg,radius_neg] using pos

open private PrimeFactors.SignedBandResidueMixing.χ PrimeFactors.SignedBandResidueMixing.chord
    PrimeFactors.SignedBandResidueMixing.char_norm PrimeFactors.SignedBandResidueMixing.three_chords
    PrimeFactors.SignedBandResidueMixing.between PrimeFactors.SignedBandResidueMixing.transform
    PrimeFactors.SignedBandResidueMixing.transfer PrimeFactors.SignedBandResidueMixing.reduce
    PrimeFactors.SignedBandResidueMixing.wave from PrimeFactors.SignedBandResidueMixing
open private PrimeFactors.OddPrefixThirdWindow.phase from PrimeFactors.OddPrefixThirdWindow

/-- Concavity improves the elementary chord bound for the first quarter
of a period. After that point the truncated distance no longer increases. -/
private theorem chord_cost (x : ZMod 105) :
    32*(radius x:ℝ)^2/105^2≤‖PrimeFactors.SignedBandResidueMixing.χ x-1‖^2 := by
  let d := min x.val (105-x.val)
  let r := radius x
  have dv : d≤x.val := min_le_left .. 
  have dv' : d≤105-x.val := min_le_right ..
  have limit := ZMod.val_lt x
  have cut : r≤d := min_le_right ..
  have cut' : r≤26 := min_le_left ..
  have dh : 2*d≤105 := by omega
  have rh : 4*r≤105 := by omega
  have rreal : (r:ℝ)≤d := by exact_mod_cast cut
  have dreal : 2*(d:ℝ)≤105 := by exact_mod_cast dh
  have rreal' : 4*(r:ℝ)≤105 := by exact_mod_cast rh
  let u := 4*(r:ℝ)/105
  have u0 : 0≤u := by dsimp [u]; positivity
  have u1 : u≤1 := by dsimp [u]; linarith
  have c := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ)∈Set.Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show Real.pi/4∈Set.Icc 0 Real.pi from ⟨by linarith only [Real.pi_pos],by linarith only [Real.pi_pos]⟩)
    (sub_nonneg.mpr u1) u0 (sub_add_cancel 1 u)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add,Real.sin_pi_div_four] at c
  rw [show u*(Real.pi/4)=Real.pi*r/105 by dsimp [u]; ring] at c
  have mono := Real.sin_le_sin_of_le_of_le_pi_div_two (x:=Real.pi*r/105) (y:=Real.pi*d/105)
    ((neg_nonpos.mpr (by positivity)).trans (by positivity))
    (by nlinarith only [mul_le_mul_of_nonneg_left dreal Real.pi_pos.le])
    (by nlinarith only [mul_le_mul_of_nonneg_left rreal Real.pi_pos.le])
  have sq := pow_le_pow_left₀ (show 0≤u*(Real.sqrt 2/2) by positivity) (c.trans mono) 2
  have si : Real.sin (Real.pi*x.val/105)=Real.sin (Real.pi*d/105) := by
    by_cases small : x.val≤105-x.val
    · simp [d,min_eq_left small]
    · have lo : x.val≤105 := by omega
      rw [show d=105-x.val by exact min_eq_right (by omega)]
      push_cast [Nat.cast_sub lo]
      rw [show Real.pi*(105-(x.val:ℝ))/105=Real.pi-Real.pi*x.val/105 by ring,Real.sin_pi_sub]
  rw [PrimeFactors.SignedBandResidueMixing.chord,PrimeFactors.SignedBandResidueMixing.χ,PrimeFactors.OddPrefixThirdWindow.phase]
  change 32*(r:ℝ)^2/105^2≤2-2*Real.cos (2*Real.pi*x.val/105)
  rw [show 2*Real.pi*x.val/105=2*(Real.pi*x.val/105) by ring,Real.cos_two_mul']
  have sc := Real.sin_sq_add_cos_sq (Real.pi*x.val/105)
  rw [si] at sc ⊢
  dsimp only [u] at sq
  simp only [mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)] at sq
  nlinarith

/-- Integer costs are added across the three nonconstant chords. -/
private noncomputable def stepCost (k : Grid 105) (d : Digit) :=
  weight k.1.val d.1 + weight k.2.val d.1 + weight (k.1-k.2).val d.1

private theorem step_bound (k : Grid 105) (d : Digit) :
    ‖1+PrimeFactors.SignedBandResidueMixing.χ (k.1*(term d:ZMod 105))+PrimeFactors.SignedBandResidueMixing.χ (k.2*(term d:ZMod 105))‖ ≤
      3*Real.exp (-(16*(stepCost k d:ℝ)/99225)) := by
  let x := k.1*(term d:ZMod 105)
  let y := k.2*(term d:ZMod 105)
  have old := PrimeFactors.SignedBandResidueMixing.three_chords (PrimeFactors.SignedBandResidueMixing.χ x) (PrimeFactors.SignedBandResidueMixing.χ y) (PrimeFactors.SignedBandResidueMixing.char_norm _) (PrimeFactors.SignedBandResidueMixing.char_norm _)
  rw [PrimeFactors.SignedBandResidueMixing.between] at old
  have xy : x-y=(k.1-k.2)*(term d:ZMod 105) := (sub_mul ..).symm
  have cost (a : ZMod 105) : 32*(weight a.val d.1:ℝ)/105^2 ≤ ‖PrimeFactors.SignedBandResidueMixing.χ (a*(term d:ZMod 105))-1‖^2 := by
    simpa only [←radius_digit, Nat.cast_pow] using chord_cost (a*(term d:ZMod 105))
  have a := cost k.1
  have b := cost k.2
  have c := cost (k.1-k.2)
  change _ ≤ ‖PrimeFactors.SignedBandResidueMixing.χ x-1‖^2 at a
  change _ ≤ ‖PrimeFactors.SignedBandResidueMixing.χ y-1‖^2 at b
  rw [←xy] at c
  let t := 16*(stepCost k d:ℝ)/99225
  have sq : (‖1+PrimeFactors.SignedBandResidueMixing.χ x+PrimeFactors.SignedBandResidueMixing.χ y‖/3)^2 ≤ 1-2*t := by
    dsimp only [t,stepCost]
    push_cast
    linarith
  have lin := Real.add_one_le_exp (-t)
  have tangent := sq_nonneg (‖1+PrimeFactors.SignedBandResidueMixing.χ x+PrimeFactors.SignedBandResidueMixing.χ y‖/3-1)
  change ‖1+PrimeFactors.SignedBandResidueMixing.χ x+PrimeFactors.SignedBandResidueMixing.χ y‖ ≤ 3*Real.exp (-t)
  nlinarith only [lin,sq,tangent]

private noncomputable def energy (a : ZMod 105) (w : List Digit) := (w.map (fun d=>weight a.val d.1)).sum

private theorem energy_bound {w : List Digit} {k : Grid 105} (nz : k≠0)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048) (long : 544≤w.length) :
    2*(39160+256*(w.length-544)) ≤ (w.map (stepCost k)).sum := by
  have cap (a : ZMod 105) (nonzero : a≠0) : 39160+256*(w.length-544)≤energy a w :=
    coordinate ⟨a.val,ZMod.val_lt a⟩ ((ZMod.val_eq_zero a).not.mpr nonzero) ord width long
  have eq : (w.map (stepCost k)).sum=energy k.1 w+energy k.2 w+energy (k.1-k.2) w := by
    change (w.map (fun d=>weight k.1.val d.1+weight k.2.val d.1+weight (k.1-k.2).val d.1)).sum=_
    simp only [energy,List.sum_map_add]
  rw [eq]
  by_cases a : k.1=0
  · have b : k.2≠0 := fun eq => nz (Prod.ext a eq)
    have c : k.1-k.2≠0 := by simp [a,b]
    have := cap k.2 b
    have := cap _ c
    omega
  by_cases b : k.2=0
  · have c : k.1-k.2≠0 := by simpa [b] using a
    have := cap _ c
    have := cap _ a
    omega
  have := cap _ a
  have := cap _ b
  omega

private theorem spectrum (k : Grid 105) (w : List Digit) :
    ‖PrimeFactors.SignedBandResidueMixing.transform k (SignedBandResidueSieve.integerEndpoints w)‖ ≤
      (3:ℝ)^w.length*Real.exp (-(16*((w.map (stepCost k)).sum:ℝ)/99225)) := by
  induction w with
  | nil => simp [PrimeFactors.SignedBandResidueMixing.transform,SignedBandResidueSieve.integerEndpoints,
      PrimeFactors.SignedBandResidueMixing.reduce,PrimeFactors.SignedBandResidueMixing.wave,
      PrimeFactors.SignedBandResidueMixing.χ]
  | cons d w ih =>
    rw [PrimeFactors.SignedBandResidueMixing.transfer,norm_mul]
    have both := mul_le_mul (step_bound k d) ih (norm_nonneg _) (by positivity)
    refine both.trans_eq ?_
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,pow_succ]
    rw [show -(16*((stepCost k d:ℝ)+((w.map (stepCost k)).sum:ℝ))/99225)=
      -(16*(stepCost k d:ℝ)/99225)+ -(16*((w.map (stepCost k)).sum:ℝ)/99225) by ring,Real.exp_add]
    ring

open private PrimeFactors.SignedBandResidueMixing.wave_norm PrimeFactors.SignedBandResidueMixing.inversion
    PrimeFactors.SignedBandResidueMixing.at_zero PrimeFactors.SignedBandResidueMixing.cells
    PrimeFactors.SignedBandResidueMixing.cells_card from PrimeFactors.SignedBandResidueMixing

/-- Convert a nonconstant Fourier coefficient supremum into a bound for
the square-test probability. The coefficient uses all indexed colorings. -/
private theorem fraction_bound {m n : ℕ} [NeZero m] (w : List Digit) {e : ℝ} (r : Grid m→ℝ)
    (budget : ∑ k∈univ.erase (0:Grid m),r k≤(m:ℝ)^2*e)
    (bound : ∀ k : Grid m, k≠0 →
      ‖PrimeFactors.SignedBandResidueMixing.transform k (SignedBandResidueSieve.integerEndpoints w)‖ ≤
        (3:ℝ)^w.length*r k) :
    |fraction m n w-(SignedBandResidueGrid.count m n:ℝ)/(m:ℝ)^2| ≤ SignedBandResidueGrid.count m n*e := by
  classical
  let G : Finset (Grid m) := univ.erase 0
  let T := (3:ℝ)^w.length
  let A := (m:ℝ)^2
  have pm : 0<(m:ℝ) := by exact_mod_cast NeZero.pos m
  have hp : 0<A := by positivity
  have ht : 0<T := by positivity
  have per (z : Grid m) : |A*(ways m w z:ℝ)-T|≤A*(T*e) := by
    let F (k : Grid m) := PrimeFactors.SignedBandResidueMixing.transform k
      (SignedBandResidueSieve.integerEndpoints w)*PrimeFactors.SignedBandResidueMixing.wave k (-z)
    have cut := sum_erase_add (s:=univ) F (mem_univ 0)
    have dc := PrimeFactors.SignedBandResidueMixing.at_zero w z
    have inv := PrimeFactors.SignedBandResidueMixing.inversion (SignedBandResidueSieve.integerEndpoints w) z
    change ∑ k∈G, F k + F 0 = ∑ k, F k at cut
    change F 0=_ at dc
    change ∑ k,F k = (m:ℂ)^2*(ways m w z:ℕ) at inv
    rw [dc,inv] at cut
    have cap : ‖∑ k∈G,F k‖≤A*(T*e) := by
      calc
        _ ≤ ∑ k∈G,‖F k‖ := norm_sum_le ..
        _ ≤ ∑ k∈G,T*r k := sum_le_sum (fun k hk => by
          simpa only [F,norm_mul,PrimeFactors.SignedBandResidueMixing.wave_norm,mul_one] using
            bound k (mem_erase.mp hk).1)
        _ = T*(∑ k∈G,r k) := (mul_sum ..).symm
        _ ≤ T*(A*e) := mul_le_mul_of_nonneg_left budget ht.le
        _ = _ := by ring
    rw [eq_sub_of_add_eq cut] at cap
    change ‖((m:ℝ)^2*ways m w z-3^w.length:ℝ)‖≤(m:ℝ)^2*(T*e)
    simpa only [←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_ofNat,A,sq] using cap
  let C := (SignedBandResidueGrid.count m n:ℝ)
  let cells := PrimeFactors.SignedBandResidueMixing.cells m n
  have cap : |A*(accepted m n w:ℝ)-C*T|≤C*(A*(T*e)) := by
    have expand : A*(accepted m n w:ℝ)-C*T=∑ z∈cells,(A*ways m w z-T) := by
      rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      simp only [accepted,Nat.cast_sum,cells,C,PrimeFactors.SignedBandResidueMixing.cells_card]
    rw [expand]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun z _=>per z)).trans_eq ?_)
    simp [C,cells,PrimeFactors.SignedBandResidueMixing.cells_card]
  have eq : fraction m n w-C/A = (A*(accepted m n w:ℝ)-C*T)/(A*T) := by
    change (accepted m n w:ℝ)/T-C/A=_
    field_simp
    ring
  change |fraction m n w-C/A|≤C*e
  rw [eq,abs_div,abs_of_pos (mul_pos hp ht)]
  apply (div_le_iff₀ (mul_pos hp ht)).mpr
  linarith only [cap]

theorem grid105 {n : ℕ} (cop : n.Coprime 105) : SignedBandResidueGrid.count 105 n=2520 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have nod (p : ℕ) (large : 1<p) (div : p∣105) : ¬p∣n := by
    intro h
    have d := Nat.dvd_gcd h div
    rw [cop.gcd_eq_one] at d
    have := Nat.dvd_one.mp d
    omega
  have h3 := SignedBandResidueGrid.unit_count (ℓ:=3) (by decide) (nod 3 (by decide) (by decide))
  have h5 := SignedBandResidueGrid.unit_count (ℓ:=5) (by decide) (nod 5 (by decide) (by decide))
  have h7 := SignedBandResidueGrid.unit_count (ℓ:=7) (by decide) (nod 7 (by decide) (by decide))
  have sf : Squarefree 105 := by
    rw [show (105:ℕ)=3*(5*7) by decide]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (5*7))).mpr
      ⟨Nat.prime_three.squarefree,(Nat.squarefree_mul (by decide : Nat.Coprime 5 7)).mpr
        ⟨(show Nat.Prime 5 by decide).squarefree,(show Nat.Prime 7 by decide).squarefree⟩⟩
  have factors : (105:ℕ).primeFactors={3,5,7} := by
    rw [show (105:ℕ)=3*(5*7) by decide,Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_mul (by decide) (by decide),Nat.prime_three.primeFactors,
      (show Nat.Prime 5 by decide).primeFactors,(show Nat.Prime 7 by decide).primeFactors]
    rfl
  rw [SignedBandResidueGrid.wheel sf,prod_coe_sort (105:ℕ).primeFactors
    (fun p=>SignedBandResidueGrid.count p n),factors]
  simp [h3,h5,h7]

/-- Keep each coordinate's certified cost when summing the nonconstant
frequencies. This is the interface for the rational finite calculation. -/
theorem frequency_sum {n : ℕ} (cop : n.Coprime 105) (w : List Digit)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048) (v : ZMod 105→ℕ)
    (cert : ∀ a, ∃ s≤1, ∃ c, v a + 172*pairPenalty a.val s c≤w.length*c) :
    |fraction 105 n w-8/35| ≤
      (8/35:ℝ)*∑ k∈univ.erase (0:Grid 105), Real.exp (-(16*(v k.1+v k.2+v (k.1-k.2):ℕ)/99225:ℝ)) := by
  let r (k : Grid 105) := Real.exp (-(16*(v k.1+v k.2+v (k.1-k.2):ℕ)/99225:ℝ))
  let total := ∑k∈univ.erase (0:Grid 105),r k
  have cap (a : ZMod 105) : v a≤energy a w := by
    obtain ⟨s,sh,c,cost⟩ := cert a
    have := coordinate_certificate a.val s c sh ord width
    change v a ≤ (w.map (fun d=>weight a.val d.1)).sum
    omega
  have sum := fraction_bound (m:=105) (n:=n) w (e:=total/105^2) r (by change total≤_; ring_nf; rfl) (by
    intro k _
    refine (spectrum k w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have ev := Nat.add_le_add (Nat.add_le_add (cap k.1) (cap k.2)) (cap (k.1-k.2))
    have hi : (v k.1+v k.2+v (k.1-k.2):ℕ) ≤ (w.map (stepCost k)).sum := by
      change _≤(w.map (fun d=>weight k.1.val d.1+weight k.2.val d.1+weight (k.1-k.2).val d.1)).sum
      simpa only [energy,List.sum_map_add] using ev
    have hh := (Nat.cast_le (α:=ℝ)).mpr hi
    linarith only [hh])
  rw [grid105 cop] at sum
  change _≤(8/35:ℝ)*total
  convert sum using 1 <;> norm_num
  ring

/-- Every canonical word of width at most 2048 and weight at least 544
has the following deterministic absolute error on the 105-wheel. -/
theorem error105 {n : ℕ} (cop : n.Coprime 105) (w : List Digit)
    (ord : w.Pairwise (fun i j => i.1+2≤j.1)) (width : ∀d∈w,d.1≤2048) (long : 544≤w.length) :
    |fraction 105 n w-8/35| ≤
      2520*Real.exp (-(32*(39160+256*(w.length-544:ℕ):ℕ)/99225:ℝ)) := by
  let E := Real.exp (-(32*(39160+256*(w.length-544:ℕ):ℕ)/99225:ℝ))
  have bud : ∑ _k∈univ.erase (0:Grid 105), E≤(105:ℝ)^2*E := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)).trans_eq ?_
    simp [Grid,Fintype.card_prod,ZMod.card,E]
    ring
  have cap := fraction_bound (m:=105) (n:=n) w (e:=E) (fun _=>E) bud (by
    intro k hk
    refine (spectrum k w).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have v : (2*(39160+256*(w.length-544)):ℕ)≤(w.map (stepCost k)).sum := energy_bound hk ord width long
    have r := (Nat.cast_le (α:=ℝ)).mpr v
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at r ⊢
    linarith)
  rw [grid105 cop] at cap
  norm_num1 at cap
  exact cap

private theorem numeric {n h k d : ℕ} (cop : n.Coprime 105) (width : n<2^2048)
    (long : h≤(target n).length) (start : 544≤h)
    (small : (k:ℝ)≤32*(39160+256*(h-544:ℕ):ℕ)/99225)
    (price : (2520:ℝ)*d<(2718/1000:ℝ)^k*(1+32*(39160+256*(h-544:ℕ):ℕ)/99225-k))
    (dpos : 0<d) :
    |fraction 105 n (target n)-8/35|<1/d := by
  let scale (v : ℕ) := (32:ℝ)*(39160+256*(v-544:ℕ):ℕ)/99225
  have monotone : scale h≤scale (target n).length := by
    have le : 39160+256*(h-544)≤39160+256*((target n).length-544) := by omega
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((Nat.cast_le (α:=ℝ)).mpr le) (by norm_num)) (by norm_num)
  have old := error105 cop (target n) (target_spec n).2.2.1 (SignedSliceHitPopulation.target_top width) (start.trans long)
  change _≤2520*Real.exp (-(scale (target n).length)) at old
  have ne : (2718/1000:ℝ)≤Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have en : (2718/1000:ℝ)^k≤Real.exp (k:ℝ) := by
    rw [←mul_one (k:ℝ),Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) ne k
  change (k:ℝ)≤scale h at small
  have plus := Real.add_one_le_exp (scale h-k)
  have lower : (2718/1000:ℝ)^k*(1+scale h-k)≤Real.exp (scale h) := by
    rw [show Real.exp (scale h)=Real.exp (k:ℝ)*Real.exp (scale h-k) by rw [←Real.exp_add]; ring_nf]
    exact mul_le_mul en (by linarith only [plus]) (by change _≤1+scale h-k; linarith only [small]) (Real.exp_pos _).le
  have dep : 0<(d:ℝ) := by exact_mod_cast dpos
  refine old.trans_lt ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg monotone)) (by norm_num)).trans_lt ?_)
  rw [Real.exp_neg,←div_eq_mul_inv]
  apply (div_lt_div_iff₀ (Real.exp_pos _) dep).mpr
  rw [one_mul]
  exact price.trans_le lower

/-- At least 672 occupied digits force the 105-wheel square rate to within
one part in four million of 8/35, in either direction. -/
theorem at672 {n : ℕ} (cop : n.Coprime 105) (width : n<2^2048) (long : 672≤(target n).length) :
    |fraction 105 n (target n)-8/35|<1/4000000 := by
  exact numeric (k:=23) (d:=4000000) cop width long (by decide) (by norm_num) (by norm_num) (by decide)

theorem at600 {n : ℕ} (cop : n.Coprime 105) (width : n<2^2048) (long : 600≤(target n).length) :
    |fraction 105 n (target n)-8/35|<1/10000 := by
  exact numeric (k:=17) (d:=10000) cop width long (by decide) (by norm_num) (by norm_num) (by decide)

theorem at544 {n : ℕ} (cop : n.Coprime 105) (width : n<2^2048) (long : 544≤(target n).length) :
    |fraction 105 n (target n)-8/35|<1/100 := by
  exact numeric (k:=12) (d:=100) cop width long (by decide) (by norm_num) (by norm_num) (by decide)

end PrimeFactors.SignedBandWheelSpacing
