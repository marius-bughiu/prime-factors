import PrimeFactors.EvenMomentPairBounds
import Mathlib.Algebra.Group.ForwardDiff

/-! # Higher differences of the paired even moments

Each forward difference in the half-order inserts a factor of j²−1.
The two dyadic characters and the antisymmetry of the common integer
weight provide further factors of two. The finite statements below do
not require an identification with a Bernoulli value. -/

namespace PrimeFactors.EvenMomentHigherDifferences

open Finset NegativeEightTamePair
open private PrimeFactors.EvenMomentPairBounds.reflected_sum PrimeFactors.EvenMomentPairBounds.characters
  PrimeFactors.EvenMomentPairBounds.mirror_chars PrimeFactors.EvenMomentPairBounds.basic_square
  PrimeFactors.EvenMomentPairBounds.better_square from PrimeFactors.EvenMomentPairBounds

/-- The r-th forward difference of the monomial of even order 2v. -/
def factor (v r : ℕ) (x : ℤ) : ℤ := x^(2*v)*(x^2-1)^r

/-- Unnormalized even moment of an integer weight. -/
noncomputable def moment (U : ℕ) (c w : ℕ → ℤ) (v : ℕ) : ℤ :=
  ∑ j∈range U, c j*w j*(j:ℤ)^(2*v)

/-- The explicit integer sum for the r-th difference. -/
noncomputable def menu (U r v : ℕ) (c w : ℕ → ℤ) : ℤ :=
  ∑ j∈range U,c j*w j*factor v r j

theorem forward_eq (U r v : ℕ) (c w : ℕ → ℤ) :
    (fwdDiff (1:ℕ))^[r] (moment U c w) v = menu U r v c w := by
  induction r generalizing v with
  | zero => simp [moment,menu,factor]
  | succ r ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih]
    unfold menu
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold factor
    rw [show 2*(v+1)=2*v+2 by omega,pow_add,pow_succ ((j:ℤ)^2-1)]
    ring

private theorem mirrored {U j : ℕ} (small : j≤U) (v r : ℕ) :
    factor v r (U-j:ℕ) ≡ factor v r j [ZMOD (U:ℤ)] := by
  have d : ((U-j:ℕ):ℤ) ≡ -(j:ℤ) [ZMOD (U:ℤ)] := by
    rw [Nat.cast_sub small,Int.modEq_iff_dvd]
    exact ⟨-1,by ring⟩
  have h := (d.pow (2*v)).mul (((d.pow 2).sub_right 1).pow r)
  simpa only [factor,(even_two_mul v).neg_pow,neg_sq] using h

/-- Adding opposite entries gives an extra factor of two whenever the
two signs are antisymmetric and the tested function is symmetric modulo
the grid length. Values of the integer weight at even positions are free. -/
theorem paired_sum {m : ℕ} (mp : 0<m) (mid : Even m) {c w F : ℕ → ℤ} {K : ℤ}
    (room : K∣((2*m:ℕ):ℤ)) (zero : ∀ j, Even j → c j=0)
    (anti : ∀ j≤2*m,c (2*m-j)= -c j)
    (weight : ∀ j<2*m,Odd j → w (2*m-j)= -w j)
    (mirror : ∀ j≤2*m, F (2*m-j)≡F j [ZMOD ((2*m:ℕ):ℤ)])
    (entry : ∀ j, Odd j → K∣2*c j*F j) : K∣∑ j∈range (2*m),c j*w j*F j := by
  rw [PrimeFactors.EvenMomentPairBounds.reflected_sum _ _ (by simp [zero 0 (by decide)])
    (by simp [zero m mid])]
  apply dvd_sum
  intro i hi
  let j := i+1
  have small : j≤m := mem_range.mp hi
  change K∣ c j*w j*F j + c (2*m-j)*w (2*m-j)*F (2*m-j)
  rw [anti j (by omega)]
  by_cases jo : Odd j
  · rw [weight j (by omega) jo,neg_mul_neg]
    obtain ⟨a,ha⟩ := room.trans (mirror j (by omega)).symm.dvd
    obtain ⟨b,hb⟩ := entry j jo
    refine ⟨w j*b+c j*w j*a,?_⟩
    linear_combination w j*hb + (c j*w j)*ha
  · simp [zero j (Nat.not_odd_iff_even.mp jo)]

private theorem factor_dvd {b : ℕ} {j : ℕ} (v r : ℕ) (h : (2:ℤ)^b∣(j:ℤ)^2-1) :
    (2:ℤ)^(b*r)∣factor v r j := by
  rw [pow_mul]
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h r) _

/-- For neighboring even orders, the two separate character sums are
multiples of 2^(3r+1); their sum is a multiple of 2^(4r+2). At r=0
this includes the raw even moments, with moduli two and four. An arbitrary
larger common grid length is allowed. -/
theorem menu_bounds {k r v : ℕ} (eight : 3≤k) (room : 4*r+2≤k) (w : ℕ → ℤ)
    (weight : ∀ j<2^k,Odd j → w (2^k-j)= -w j) :
    (2:ℤ)^(3*r+1)∣menu (2^k) r v c4 w ∧ (2:ℤ)^(3*r+1)∣menu (2^k) r v c8 w ∧
    (2:ℤ)^(4*r+2)∣menu (2^k) r v c4 w+menu (2^k) r v c8 w := by
  let m := 4*2^(k-3)
  have eq : 2^k=2*m := by
    have a : k=(k-3)+3 := by omega
    conv_lhs => rw [a,pow_add]
    dsimp [m]
    ring
  have mp : 0<m := by dsimp [m]; positivity
  have mid : Even m := by exact ⟨2*2^(k-3),by dsimp [m]; ring⟩
  have eightU : 8∣2*m := ⟨2^(k-3),by dsimp [m]; ring⟩
  have cap {t : ℕ} (h : t≤k) : (2:ℤ)^t ∣ ((2*m:ℕ):ℤ) := by
    rw [←eq]; push_cast; exact pow_dvd_pow _ h
  have unit (c : ℕ → ℤ) (j : ℕ) (jo : Odd j) : (2:ℤ)^(3*r+1)∣2*c j*factor v r j := by
    obtain ⟨a,ha⟩ := factor_dvd (b:=3) v r (PrimeFactors.EvenMomentPairBounds.basic_square jo)
    exact ⟨c j*a,by rw [ha,pow_succ]; ring⟩
  have joint (j : ℕ) (_ : Odd j) : (2:ℤ)^(4*r+2)∣2*(c4 j+c8 j)*factor v r j := by
    by_cases cl : j%8=1 ∨ j%8=7
    · obtain ⟨a,ha⟩ := factor_dvd (b:=4) v r (PrimeFactors.EvenMomentPairBounds.better_square cl)
      exact ⟨c4 j*a,by rw [←(PrimeFactors.EvenMomentPairBounds.characters j).2.1 cl,ha,pow_add]; ring⟩
    · rw [(PrimeFactors.EvenMomentPairBounds.characters j).2.2 cl,mul_zero,zero_mul]; exact dvd_zero _
  rw [eq] at weight ⊢
  have together := paired_sum (c:=fun j => c4 j+c8 j) mp mid (cap room)
    (fun j jo => by
      obtain ⟨h4,h8⟩ := (PrimeFactors.EvenMomentPairBounds.characters j).1 jo
      dsimp only; rw [h4,h8,add_zero])
    (fun j hj => by obtain ⟨a,b⟩ := PrimeFactors.EvenMomentPairBounds.mirror_chars eightU hj; dsimp only; rw [a,b]; ring)
    weight (fun _ h => mirrored h v r) joint
  simp only [add_mul,sum_add_distrib] at together
  exact ⟨paired_sum mp mid (cap (by omega)) (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).1)
    (fun _ le => (PrimeFactors.EvenMomentPairBounds.mirror_chars eightU le).1) weight (fun _ h => mirrored h v r) (unit c4),
    paired_sum mp mid (cap (by omega)) (fun j e => ((PrimeFactors.EvenMomentPairBounds.characters j).1 e).2)
    (fun _ le => (PrimeFactors.EvenMomentPairBounds.mirror_chars eightU le).2) weight (fun _ h => mirrored h v r) (unit c8),together⟩


/-- Concentrate a signed weight on one pair of distinct opposite positions. -/
def oppositeWeight (U a j : ℕ) : ℤ := (if j=a then 1 else 0) - (if j=U-a then 1 else 0)

theorem opposite_antisymmetric {U a : ℕ} (small : a≤U) (j : ℕ) (hj : j≤U) :
    oppositeWeight U a (U-j)= -oppositeWeight U a j := by
  unfold oppositeWeight
  split_ifs <;> omega

/-- Evaluation of a reflected test function against a two-position weight. -/
theorem supported_sum {U a : ℕ} (pos : 0<a) (small : a<U) (c F : ℕ → ℤ)
    (anti : c (U-a) = -c a) (mirror : F (U-a) ≡ F a [ZMOD (U:ℤ)]) :
    (∑ j∈range U,c j*oppositeWeight U a j*F j) ≡ 2*c a*F a [ZMOD (U:ℤ)] := by
  have ha : a∈range U := mem_range.mpr (by omega)
  have hb : U-a∈range U := mem_range.mpr (by omega)
  have raw : (∑ j∈range U,c j*oppositeWeight U a j*F j)=c a*F a-c (U-a)*F (U-a) := by
    unfold oppositeWeight
    have point (j : ℕ) : c j*((if j=a then 1 else 0)-(if j=U-a then 1 else 0))*F j =
        (if j=a then c a*F a else 0)-
        (if j=U-a then c (U-a)*F (U-a) else 0) := by
      split_ifs <;> simp_all
    simp_rw [point]
    rw [sum_sub_distrib]
    simp [ha,hb]
  rw [raw,anti,show c a * F a - -c a * F (U-a) =
    c a*F a+c a*F (U-a) by ring,
    show 2*c a*F a=c a*F a+c a*F a by ring]
  exact ((mirror.mul_left (c a)).add_left _)

private theorem next_power {t : ℕ} {q : ℤ} (odd : Odd q) :
    ¬(2:ℤ)^(t+1) ∣ 2^t*q := by
  rintro ⟨z,eq⟩
  rw [pow_succ,mul_assoc] at eq
  have cancel := mul_left_cancel₀ (by positivity : (2:ℤ)^t≠0) eq
  obtain ⟨b,hb⟩ := odd
  omega

private theorem cannot_lift {t : ℕ} {U x q : ℤ}
    (cap : (2:ℤ)^(t+1)∣U) (eq : x≡2^t*q [ZMOD U]) (odd : Odd q) :
    ¬(2:ℤ)^(t+1)∣x := by
  intro div
  exact next_power odd (by
    have dvd := dvd_add (eq.of_dvd cap).dvd div
    rwa [sub_add_cancel] at dvd)

/-- Each exponent in menu_bounds is sharp for the class of arbitrary
antisymmetric integer weights, for every starting order and difference
order. This does not prescribe a weight arising from a quadratic field. -/
theorem sharp {k r v : ℕ} (size : 3≤k) (room : 4*r+2≤k) :
    let U:=2^k
    ¬(2:ℤ)^(3*r+2)∣menu U r v c4 (oppositeWeight U 3) ∧
    ¬(2:ℤ)^(3*r+2)∣menu U r v c8 (oppositeWeight U 3) ∧
    ¬(2:ℤ)^(4*r+3)∣menu U r v c4 (oppositeWeight U 7)+menu U r v c8 (oppositeWeight U 7) := by
  let U:=2^k
  have big : 8≤U := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) size
  have eight : 8∣U := pow_dvd_pow (2:ℕ) (show 3≤k by omega)
  have cap {i : ℕ} (hi : i≤k) : (2:ℤ)^i∣(U:ℤ) := by dsimp [U]; push_cast; exact pow_dvd_pow _ hi
  have at3 := PrimeFactors.EvenMomentPairBounds.mirror_chars eight (by omega : 3≤U)
  have at7 := PrimeFactors.EvenMomentPairBounds.mirror_chars eight (by omega : 7≤U)
  have ev {a : ℕ} (ap : 0<a) (al : a<U) (c : ℕ → ℤ) (anti : c (U-a)= -c a) :
      menu U r v c (oppositeWeight U a) ≡ 2*c a*factor v r a [ZMOD (U:ℤ)] :=
    supported_sum ap al c (fun j => factor v r j) anti (mirrored al.le v r)
  have A := ev (by decide : 0<3) (by omega : 3<U) c4 at3.1
  have B := ev (by decide : 0<3) (by omega : 3<U) c8 at3.2
  have same : menu U r v c4 (oppositeWeight U 7)=menu U r v c8 (oppositeWeight U 7) := by
    unfold menu
    apply sum_congr rfl
    intro j _
    by_cases a : j=7
    · rw [a,show c4 7=c8 7 by decide]
    by_cases b : j=U-7
    · rw [b,at7.1,at7.2,show c4 7=c8 7 by decide]
    · simp only [oppositeWeight,if_neg a,if_neg b,sub_zero,mul_zero,zero_mul]
  have C := (ev (by decide : 0<7) (by omega : 7<U) c4 at7.1).mul_left' (c:=2)
  rw [two_mul (menu _ _ _ _ _),same] at C
  have capBig : (2:ℤ)^(4*r+2+1)∣2*(U:ℤ) := by
    rw [pow_succ,mul_comm (2:ℤ) (U:ℤ)]
    exact mul_dvd_mul (cap room) (dvd_refl _)

  have E3 : factor v r 3=3^(2*v)*(2:ℤ)^(3*r) := by
    unfold factor
    rw [pow_mul (2:ℤ),show (3:ℤ)^2-1=2^3 by norm_num]
  have E7 : factor v r 7=7^(2*v)*(2:ℤ)^(4*r)*3^r := by
    unfold factor
    rw [pow_mul (2:ℤ),show (7:ℤ)^2-1=2^4*3 by norm_num,mul_pow]
    ring
  rw [show c4 3= -1 by decide,show ((3:ℕ):ℤ)=3 by norm_num,E3] at A
  rw [show c8 3=1 by decide,show ((3:ℕ):ℤ)=3 by norm_num,E3] at B
  rw [show c4 7= -1 by decide,show ((7:ℕ):ℤ)=7 by norm_num,E7] at C
  have odd3 : Odd ((3:ℤ)^(2*v)) := (by decide : Odd (3:ℤ)).pow
  have odd7 : Odd ((7:ℤ)^(2*v)*3^r) := (by decide : Odd (7:ℤ)).pow.mul (by decide : Odd (3:ℤ)).pow
  dsimp only
  refine ⟨cannot_lift (t:=3*r+1) (cap (by omega)) (q:= -(3^(2*v))) ?_ odd3.neg,
    cannot_lift (t:=3*r+1) (cap (by omega)) (q:=3^(2*v)) ?_ odd3,
    cannot_lift (t:=4*r+2) capBig (q:= -((7:ℤ)^(2*v)*3^r)) ?_ odd7.neg⟩
  · convert A using 1; ring
  · convert B using 1; ring
  · change menu U r v c4 _+menu U r v c8 _ ≡ _ [ZMOD _]
    rw [same]
    convert C using 1; ring

end PrimeFactors.EvenMomentHigherDifferences
