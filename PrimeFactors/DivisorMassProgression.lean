import PrimeFactors.DivisorFourierSupport
import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

/-! Explicit estimates for the **unrestricted** divisor-sum mass in a residue
class. Each ordered pair u v contributes u. -/

namespace PrimeFactors.DivisorMassProgression
open Finset Filter
open ArithmeticFunction (sigma)
set_option exponentiation.threshold 8192

noncomputable def mass (D m r : ℕ) : ℕ :=
  ∑ n ∈ (Icc 1 D).filter (fun n => n % m = r % m), sigma 1 n

noncomputable def row (D m r v : ℕ) : ℕ :=
  ∑ u ∈ (Icc 1 (D/v)).filter (fun u => (u*v)%m = r%m), u

/-- Enumerate the same ordered divisors by their complementary divisor v. -/
theorem mass_rows (D m r : ℕ) : mass D m r = ∑ v ∈ Icc 1 D, row D m r v := by
  let A := (Icc 1 D).filter (fun n => n % m = r % m)
  let U (v : ℕ) := (Icc 1 (D/v)).filter (fun u => (u*v)%m = r%m)
  let B (v : ℕ) := (U v).image (fun u => (u,v))
  have equal : A.biUnion Nat.divisorsAntidiagonal = (Icc 1 D).biUnion B := by
    ext x
    rcases x with ⟨u,v⟩
    simp only [A,U,B,mem_biUnion,mem_filter,mem_Icc,Nat.mem_divisorsAntidiagonal,mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨n,⟨⟨np,top⟩,eq⟩,prod,_⟩
      subst n
      have up : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at np
      have vp : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at np
      have vd : v ≤ D := (Nat.le_mul_of_pos_left _ up).trans top
      exact ⟨v,⟨vp,vd⟩,u,⟨⟨up,(Nat.le_div_iff_mul_le vp).mpr top⟩,eq⟩,rfl,rfl⟩
    · rintro ⟨j,⟨jp,_⟩,w,⟨⟨wp,cap⟩,eq⟩,rfl,rfl⟩
      have np := Nat.mul_pos wp jp
      exact ⟨w*j,⟨⟨np,(Nat.le_div_iff_mul_le jp).mp cap⟩,eq⟩,rfl,np.ne'⟩
  have lhs : mass D m r = ∑ x ∈ A.biUnion Nat.divisorsAntidiagonal, x.1 := by
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro n _
      exact (ArithmeticFunction.sigma_one_apply n).trans (Nat.sum_divisorsAntidiagonal (fun u _ => u)).symm
    · intro i _ j _ ne
      apply disjoint_left.mpr
      intro x xi xj
      exact ne ((Nat.mem_divisorsAntidiagonal.mp xi).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp xj).1)
  rw [lhs,equal,sum_biUnion]
  · apply sum_congr rfl
    intro v _
    exact sum_image (fun i _ j _ h => by simpa using congrArg Prod.fst h)
  · intro i _ j _ ne
    apply disjoint_left.mpr
    intro x xi xj
    obtain ⟨u,_,rfl⟩ := mem_image.mp xi
    obtain ⟨w,_,h⟩ := mem_image.mp xj
    exact ne (congrArg Prod.snd h).symm

private noncomputable def progression (m t X : ℕ) := ∑ u ∈ range X, if u%m=t then u else 0

private theorem full_blocks {m t : ℕ} (small : t<m) (k : ℕ) :
    progression m t (m*k) = ∑ j ∈ range k, (m*j+t) := by
  induction k with
  | zero => simp [progression]
  | succ k ih =>
    rw [Nat.mul_succ, progression, sum_range_add, ←progression, ih, sum_range_succ]
    congr 1
    rw [sum_eq_single t]
    · simp [Nat.add_mod, Nat.mod_eq_of_lt small]
    · intro i hi ne
      simp [Nat.add_mod, Nat.mod_eq_of_lt (mem_range.mp hi), ne]
    · exact fun h => False.elim (h (mem_range.mpr small))

private theorem prog_mono (m t : ℕ) {X Y : ℕ} (le : X ≤ Y) :
    progression m t X ≤ progression m t Y :=
  sum_le_sum_of_subset_of_nonneg (range_mono le) (by intros; exact Nat.zero_le _)

private theorem prog_cast {m t : ℕ} (small : t<m) (k : ℕ) :
    (progression m t (m*k) : ℝ) = (m:ℝ)*k*((k:ℝ)-1)/2 + t*k := by
  rw [full_blocks small, sum_add_distrib, ←mul_sum, sum_const, card_range, nsmul_eq_mul]
  have tri := sum_range_id_mul_two k
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.succ_sub_one] at tri
    have tr : ((∑ i ∈ range (k+1), i : ℕ):ℝ)*2 = ((k:ℝ)+1)*k := by exact_mod_cast tri
    push_cast at tr ⊢
    nlinarith only [congrArg (fun x : ℝ => (m:ℝ)*x) tr]

private theorem coprime_row {m v : ℕ} (mp : 0 < m) (cop : v.Coprime m) (D r : ℕ) :
    ∃ t < m, row D m r v = progression m t (D/v+1) := by
  letI : NeZero m := ⟨mp.ne'⟩
  obtain ⟨c, hc⟩ := (ZMod.isUnit_iff_coprime v m).mpr cop
  let y : ZMod m := (r : ZMod m) * ↑c⁻¹
  let t := y.val
  have small : t < m := ZMod.val_lt _
  have sol : (t*v)%m = r%m := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_mul, show (t : ZMod m) = y from ZMod.natCast_zmod_val _, ←hc]
    simp [y, mul_assoc]
  have period (u : ℕ) : (u*v)%m=r%m ↔ u%m=t := by
    calc
      _ ↔ Nat.ModEq m (u*v) (t*v) := by change _ ↔ (u*v)%m=(t*v)%m; rw [sol]
      _ ↔ Nat.ModEq m u t := ⟨Nat.ModEq.cancel_right_of_coprime cop.symm, fun h => h.mul_right v⟩
      _ ↔ _ := by change u%m=t%m ↔ _; rw [Nat.mod_eq_of_lt small]
  have indices : insert 0 (Icc 1 (D/v)) = Icc 0 (D/v) := by
    generalize D/v = J
    ext u
    simp only [mem_insert,mem_Icc,Nat.zero_le,true_and]
    omega
  refine ⟨t, small, ?_⟩
  rw [row, sum_filter, progression, Nat.range_succ_eq_Icc_zero, ←indices, sum_insert (by simp)]
  simp only [period, ite_self, zero_add]

private theorem noncop_row {m v r : ℕ} (unit : r.Coprime m) (bad : ¬v.Coprime m) (D : ℕ) :
    row D m r v = 0 := by
  apply sum_eq_zero
  intro u hu
  have he : Nat.ModEq m (u*v) r := (mem_filter.mp hu).2
  exact (bad (Nat.Coprime.of_dvd_left (dvd_mul_left v u) (he.gcd_eq.trans unit))).elim

/-- A single complementary divisor v selects one arithmetic progression. -/
theorem row_error {m v : ℕ} (mp : 0 < m) (vp : 0 < v) (cop : v.Coprime m) (D r : ℕ) :
    |(row D m r v : ℝ) - ((D:ℝ)/v)^2/(2*m)| ≤ 2*((D:ℝ)/v) + 2*m := by
  obtain ⟨t, sm, eq⟩ := coprime_row mp cop D r
  let q := D/v
  let k := q/m
  have floorLo : m*k ≤ q := Nat.mul_div_le _ _
  have floorHi : q < m*(k+1) := Nat.lt_mul_div_succ _ mp
  have lower := prog_mono m t (show m*k ≤ q+1 by omega)
  have upper := prog_mono m t (show q+1 ≤ m*(k+1) by omega)
  have ml : 0 < (m:ℝ) := by exact_mod_cast mp
  have vl : 0 < (v:ℝ) := by exact_mod_cast vp
  let X := (D:ℝ)/v
  have lowX : (m:ℝ)*k ≤ X := by
    apply (le_div_iff₀ vl).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le vp).mp floorLo
  have hiX : X ≤ (m:ℝ)*(k+1) := by
    apply (div_le_iff₀ vl).mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul vp).mp floorHi).le
  have loSq := sq_le_sq₀ (by positivity : 0 ≤ (m:ℝ)*k) (show 0 ≤ X by dsimp [X]; positivity) |>.mpr lowX
  have hiSq := sq_le_sq₀ (show 0 ≤ X by dsimp [X]; positivity) (by positivity : 0 ≤ (m:ℝ)*(k+1)) |>.mpr hiX
  have lo : (progression m t (m*k):ℝ) ≤ (row D m r v:ℝ) := by rw [eq]; exact_mod_cast lower
  have hi : (row D m r v:ℝ) ≤ (progression m t (m*(k+1)):ℝ) := by rw [eq]; exact_mod_cast upper
  rw [prog_cast sm] at lo hi
  push_cast at hi
  have tm : (t:ℝ) ≤ m := by exact_mod_cast sm.le
  have cmp : 0 ≤ (t:ℝ)*k := by positivity
  have tHi := mul_le_mul_of_nonneg_right tm (show 0 ≤ (k:ℝ)+1 by positivity)
  have mx := mul_le_mul_of_nonneg_left lowX ml.le
  have scaledLo := mul_le_mul_of_nonneg_left lo ml.le
  have scaledHi := mul_le_mul_of_nonneg_left hi ml.le
  have mtlo := mul_nonneg ml.le cmp
  have mthi := mul_le_mul_of_nonneg_left tHi ml.le
  change |(row D m r v:ℝ) - X^2/(2*m)| ≤ 2*X+2*m
  have den : 0 < 2*(m:ℝ) := by positivity
  have div := div_mul_cancel₀ (X^2) den.ne'
  rw [abs_le]
  constructor <;> apply (mul_le_mul_iff_of_pos_right den).mp <;>
    nlinarith only [div, loSq, hiSq, mx, scaledLo, scaledHi, mtlo, mthi, sq_nonneg (m:ℝ),
      mul_nonneg ml.le (show 0 ≤ X by dsimp [X]; positivity)]


noncomputable def weight (m v : ℕ) : ℚ := if v.Coprime m then 1 / (2*(m:ℚ)*v^2) else 0

noncomputable def constant (m K : ℕ) : ℚ := ∑ v ∈ Icc 1 K, weight m v

noncomputable def partialMass (D m r K : ℕ) : ℕ := ∑ v ∈ Icc 1 K, row D m r v

private theorem error {m v r : ℕ} (mp : 0<m) (vp : 0<v) (unit : r.Coprime m) (D : ℕ) :
    |(row D m r v : ℝ) - (D:ℝ)^2*(weight m v : ℝ)| ≤ 2*(D:ℝ)*(v:ℝ)⁻¹+2*m := by
  by_cases cop : v.Coprime m
  · simp only [weight, if_pos cop, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
    convert row_error mp vp cop D r using 1 <;> ring_nf
  · rw [weight, if_neg cop, noncop_row unit cop]
    simp
    positivity

private theorem prefix_sum_error {m r : ℕ} (mp : 0<m) (unit : r.Coprime m) (D K : ℕ) :
    |(partialMass D m r K : ℝ) - (D:ℝ)^2*(constant m K : ℝ)| ≤
      ∑ v ∈ Icc 1 K, (2*(D:ℝ)*(v:ℝ)⁻¹+2*m) := by
  have sum := (abs_sum_le_sum_abs (fun v => (row D m r v : ℝ)-(D:ℝ)^2*(weight m v : ℝ))
    (Icc 1 K)).trans (sum_le_sum fun v hv => error mp (mem_Icc.mp hv).1 unit D)
  simpa only [partialMass, constant, sum_sub_distrib, ←mul_sum, Nat.cast_sum, Rat.cast_sum] using sum

/-- The truncated main term uses only the moduli and the complementary divisors.
The error for the full finite sum has an explicit harmonic bound. -/
theorem main_term {m r : ℕ} (mp : 0<m) (unit : r.Coprime m) (D : ℕ) :
    |(mass D m r : ℝ) - (D:ℝ)^2*(constant m D : ℝ)| ≤
      2*(D:ℝ)*(1+Real.log D) + 2*m*D := by
  rw [mass_rows]
  have bound := prefix_sum_error mp unit D D
  rw [sum_add_distrib, ←mul_sum, sum_const, nsmul_eq_mul, Nat.card_Icc] at bound
  have harmonic : (∑ v ∈ Icc 1 D, (v:ℝ)⁻¹) ≤ 1+Real.log D := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log D
  have h := mul_le_mul_of_nonneg_left harmonic (by positivity : 0 ≤ 2*(D:ℝ))
  dsimp only [partialMass] at bound
  simp only [Nat.add_sub_cancel, mul_comm (D:ℝ) (2*(m:ℝ))] at bound
  linarith only [bound,h]

private theorem finite_error {m r : ℕ} (mp : 0<m) (unit : r.Coprime m) (D K : ℕ) :
    |(partialMass D m r K : ℝ) - (D:ℝ)^2*(constant m K : ℝ)| ≤ K*(2*D+2*m) := by
  apply (prefix_sum_error mp unit D K).trans
  calc
    _ ≤ ∑ _v ∈ Icc 1 K, (2*(D:ℝ)+2*m) := by
      apply sum_le_sum
      intro v hv
      have one : (1:ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
      have h := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ one) (by positivity : 0 ≤ 2*(D:ℝ))
      linarith
    _ = _ := by simp [nsmul_eq_mul, mul_add]

private theorem row_upper {v : ℕ} (vp : 0<v) (D m r : ℕ) :
    (row D m r v : ℝ) ≤ (D:ℝ)^2/(v:ℝ)^2 := by
  let V := (Icc 1 (D/v)).filter (fun u => (u*v)%m = r%m)
  have bd : row D m r v ≤ ∑ _u ∈ V, D/v :=
    sum_le_sum (fun u hu => (mem_Icc.mp (mem_filter.mp hu).1).2)
  have card : V.card ≤ D/v := (card_filter_le ..).trans_eq (by simp)
  simp only [sum_const, nsmul_eq_mul] at bd
  have nat := bd.trans (Nat.mul_le_mul_right _ card)
  have cast : (row D m r v : ℝ) ≤ (↑(D/v):ℝ)^2 := by exact_mod_cast (by simpa [sq] using nat)
  apply cast.trans
  rw [←div_pow]
  apply pow_le_pow_left₀ (by positivity)
  apply (le_div_iff₀ (by exact_mod_cast vp : (0:ℝ)<v)).mpr
  exact_mod_cast Nat.div_mul_le_self D v

private theorem reciprocal_step {X : ℝ} (xp : 0<X) : 1/(X+1)^2 ≤ 1/X-1/(X+1) := by
  calc
    _ ≤ 1/(X*(X+1)) := one_div_le_one_div_of_le (by positivity) (by nlinarith only [xp])
    _ = _ := by field_simp

/-- Omitting every complementary divisor larger than K costs at most D²/K,
without any distribution assumption on their residues. -/
theorem tail {K D : ℕ} (kp : 0<K) (le : K ≤ D) (m r : ℕ) :
    (mass D m r : ℝ) ≤ (partialMass D m r K : ℝ)+(D:ℝ)^2/K := by
  have step (j : ℕ) : (partialMass D m r (K+j) : ℝ) ≤
      (partialMass D m r K : ℝ) + (D:ℝ)^2/K - (D:ℝ)^2/(K+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have add : partialMass D m r (K+(j+1)) = partialMass D m r (K+j) + row D m r (K+j+1) := by
        rw [show K+(j+1) = (K+j)+1 by omega, partialMass, sum_Icc_succ_top (by omega : 1≤K+j+1)]
        rfl
      let X : ℝ := K+j
      have xp : 0<X := by dsimp [X]; positivity
      have recip := reciprocal_step xp
      have rowbd := row_upper (by omega : 0<K+j+1) D m r
      push_cast at rowbd
      change (row D m r (K+j+1):ℝ) ≤ (D:ℝ)^2/(X+1)^2 at rowbd
      change _ ≤ _ + _ - (D:ℝ)^2/X at ih
      rw [add,Nat.cast_add]
      push_cast
      rw [←add_assoc (K:ℝ) (j:ℝ) 1]
      change _ ≤ _ + _ - (D:ℝ)^2/(X+1)
      have scaled := mul_le_mul_of_nonneg_left recip (sq_nonneg (D:ℝ))
      simp only [mul_sub, ←mul_div_assoc, mul_one] at scaled
      linarith only [ih,rowbd,scaled]
  rw [mass_rows]
  change (partialMass D m r D : ℝ) ≤ _
  have bound := step (D-K)
  rw [Nat.add_sub_of_le le] at bound
  exact bound.trans (sub_le_self _ (by positivity))

private theorem constants : (31:ℚ)/500 ≤ constant 13 256 ∧ constant 12 256 ≤ (23:ℚ)/500 := by
  decide +kernel

theorem separation {D : ℕ} (big : 2^2047 ≤ D) :
    (D:ℝ)^2/96 + (mass D 12 7 : ℝ) < (mass D 13 6 : ℝ) := by
  have le : 256 ≤ D := (by decide : 256 ≤ 2^2047).trans big
  have large : (10000000 : ℝ) ≤ D := by exact_mod_cast (by decide : 10000000 ≤ 2^2047).trans big
  have pos : (0:ℝ) < D := by linarith only [large]
  have left := (abs_le.mp (finite_error (by decide : 0<13) (by decide : Nat.Coprime 6 13) D 256)).1
  have right := (abs_le.mp (finite_error (by decide : 0<12) (by decide : Nat.Coprime 7 12) D 256)).2
  have lower : (partialMass D 13 6 256 : ℝ) ≤ (mass D 13 6 : ℝ) := by
    rw [mass_rows]
    exact_mod_cast sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right le) (fun _ _ _ => Nat.zero_le _)
  have upper := tail (by decide : 0<256) le 12 7
  have c1 : (31:ℝ)/500 ≤ (constant 13 256 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr constants.1
  have c2 : (constant 12 256 : ℝ) ≤ (23:ℝ)/500 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr constants.2
  have d1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg (D:ℝ))
  have d2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg (D:ℝ))
  norm_num only [Nat.cast_ofNat] at left right upper
  nlinarith only [left,right,lower,upper,d1,d2,large,mul_le_mul_of_nonneg_right large pos.le]

private theorem weight_bounds {m : ℕ} (mp : 0<m) (v : ℕ) :
    0 ≤ (weight m v : ℝ) ∧ (weight m v : ℝ) ≤ 1/(v:ℝ)^2 := by
  by_cases cop : v.Coprime m
  · simp only [weight, if_pos cop, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_ofNat]
    by_cases zero : v=0
    · simp [zero]
    have one : (1 : ℝ) ≤ m := by exact_mod_cast mp
    have vp : 0 < (v:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    exact ⟨by positivity, one_div_le_one_div_of_le (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_right one (sq_nonneg (v:ℝ)), sq_nonneg (v:ℝ)])⟩
  · simp [weight, cop]

/-- Sum of 1/(2m v²) over positive v coprime to m. The v=0 term is zero. -/
noncomputable def limitingConstant (m : ℕ) : ℝ := ∑' v : ℕ, (weight m v : ℝ)

private theorem limit_tail {m D : ℕ} (mp : 0<m) (dp : 0<D) :
    (constant m D : ℝ) ≤ limitingConstant m ∧ limitingConstant m ≤ (constant m D : ℝ)+1/D := by
  have conv : Summable (fun v : ℕ => (weight m v : ℝ)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).of_nonneg_of_le
      (fun v => (weight_bounds mp v).1) (fun v => (weight_bounds mp v).2)
  have index (j : ℕ) : (constant m j : ℝ) = ∑ v ∈ range (j+1), (weight m v:ℝ) := by
    have sets : insert 0 (Icc 1 j) = Icc 0 j := by ext v; simp; omega
    rw [constant, Rat.cast_sum, Nat.range_succ_eq_Icc_zero, ←sets, sum_insert (by simp)]
    simp [weight]
  constructor
  · unfold limitingConstant
    rw [index]
    exact conv.sum_le_tsum _ (fun i _ => (weight_bounds mp i).1)
  have tail' (j : ℕ) : (constant m (D+j) : ℝ) ≤
      (constant m D : ℝ) + 1/D - 1/((D:ℝ)+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have add : constant m (D+(j+1)) = constant m (D+j) + weight m (D+j+1) := by
        rw [show D+(j+1) = (D+j)+1 by omega, constant, sum_Icc_succ_top (by omega : 1≤D+j+1)]
        rfl
      let X : ℝ := D+j
      have xp : 0<X := by dsimp [X]; positivity
      have recip := reciprocal_step xp
      have bd := (weight_bounds mp (D+j+1)).2
      push_cast at bd
      rw [add, Rat.cast_add, Nat.cast_succ, ←add_assoc]
      linarith only [ih, bd, recip]
  apply le_of_tendsto conv.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (D+1)] with n hn
  have bound := tail' (n-(D+1))
  let j := n-(D+1)
  have eq : n = (D+j)+1 := by dsimp [j]; omega
  rw [eq, ←index]
  exact bound.trans (sub_le_self _ (by positivity))

/-- Uniform fixed-modulus main term with explicit error, obtained without a
prime-distribution hypothesis. -/
theorem asymptotic {D m r : ℕ} (dp : 0<D) (mp : 0<m) (unit : r.Coprime m) :
    |(mass D m r : ℝ) - (D:ℝ)^2*limitingConstant m| ≤
      2*(D:ℝ)*(1+Real.log D) + 2*m*D + D := by
  obtain ⟨lo, hi⟩ := limit_tail mp dp
  have lower := mul_le_mul_of_nonneg_left lo (sq_nonneg (D:ℝ))
  have upper := mul_le_mul_of_nonneg_left hi (sq_nonneg (D:ℝ))
  have err := abs_le.mp (main_term mp unit D)
  have id : (D:ℝ)^2*(1/D) = D := by
    field_simp [show (D:ℝ) ≠ 0 by exact_mod_cast dp.ne']
    ring
  rw [abs_le]
  constructor <;> nlinarith only [err.1, err.2, lower, upper, id, (show (0:ℝ) ≤ D by positivity)]

end PrimeFactors.DivisorMassProgression
