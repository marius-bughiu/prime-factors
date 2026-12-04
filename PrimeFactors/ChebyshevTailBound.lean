import PrimeFactors.ChebyshevOrbitShapeRealization
import PrimeFactors.OrbitShapeSchedule
import PrimeFactors.LucasNormExactCount
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Nat.Log

/-! A public tail cap for every Chebyshev seed over a prime field. -/
namespace PrimeFactors.ChebyshevTailBound

open ChebyshevOrbitShapeRealization TraceFoldedRight Function Polynomial

open private PrimeFactors.LucasNormExactCount.descent from PrimeFactors.LucasNormExactCount

variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_trace (z : (AlgebraicClosure (ZMod p))ˣ) :
    trace 1 (z^p) = (trace 1 z)^p := by
  simp only [trace,Units.val_one,one_mul,Units.val_pow_eq_pow_val,Units.val_inv_eq_inv_val,
    inv_pow,add_pow_char]

/-- Every trace has a reciprocal lift in the algebraic closure, including
the two repeated-root traces. Frobenius fixes or inverts the lift. -/
theorem lift_order (x : ZMod p) :
    ∃ z : (AlgebraicClosure (ZMod p))ˣ,
      algebraMap (ZMod p) _ x = trace 1 z ∧ (orderOf z ∣ p-1 ∨ orderOf z ∣ p+1) := by
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  let P : K[X] := X^2-C (f x)*X+1
  have degree : P.degree=2 := by dsimp [P]; compute_degree!
  obtain ⟨y,root⟩ := IsAlgClosed.exists_root P (by rw [degree];decide)
  have eq : y^2-f x*y+1=0 := by
    simpa [Polynomial.IsRoot,P] using root
  have ny : y≠0 := by intro h; simp [h] at eq
  let z := Units.mk0 y ny
  have tr : f x = trace 1 z := by
    change f x = y+1*y⁻¹
    field_simp
    linear_combination -eq
  have fixed : (f x)^p=f x := by rw [←map_pow,ZMod.pow_card]
  have lift : trace 1 (z^p)=trace 1 z := by
    calc trace 1 (z^p) = (trace 1 z)^p := frobenius_trace z
         _ = _ := tr ▸ fixed
  refine ⟨z,tr,?_⟩
  rcases (field_match ..).mp lift with same | inverse
  · left
    apply orderOf_dvd_iff_pow_eq_one.mpr
    apply mul_right_cancel (b:=z)
    rw [←pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le, same,one_mul]
  · right
    exact orderOf_dvd_iff_pow_eq_one.mpr (by simpa only [pow_succ] using inverse)

private theorem commutes (f : ZMod p →+* AlgebraicClosure (ZMod p)) (x : ZMod p) (j : ℕ) :
    f (step^[j] x) = step^[j] (f x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    simp only [step,map_sub,map_pow,map_ofNat,ih]

private theorem descend_shape {x : ZMod p} {z : (AlgebraicClosure (ZMod p))ˣ} {μ len : ℕ}
    (tr : algebraMap (ZMod p) _ x = trace 1 z) (shape : Shape (trace 1 z) μ len) :
    Shape x μ len := by
  let f := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
  intro i j ij
  rw [←f.injective.eq_iff,commutes,commutes]
  change step^[i] (algebraMap (ZMod p) _ x) = step^[j] (algebraMap (ZMod p) _ x) ↔ _
  rw [tr]
  exact shape i j ij

/-- The exact local shape has a 2-part dividing one of the two neighboring
group orders. The trace seed itself need not have a lift in the base field. -/
theorem every_seed (x : ZMod p) :
    ∃ μ len, 0<len ∧ Shape x μ len ∧ (2^μ ∣ p-1 ∨ 2^μ ∣ p+1) := by
  classical
  obtain ⟨z,tr,dv⟩ := lift_order x
  have pp := (Fact.out : p.Prime).one_lt
  have nz : orderOf z≠0 := by
    rintro zero
    rcases dv with d | d <;> rw [zero,zero_dvd_iff] at d <;> omega
  obtain ⟨μ,d,od,order⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have dp : 0<d := by obtain ⟨t,eq⟩ := od; omega
  have positive : ∃ k, 0<k ∧ Signed d k := by
    refine ⟨d.totient,Nat.totient_pos.mpr dp,Or.inl ?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0<2))).mp
      (Nat.ModEq.pow_totient od.coprime_two_left).symm
  let len := Nat.find positive
  have first := Nat.find_spec positive
  have shape := shape_of_first z order od first.1 first.2
    (fun k kp s => Nat.find_min' positive ⟨kp,s⟩)
  have small : 2^μ∣orderOf z := order ▸ dvd_mul_right ..
  exact ⟨μ,len,first.1,descend_shape tr shape,dv.imp (small.trans ·) (small.trans ·)⟩

theorem log_bound (x : ZMod p) :
    ∃ μ len, 0<len ∧ Shape x μ len ∧ μ≤Nat.log 2 (p+1) := by
  obtain ⟨μ,len,lp,shape,dv⟩ := every_seed x
  have pp := (Fact.out : p.Prime).one_lt
  refine ⟨μ,len,lp,shape,Nat.le_log_of_pow_le (by decide) ?_⟩
  rcases dv with d | d
  · exact (Nat.le_of_dvd (by omega : 0<p-1) d).trans (by omega)
  · exact Nat.le_of_dvd (by omega) d

/-- Only the public width bound is needed to choose the comparison menu. -/
theorem width_bound {w : ℕ} (width : p<2^w) (x : ZMod p) :
    ∃ μ len, 0<len ∧ Shape x μ len ∧ μ≤w := by
  obtain ⟨μ,len,lp,shape,cap⟩ := log_bound x
  have h := Nat.log_monotone (b:=2) (show p+1≤2^w by omega)
  rw [Nat.log_pow (by decide)] at h
  exact ⟨μ,len,lp,shape,cap.trans h⟩

/-- For an odd prime, every permitted tail occurs already with period one
at that same prime. This includes traces coming only from the extension. -/
theorem occurs_at_fixed_point {μ : ℕ} (odd : 2<p) (allowed : 2^μ∣p-1 ∨ 2^μ∣p+1) :
    ∃ x : ZMod p, Shape x μ 1 := by
  let K := AlgebraicClosure (ZMod p)
  let m := 2^μ
  have two : (2:K)≠0 := by
    change ((2:ℕ):K)≠0
    exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) odd) ((CharP.cast_eq_zero_iff K p 2).mp eq)
  letI : NeZero (m:K) := ⟨by dsimp [m]; push_cast; exact pow_ne_zero μ two⟩
  obtain ⟨y,root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  have mp : 0<m := Nat.two_pow_pos _
  let z := (root.isUnit mp).unit
  have order : orderOf z=m := (root.isUnit_unit mp).eq_orderOf.symm
  have fixed : trace 1 (z^p)=trace 1 z := by
    apply (field_match ..).mpr
    rcases allowed with split | nonsplit
    · have eq : z^(p-1)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rwa [order])
      left
      calc z^p = z^(p-1+1) := congrArg (z^·) (Nat.sub_add_cancel (by omega : 1≤p)).symm
           _ = z := by rw [pow_succ,eq,one_mul]
    · have eq : z^(p+1)=1 := orderOf_dvd_iff_pow_eq_one.mp (by rwa [order])
      exact Or.inr (by simpa only [pow_succ] using eq)
  obtain ⟨x,tr⟩ := PrimeFactors.LucasNormExactCount.descent (trace 1 z) ((frobenius_trace z).symm.trans fixed)
  refine ⟨x,descend_shape tr (shape_of_first (d:=1) z (by simpa [m] using order) (by decide)
    (by decide) (Or.inl (one_dvd _)) (fun k pos _ => pos))⟩

private theorem tail_unique {R : Type*} [Ring R] {x : R} {μ ν t u : ℕ}
    (s : Shape x μ t) (h : Shape x ν u) (tp : 0<t) (up : 0<u) : μ=ν := by
  apply le_antisymm
  · exact ((shape_cell s up).mp ((shape_cell h up).mpr ⟨le_rfl,dvd_rfl⟩)).1
  · exact ((shape_cell h tp).mp ((shape_cell s tp).mpr ⟨le_rfl,dvd_rfl⟩)).1

/-- An exact criterion for occurrence of a tail of any positive-period
orbit over this prime. -/
theorem possible_tail {μ : ℕ} (odd : 2<p) :
    (∃ (x : ZMod p) (len : ℕ), 0<len ∧ Shape x μ len) ↔
      2^μ∣p-1 ∨ 2^μ∣p+1 := by
  constructor
  · rintro ⟨x,t,tp,s⟩
    obtain ⟨ν,u,up,h,dv⟩ := every_seed x
    rwa [tail_unique s h tp up]
  · intro dv
    obtain ⟨x,s⟩ := occurs_at_fixed_point odd dv
    exact ⟨x,1,by decide,s⟩

open OrbitShapeSchedule

def Repeat (x : ZMod p) (c : Cell) : Prop := step^[c.1] x=step^[c.1+c.2] x

/-- The schedule chosen using only a public width bound preserves every
observable difference between the two prime-field equality patterns. -/
theorem width_schedule {q w : ℕ} [Fact q.Prime] (pw : p<2^w) (qw : q<2^w)
    (x : ZMod p) (y : ZMod q) (T : ℕ)
    (matchOn : ∀ c∈schedule T (min w T), Repeat x c ↔ Repeat y c) :
    ∀ c, Valid T c → (Repeat x c ↔ Repeat y c) := by
  obtain ⟨μ,t,tp,sh,mc⟩ := width_bound pw x
  obtain ⟨ν,u,up,sh',nc⟩ := width_bound qw y
  have legal {c : Cell} (mem : c∈schedule T (min w T)) : Valid T c := schedule_valid (min_le_right w T) mem
  have pres := (cap_tail (M:=w) (fun c h => legal h)).mpr (sufficient (min_le_right w T))
  have convert (c : Cell) (v : Valid T c) :
      (Repeat x c ↔ Repeat y c) ↔ (Hit μ t c ↔ Hit ν u c) :=
    iff_congr (shape_cell sh v.1) (shape_cell sh' v.1)
  intro c hc
  apply (convert c hc).mpr
  exact pres μ t ν u mc nc tp up (fun d hd => (convert d (legal hd)).mp (matchOn d hd)) c hc

end PrimeFactors.ChebyshevTailBound
