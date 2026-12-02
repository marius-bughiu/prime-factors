import PrimeFactors.JacobiPrefixMeanSquare

/-! # Exact reciprocal-chord mass of a cycle

Fourier-transforming the centered ramp gives the reciprocal-chord identity.
The only finite numerical inputs are the first two moments of a range. -/

namespace PrimeFactors.CyclicReciprocalChordMass

open Finset JacobiPrefixMeanSquare JacobiPrefixFourierBudget
open scoped Classical

variable {N : ℕ} [NeZero N]

theorem sum_val {R : Type} [AddCommMonoid R] (f : ℕ→R) :
    ∑x : ZMod N,f x.val=∑i∈range N,f i := by
  have rep (i : Fin N) : (ZMod.finEquiv N i).val = i.val := by
    have e : ZMod.finEquiv N i=(i.val:ZMod N) := by
      rw [←map_natCast (ZMod.finEquiv N) i.val]; congr; exact (Fin.cast_val_eq_self i).symm
    rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]
  calc
    _ = ∑i : Fin N,f (ZMod.finEquiv N i).val := (Equiv.sum_comp (ZMod.finEquiv N).toEquiv _).symm
    _ = _ := by simp_rw [rep]; exact Fin.sum_univ_eq_sum_range ..

private theorem moments (n : ℕ) :
    2*(∑i∈range n,(i:ℝ))=n*((n:ℝ)-1) ∧
    6*(∑i∈range n,(i:ℝ)^2)=n*((n:ℝ)-1)*(2*(n:ℝ)-1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [sum_range_succ,Nat.cast_succ]; constructor <;> nlinarith only [ih.1,ih.2]

private noncomputable def ramp (x : ZMod N) : ℂ := 2*(x.val:ℂ)-((N:ℂ)-1)

private theorem ramp_total : ∑x : ZMod N,ramp x=0 := by
  have rm := (moments N).1
  have r : 2*(∑x : ZMod N,(x.val:ℝ))=N*((N:ℝ)-1) := by rw [sum_val]; exact rm
  have eq:=congrArg (Complex.ofReal) r
  push_cast at eq
  simp only [ramp,sum_sub_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,eq,sub_self]
  ring

private theorem ramp_energy : 3*(∑x : ZMod N,‖ramp x‖^2) = N*((N:ℝ)^2-1) := by
  have row (x : ZMod N) : ‖ramp x‖^2=4*(x.val:ℝ)^2-4*((N:ℝ)-1)*x.val+((N:ℝ)-1)^2 := by
    have eq : ramp x=((2*(x.val:ℝ)-((N:ℝ)-1):ℝ):ℂ):=by unfold ramp; push_cast; rfl
    rw [eq,Complex.norm_real,Real.norm_eq_abs,sq_abs]; ring
  simp_rw [row]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [sum_val (fun i=>(i:ℝ)^2),sum_val (fun i=>(i:ℝ))]
  have m:=moments N
  nlinarith only [m.2,congrArg (fun u=>(-6*((N:ℝ)-1))*u) m.1]

private theorem increment (x : ZMod N) : ramp x-ramp (x-1)=2-(if x=0 then 2*(N:ℂ) else 0) := by
  have dp:=NeZero.pos N
  by_cases z : x=0
  · subst x
    have neg : (-1:ZMod N).val=N-1:=by cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.val_neg_one n
    simp only [ramp,zero_sub,ZMod.val_zero,neg,Nat.cast_zero,mul_zero,sub_self,if_true,if_pos rfl,Nat.cast_sub (by omega : 1≤N),Nat.cast_one]
    simp; ring
  · have one : (1:ZMod N).val=1:=by
      have mx:=x.val_lt
      have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr z)
      have :=ZMod.val_natCast_of_lt (n:=N) (a:=1) (by omega)
      simpa only [Nat.cast_one] using this
    have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr z)
    simp only [ramp,ZMod.val_sub (show (1:ZMod N).val≤x.val by omega),one,Nat.cast_sub xp,Nat.cast_one,if_neg z,sub_zero]
    ring

private theorem ramp_dft (k : ZMod N) (nz : k≠0) :
    (1-ZMod.stdAddChar (-k))*ZMod.dft ramp k= -2*(N:ℂ) := by
  rw [←difference]
  simp_rw [increment]
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul,mul_sub,sum_sub_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,
    zero_mul,neg_zero,AddChar.map_zero_eq_one,one_mul,←sum_mul]
  have sum : ∑t : ZMod N,ZMod.stdAddChar (-(t*k))=0:=by
    simp only [←mul_neg,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N),neg_eq_zero,if_neg nz,Nat.cast_zero]
  rw [sum,zero_mul,zero_sub]; ring

/-- This includes the zero mode with weight zero by the total inverse
convention. It is the finite identity sum csc²(pi k/N)=(N²−1)/3. -/
theorem total : 12*(∑k : ZMod N,chordWeight k)=(N:ℝ)^2-1 := by
  have dp : 0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  have terms (k : ZMod N) : ‖ZMod.dft ramp k‖^2=4*(N:ℝ)^2*chordWeight k := by
    by_cases zero : k=0
    · simp [zero,ZMod.dft_apply_zero,ramp_total,chordWeight]
    · have h:=congrArg (fun z : ℂ=>‖z‖^2) (ramp_dft k zero)
      simp only [norm_mul,mul_pow,Complex.norm_natCast,norm_neg,Complex.norm_ofNat] at h
      have val : 1-ZMod.stdAddChar (-k)≠0 := by
        intro z; apply zero
        apply neg_eq_zero.mp
        apply ZMod.injective_stdAddChar
        rw [AddChar.map_zero_eq_one]; exact (sub_eq_zero.mp z).symm
      rw [chordWeight,←div_eq_mul_inv]
      apply (eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr val))).mpr
      nlinarith only [h]
  have en:=parseval (ramp (N:=N))
  simp_rw [terms] at en
  rw [←mul_sum] at en
  apply mul_left_cancel₀ (a:=(N:ℝ)^2) (pow_ne_zero 2 dp.ne')
  nlinarith only [en,congrArg (fun u=>(N:ℝ)*u) (ramp_energy (N:=N))]

end PrimeFactors.CyclicReciprocalChordMass
