import PrimeFactors.SquareWaveSharedDivisor

/-! # Independent shifts multiply the imbalance bounds for a four-wave row -/

namespace PrimeFactors.SquareWaveOrbitProduct

open Finset SquareWaveShiftCorrelation SquareWaveDisagreement SquareWaveSharedDivisor
open private PrimeFactors.SquareWaveDisagreement.sum_rotate PrimeFactors.SquareWaveDisagreement.stay
  PrimeFactors.SquareWaveDisagreement.full_bit PrimeFactors.SquareWaveDisagreement.full
  PrimeFactors.SquareWaveDisagreement.per from PrimeFactors.SquareWaveDisagreement

private theorem omit_shifts {ι : Type*} (A : Finset ι) (f : ℕ→ℚ) (s : ι→ℕ)
    (inv : ∀j∈A,∀x, f (x+s j)=f x) (x : ℕ) : f (x+∑j∈A,s j)=f x := by
  classical
  induction A using Finset.induction_on generalizing x with
  | empty=>simp
  | @insert j A fresh ih=>
    rw [sum_insert fresh,←Nat.add_assoc,ih (fun l hl=>inv l (mem_insert_of_mem hl))]
    exact inv j (mem_insert_self ..) x

/-- Average over a product of shift choices. Each shift leaves all functions
except its own fixed, so the sum over the choices factors exactly. -/
theorem tensor {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ) (d S : ι→ℕ)
    (f : ι→ℕ→ℚ) (b : ι→ℚ) (per : Function.Periodic (fun x=>∏i,f i x) L)
    (cross : ∀i j,i≠j→∀x t,f i (x+S j*t)=f i x)
    (single : ∀i x, |∑t∈range (d i), f i (x+S i*t)|=b i) :
    (∏i,(d i:ℚ))*|∑x∈range L,∏i,f i x|≤(L:ℚ)*∏i,b i := by
  classical
  let Ω:=∀i,Fin (d i)
  let s (t : Ω):=∑i,S i*(t i).val
  have separate (x : ℕ) (t : Ω) (i : ι) : f i (x+s t)=f i (x+S i*(t i).val) := by
    have split:=sum_erase_add (univ:Finset ι) (fun j=>S j*(t j).val) (mem_univ i)
    have e : x+s t=(x+S i*(t i).val)+∑j∈univ.erase i,S j*(t j).val := by dsimp only at split; dsimp only [s]; omega
    rw [e]; apply omit_shifts; intro j hj y; exact cross i j (mem_erase.mp hj).1.symm y _
  have row (x : ℕ) : |∑t:Ω,∏i,f i (x+s t)|=∏i,b i := by
    have eq (t : Ω) : (∏i,f i (x+s t))=∏i,f i (x+S i*(t i).val) :=
      prod_congr rfl (fun i _=>separate x t i)
    simp only [eq]
    rw [←Fintype.prod_sum (fun i (t:Fin (d i))=>f i (x+S i*t.val))]
    rw [Finset.abs_prod]; apply prod_congr rfl; intro i _
    rw [Fin.sum_univ_eq_sum_range (fun t=>f i (x+S i*t))]; exact single i x
  have cap:=(abs_sum_le_sum_abs (fun x=>∑t:Ω,∏i,f i (x+s t)) (range L)).trans
    (le_of_eq (sum_congr rfl (fun x _=>row x)))
  rw [sum_comm] at cap
  have shifted (t : Ω) : (∑x∈range L,∏i,f i (x+s t))=∑x∈range L,∏i,f i x :=
    PrimeFactors.SquareWaveDisagreement.sum_rotate per (s t)
  have nonneg : 0≤∏i,(d i:ℚ):=prod_nonneg fun i _=>Nat.cast_nonneg _
  simpa only [shifted,sum_const,card_univ,nsmul_eq_mul,card_range,Ω,Fintype.card_pi,Fintype.card_fin,
    Nat.cast_prod,abs_mul,abs_of_nonneg nonneg] using cap

private theorem four_gcd {h k u v : ℕ} (hk : h.Coprime k) (uv : u.Coprime v) :
    (h*k).gcd (u*v)=h.gcd v*k.gcd v*(h.gcd u)*(k.gcd u) := by
  rw [Nat.Coprime.gcd_mul _ uv,Nat.gcd_comm (h*k) u,Nat.gcd_comm (h*k) v,
    Nat.Coprime.gcd_mul _ hk,Nat.Coprime.gcd_mul _ hk]
  rw [Nat.gcd_comm u h,Nat.gcd_comm u k,Nat.gcd_comm v h,Nat.gcd_comm v k];ring

set_option maxHeartbeats 500000 in
/-- Combining the four shifts bounds the bias by the reciprocal of the
whole shared gcd, even when its primes lie in different coordinates. -/
theorem bias {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (hk : h.Coprime k) (uv : u.Coprime v) :
    let G:=(h*k).gcd (u*v)
    |1-2*distance h k u v|≤(G%2:ℕ)/(G:ℚ) := by
  intro G
  let D : Fin 4→ℕ:=![h.gcd v,k.gcd v,h.gcd u,k.gcd u]
  let w : Fin 4→ℕ:=![h*v,k*v,h*u,k*u]
  obtain ⟨s0,o0,a01,a02,a03⟩:=exists_step hp vp hk uv (Nat.gcd_pos_of_pos_left v hp)
    (Nat.gcd_dvd_left h v) (Nat.gcd_dvd_right h v)
  obtain ⟨s1,o1,a10,a13,a12⟩:=exists_step kp vp hk.symm uv (Nat.gcd_pos_of_pos_left v kp)
    (Nat.gcd_dvd_left k v) (Nat.gcd_dvd_right k v)
  obtain ⟨s2,o2,a23,a20,a21⟩:=exists_step hp up hk uv.symm (Nat.gcd_pos_of_pos_left u hp)
    (Nat.gcd_dvd_left h u) (Nat.gcd_dvd_right h u)
  obtain ⟨s3,o3,a32,a31,a30⟩:=exists_step kp up hk.symm uv.symm (Nat.gcd_pos_of_pos_left u kp)
    (Nat.gcd_dvd_left k u) (Nat.gcd_dvd_right k u)
  let S : Fin 4→ℕ:=![s0,s1,s2,s3]
  let L:=length h k u v
  have wpos (i : Fin 4) : 0<w i := by fin_cases i <;> dsimp [w] <;> positivity
  have div (i j : Fin 4) (ne : i≠j) : 2*w i∣S j := by
    fin_cases i <;> fin_cases j <;> simp only [w,S,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons] <;> first | assumption | exact (ne rfl).elim
  have indiv (i : Fin 4) (x : ℕ) : |∑t∈range (D i),sign (w i) (x+S i*t)|=(D i%2:ℕ) := by
    fin_cases i
    · exact o0 x
    · exact o1 x
    · exact o2 x
    · exact o3 x
  have elem (i : ℕ) : (∏j,sign (w j) i)=1-2*(bit h k u v i:ℚ) := by
    rw [←PrimeFactors.SquareWaveDisagreement.full_bit]
    simp [Fin.prod_univ_four,w,PrimeFactors.SquareWaveDisagreement.full,mul_assoc]
  have period : Function.Periodic (fun i=>∏j,sign (w j) i) L := by
    intro i; simp only [elem]
    exact congrArg (fun x : ℚ=>1-2*x) (PrimeFactors.SquareWaveDisagreement.per hp kp up vp i)
  have sum : (∑i∈range L,∏j,sign (w j) i)=(L:ℚ)-2*(hits h k u v:ℚ) := by
    simp only [elem,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,←mul_sum,hits,Nat.cast_sum,L]
  have caps:=tensor L D S (fun j=>sign (w j)) (fun j=>(D j%2:ℕ)) period
    (fun i j ne x t=>PrimeFactors.SquareWaveDisagreement.stay (wpos i) ((div i j ne).trans (dvd_mul_right _ t)) x) indiv
  have eq : (∏i,D i)=G:=by simp [Fin.prod_univ_four,D,G,four_gcd hk uv,mul_assoc]
  have mod : (∏i,D i%2)=G%2 := by
    let A:=h.gcd v
    let B:=k.gcd v
    let C:=h.gcd u
    let E:=k.gcd u
    rw [←eq]; simp only [Fin.prod_univ_four,D,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons]
    simp only [Nat.mul_assoc]
    change A%2*(B%2*(C%2*(E%2)))=(A*(B*(C*E)))%2
    rw [Nat.mul_mod A,Nat.mul_mod B,Nat.mul_mod C]
    rcases Nat.mod_two_eq_zero_or_one A with a|a <;> rcases Nat.mod_two_eq_zero_or_one B with b|b <;>
      rcases Nat.mod_two_eq_zero_or_one C with c|c <;> rcases Nat.mod_two_eq_zero_or_one E with e|e <;> simp [a,b,c,e]
  rw [←Nat.cast_prod,←Nat.cast_prod,eq,mod,sum] at caps
  have lp : 0<L:=by dsimp [L,length]; positivity
  have lr : 0<(L:ℚ):=by exact_mod_cast lp
  have gp : 0<G:=Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp kp)
  have gr : 0<(G:ℚ):=by exact_mod_cast gp
  change |1-2*((hits h k u v:ℚ)/L)|≤_
  rw [show 1-2*((hits h k u v:ℚ)/L)=((L:ℚ)-2*(hits h k u v:ℚ))/L by field_simp,abs_div,abs_of_pos lr]
  apply (div_le_div_iff₀ lr gr).mpr; linarith only [caps]

end PrimeFactors.SquareWaveOrbitProduct
