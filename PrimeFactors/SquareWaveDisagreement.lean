import PrimeFactors.SquareWaveShiftCorrelation

/-! # Charging the change of a translated pair to disagreement of two rows -/

namespace PrimeFactors.SquareWaveDisagreement

open Finset SquareWaveShiftCorrelation
open private PrimeFactors.SquareWaveShiftCorrelation.blocks from PrimeFactors.SquareWaveShiftCorrelation

/-- Count a difference on cell i directly from the four integer floors. -/
def bit (h k u v i : ℕ) : ℕ := (i/(h*v)+i/(k*v)+i/(h*u)+i/(k*u))%2

def length (h k u v : ℕ) := 2*h*k*u*v

noncomputable def hits (h k u v : ℕ) := ∑i∈range (length h k u v),bit h k u v i

noncomputable def distance (h k u v : ℕ) : ℚ := (hits h k u v:ℚ)/length h k u v

private theorem values (w i : ℕ) : sign w i=1 ∨ sign w i= -1 := neg_one_pow_eq_or ..

private noncomputable def full (h k u v i : ℕ) := (sign (h*v) i*sign (k*v) i)*(sign (h*u) i*sign (k*u) i)

private theorem full_bit (h k u v i : ℕ) : full h k u v i=1-2*(bit h k u v i:ℚ) := by
  let e:=i/(h*v)+i/(k*v)+i/(h*u)+i/(k*u)
  have ex : full h k u v i=(-1:ℚ)^e := by simp [full,sign,e,pow_add,mul_assoc]
  rw [ex]; change (-1:ℚ)^e=1-2*(e%2:ℕ)
  have same : (-1:ℚ)^e=(-1:ℚ)^(e%2) := by
    conv_lhs=>rw [←Nat.mod_add_div e 2,pow_add,pow_mul]; norm_num
  rw [same]
  rcases Nat.mod_two_eq_zero_or_one e with z|z <;> norm_num [z]

private theorem stay {w : ℕ} (wp : 0<w) {s : ℕ} (dv : 2*w∣s) (i : ℕ) :
    sign w (i+s)=sign w i := by
  obtain ⟨j,rfl⟩:=dv
  rw [sign,sign,show 2*w*j=w*(2*j) by ring,Nat.add_mul_div_left _ _ wp,pow_add,pow_mul]; norm_num

private theorem per {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v) :
    Function.Periodic (fun i=>(bit h k u v i:ℚ)) (length h k u v) := by
  intro i
  have eq : full h k u v (i+length h k u v)=full h k u v i := by
    dsimp only [full]
    rw [stay (Nat.mul_pos hp vp) (show 2*(h*v)∣length h k u v from ⟨k*u,by dsimp [length];ring⟩),
      stay (Nat.mul_pos kp vp) (show 2*(k*v)∣length h k u v from ⟨h*u,by dsimp [length];ring⟩),
      stay (Nat.mul_pos hp up) (show 2*(h*u)∣length h k u v from ⟨k*v,by dsimp [length];ring⟩),
      stay (Nat.mul_pos kp up) (show 2*(k*u)∣length h k u v from ⟨h*v,by dsimp [length];ring⟩)]
  simp only [full_bit] at eq
  linarith

private theorem sum_rotate {L : ℕ} {f : ℕ→ℚ} (p : Function.Periodic f L) (s : ℕ) :
    (∑i∈range L,f (i+s))=∑i∈range L,f i := by
  have a:=sum_range_add f s L
  have b:=sum_range_add f L s
  rw [Nat.add_comm s L] at a
  have aa : (∑i∈range s,f (L+i))=∑i∈range s,f i := by
    apply sum_congr rfl; intro i _; rw [Nat.add_comm,p i]
  rw [aa] at b
  simp_rw [Nat.add_comm s _] at a
  linarith

private theorem period_moved {h k v : ℕ} (hp : 0<h) (kp : 0<k) (vp : 0<v) (s : ℕ) :
    Function.Periodic (moved h k v s) (h*k*v) := by
  intro i
  let L:=h*k*v
  have pivot {w : ℕ} (wp : 0<w) (dv : w∣L) : sign w (i+L)*sign w (i+L+s)=sign w i*sign w (i+s) := by
    obtain ⟨j,hj⟩:=dv
    rw [show i+L+s=i+s+L by omega,hj]
    simp only [sign,Nat.add_mul_div_left _ _ wp,pow_add]
    have pm : ((-1:ℚ)^j)^2=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num
    linear_combination ((-1:ℚ)^(i/w)*(-1:ℚ)^((i+s)/w))*pm
  exact congrArg₂ (·*·) (pivot (Nat.mul_pos hp vp) ⟨k,by dsimp [L];ring⟩)
    (pivot (Nat.mul_pos kp vp) ⟨h,by dsimp [L];ring⟩)

private theorem sum_repeated {L : ℕ} {f : ℕ→ℚ} (p : Function.Periodic f L) (m : ℕ) :
    (∑i∈range (m*L), f i)=m*(∑i∈range L,f i) := by
  rw [PrimeFactors.SquareWaveShiftCorrelation.blocks]
  have same (j r : ℕ) : f (j*L+r)=f r := by rw [Nat.add_comm]; simpa using p.nat_mul j r
  simp [same,nsmul_eq_mul]

/-- At each site where a row disagrees with its own translate, it must differ
from a translation-invariant candidate at one or both of the two sites. -/
theorem shift_charge {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v) (j : ℕ) :
    let s:=2*h*k*u*j
    1-(∑i∈range (h*k*v),moved h k v s i)/(h*k*v:ℕ) ≤ 4*distance h k u v := by
  intro s
  let L:=length h k u v
  have point (i : ℕ) : 1-moved h k v s i ≤
      2*((bit h k u v i:ℚ)+(bit h k u v (i+s):ℚ)) := by
    have mul : full h k u v i*full h k u v (i+s)=moved h k v s i := by
      unfold full moved
      rw [stay (Nat.mul_pos hp up) (show 2*(h*u)∣s from ⟨k*j,by dsimp [s];ring⟩),
        stay (Nat.mul_pos kp up) (show 2*(k*u)∣s from ⟨h*j,by dsimp [s];ring⟩)]
      rcases values (h*u) i with e|e <;> rcases values (k*u) i with f|f <;> rw [e,f] <;> ring
    rw [←mul,full_bit,full_bit]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℚ) (bit h k u v i))
      (Nat.cast_nonneg (α:=ℚ) (bit h k u v (i+s)))]
  have total:=sum_le_sum (s:=range L) (fun i _=>point i)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,←mul_sum,sum_add_distrib,
    sum_rotate (per hp kp up vp) s] at total
  have len : L=(2*u)*(h*k*v) := by dsimp [L,length]; ring
  have repeated : (∑i∈range L,moved h k v s i)=(2*u:ℕ)*(∑i∈range (h*k*v),moved h k v s i) := by
    rw [len,sum_repeated (period_moved hp kp vp s) (2*u)]
  have count : (hits h k u v:ℚ)=∑i∈range L,(bit h k u v i:ℚ) := by simp [hits,L]
  rw [repeated,←count,len] at total
  change _≤4*((hits h k u v:ℚ)/L)
  rw [len]
  have pos : (0:ℚ)<((2*u)*(h*k*v):ℕ) := by exact_mod_cast (show 0<(2*u)*(h*k*v) by positivity)
  have hn : (h:ℚ)≠0:=by exact_mod_cast hp.ne'
  have kn : (k:ℚ)≠0:=by exact_mod_cast kp.ne'
  have vn : (v:ℚ)≠0:=by exact_mod_cast vp.ne'
  have un : (u:ℚ)≠0:=by exact_mod_cast up.ne'
  rw [←mul_div_assoc]
  apply (le_div_iff₀ pos).mpr
  push_cast at total ⊢
  convert total using 1 <;> (try field_simp) <;> ring

/-- One selected shift bounds the entire normalized cell distance. -/
theorem transfer {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (up : 0<u) (vp : 0<v)
    (cop : h.Coprime k) (j : ℕ) :
    let s:=2*h*k*u*j
    1-triangle (h*v) s*triangle (k*v) s-1/((h:ℚ)*k)≤4*distance h k u v := by
  intro s
  have hi:=(abs_le.mp (shift_bound hp kp vp cop s)).2
  have bound:=shift_charge hp kp up vp j
  change 1-_≤4*distance h k u v at bound
  linarith only [hi,bound]

theorem swap (h k u v : ℕ) : distance h k u v=distance u v h k := by
  simp only [distance,hits,length]
  rw [show 2*h*k*u*v=2*u*v*h*k by ring]
  congr 1; congr 1; apply sum_congr rfl; intro i _
  unfold bit
  rw [Nat.mul_comm u k,Nat.mul_comm v k,Nat.mul_comm u h,Nat.mul_comm v h]
  congr 1; omega

end PrimeFactors.SquareWaveDisagreement
