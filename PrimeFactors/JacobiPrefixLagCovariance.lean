import PrimeFactors.JacobiPrefixVariance
import PrimeFactors.FilterSwapPhaseMoment

/-! # Exact cyclic squared increments of a semiprime Jacobi prefix -/

namespace PrimeFactors.JacobiPrefixLagCovariance
open Finset JacobiPrefixFourierBudget FilterSwapPhaseMoment
open private PrimeFactors.FilterSwapPhaseMoment.triangle_succ from PrimeFactors.FilterSwapPhaseMoment
open private PrimeFactors.JacobiPrefixFourierBudget.integer_correlation
  PrimeFactors.JacobiPrefixFourierBudget.ordinary_increment from PrimeFactors.JacobiPrefixFourierBudget

/-- A periodic integer quadratic, extended by reduction modulo the period. -/
def parabola (m h : ℕ) : ℤ := (h%m:ℕ)*((m:ℤ)-(h%m:ℕ))

private def kernel (m h : ℕ) : ℤ := (if m∣h then (m:ℤ) else 0)-1

private theorem next_mod {m : ℕ} (hm : 0<m) (h : ℕ) :
    (h+1)%m=if m∣h+1 then 0 else h%m+1 := by
  by_cases hit : m∣h+1
  · rw [if_pos hit,Nat.mod_eq_zero_of_dvd hit]
  · rw [if_neg hit,←Nat.mod_add_mod]
    have small:=Nat.mod_lt h hm
    have ne : h%m+1≠m := by
      intro eq
      apply hit
      apply Nat.dvd_of_mod_eq_zero
      rw [←Nat.mod_add_mod,eq,Nat.mod_self]
    exact Nat.mod_eq_of_lt (by omega)

private theorem partial_kernel {m : ℕ} (hm : 0<m) (h : ℕ) :
    ∑j∈range h,kernel m (j+1) = -(h%m:ℕ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih,next_mod hm h]
    unfold kernel
    split_ifs with hit
    · have eq : h%m+1=m := by
        have small:=Nat.mod_lt h hm
        have z:=Nat.mod_eq_zero_of_dvd hit
        rw [←Nat.mod_add_mod] at z
        by_contra ne
        rw [Nat.mod_eq_of_lt (by omega : h%m+1<m)] at z
        omega
      push_cast; omega
    · push_cast; ring

private theorem triangle_kernel {m : ℕ} (hm : 0<m) (h : ℕ) :
    triangle h (kernel m)=parabola m h := by
  induction h with
  | zero => simp [triangle,parabola]
  | succ h ih =>
    rw [PrimeFactors.FilterSwapPhaseMoment.triangle_succ,ih,partial_kernel hm h]
    simp only [parabola,kernel,dvd_zero,if_true,next_mod hm h]
    split_ifs with hit
    · have small:=Nat.mod_lt h hm
      have z:=Nat.mod_eq_zero_of_dvd hit
      rw [←Nat.mod_add_mod] at z
      have eq : h%m+1=m := by
        by_contra ne
        rw [Nat.mod_eq_of_lt (by omega : h%m+1<m)] at z
        omega
      have cast : (h%m:ℕ)=(m:ℤ)-1 := by omega
      rw [cast]; push_cast; ring
    · push_cast; ring

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]

private theorem corr (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) :
    FilterSwapPhaseMoment.correlation (jacobi (p*q)) (h•(1:ZMod (p*q)))=
      kernel (p*q) h-kernel p h-kernel q h := by
  have gcd := (Nat.coprime_primes hp.out hq.out).mpr ne
  have pdiv : p∣h%(p*q) ↔ p∣h := Nat.dvd_mod_iff (dvd_mul_right ..)
  have qdiv : q∣h%(p*q) ↔ q∣h := Nat.dvd_mod_iff (dvd_mul_left ..)
  have both : p*q∣h ↔ p∣h ∧ q∣h :=
    ⟨fun d=>⟨(dvd_mul_right ..).trans d,(dvd_mul_left ..).trans d⟩,
      fun d=>gcd.mul_dvd_of_dvd_of_dvd d.1 d.2⟩
  have val:=PrimeFactors.JacobiPrefixFourierBudget.integer_correlation ne op oq (h:ZMod (p*q))
  simp only [ZMod.val_natCast,pdiv,qdiv] at val
  unfold FilterSwapPhaseMoment.correlation
  simp only [nsmul_one]
  conv_lhs => arg 2; ext x; rw [mul_comm]
  rw [val]
  simp only [kernel,both,Nat.cast_mul]
  by_cases a : p∣h <;> by_cases b : q∣h <;> simp [a,b] <;> ring

/-- Integer prefix through x, using the canonical residue. -/
noncomputable def signedPrefix (N : ℕ) (x : ZMod N) : ℤ :=
  JacobiProgressionWeights.prefixSum N (x.val+1)

private theorem increment (ne : p≠q) (op : p≠2) (oq : q≠2) (x : ZMod (p*q)) :
    signedPrefix (p*q) (x+1)-signedPrefix (p*q) x=jacobi (p*q) (x+1) := by
  have eq:=PrimeFactors.JacobiPrefixFourierBudget.ordinary_increment ne op oq (x+1)
  simp only [add_sub_cancel_right,ordinary] at eq
  exact_mod_cast eq

private theorem window (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) (x : ZMod (p*q)) :
    signedPrefix (p*q) (x+h)-signedPrefix (p*q) x=windowTotal (jacobi (p*q)) 1 h (x+1) := by
  induction h with
  | zero => simp [windowTotal]
  | succ h ih =>
    simp only [windowTotal,sum_range_succ,nsmul_one,Nat.cast_succ] at ih ⊢
    rw [←ih,←add_assoc,add_right_comm x 1 (h:ZMod (p*q)),←increment ne op oq]
    ring

/-- Total squared increment over every origin of the ordinary cyclic prefix. -/
noncomputable def energy (N h : ℕ) [NeZero N] : ℤ :=
  ∑x : ZMod N,(signedPrefix N (x+h)-signedPrefix N x)^2

/-- Exact for every natural lag, even after multiple trips around the period. -/
theorem energy_eq (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) :
    energy (p*q) h=parabola (p*q) h-parabola p h-parabola q h := by
  unfold energy
  simp_rw [window ne op oq]
  have trans:=Equiv.sum_comp (Equiv.addRight (1:ZMod (p*q)))
    (fun x=>(windowTotal (jacobi (p*q)) 1 h x)^2)
  rw [show (∑x,(windowTotal (jacobi (p*q)) 1 h (x+1))^2)=_ from trans,second_moment]
  simp_rw [corr ne op oq]
  rw [←triangle_kernel (Nat.mul_pos hp.out.pos hq.out.pos),←triangle_kernel hp.out.pos,
    ←triangle_kernel hq.out.pos]
  simp only [triangle,mul_sub,sum_sub_distrib]
  ring

private theorem inside {m h : ℕ} (hm : 0<m) (le : h≤m) :
    parabola m h=(h:ℤ)*(m-h) := by
  rcases le.eq_or_lt with rfl|lt
  · simp [parabola]
  · simp [parabola,Nat.mod_eq_of_lt lt]

/-- Every short lag yields only one unknown scalar, the totient. -/
theorem short (ne : p≠q) (op : p≠2) (oq : q≠2) {h : ℕ} (lp : h≤p) (lq : h≤q) :
    energy (p*q) h=(h:ℤ)*((p-1:ℤ)*(q-1)+(h-1)) := by
  have n:=lp.trans (Nat.le_mul_of_pos_right _ hq.out.pos)
  rw [energy_eq ne op oq,inside (Nat.mul_pos hp.out.pos hq.out.pos) n,inside hp.out.pos lp,inside hq.out.pos lq]
  push_cast; ring

/-- At either side of the midpoint, the distance from that midpoint fixes the
value of every constituent parabola up to its squared modulus. -/
private theorem par_mid {m u h k : ℕ} (om : Odd m) (ou : Odd u) (ok : Odd k) (lt : k<m)
    (pos : 2*h+k=u*m ∨ 2*h=u*m+k) :
    4*parabola m h=(m:ℤ)^2-(k:ℤ)^2 := by
  obtain ⟨j,rfl⟩:=ou
  obtain ⟨a,rfl⟩:=om
  obtain ⟨b,rfl⟩:=ok
  let m:=2*a+1
  have decomp : (2*j+1)*(2*a+1)=2*(j*m)+m := by dsimp [m]; ring
  rw [decomp] at pos
  change 2*b+1<m at lt
  change 4*parabola m h=(m:ℤ)^2-((2*b+1:ℕ):ℤ)^2
  rcases pos with z|z
  · have eq : h=j*m+(a-b) := by dsimp [m] at lt z ⊢; omega
    have low : a-b<m := by dsimp [m]; omega
    have sub : ((a-b:ℕ):ℤ)=(a:ℤ)-b := by omega
    have rem : h%m=a-b := by rw [eq,Nat.mul_comm j m,Nat.mul_add_mod,Nat.mod_eq_of_lt low]
    simp only [parabola,rem,sub,m]
    push_cast; ring
  · have eq : h=j*m+(a+b+1) := by dsimp [m] at lt z ⊢; omega
    have low : a+b+1<m := by dsimp [m] at lt ⊢; omega
    have rem : h%m=a+b+1 := by rw [eq,Nat.mul_comm j m,Nat.mul_add_mod,Nat.mod_eq_of_lt low]
    simp only [parabola,rem,m]
    push_cast; ring

/-- For either parity-admissible lag h=(N±k)/2 and an odd k below both
prime factors, the first differences in this whole neighborhood are public. -/
theorem middle (ne : p≠q) (op : p≠2) (oq : q≠2) {k h : ℕ} (ok : Odd k)
    (lp : k<p) (lq : k<q) (pos : 2*h+k=p*q ∨ 2*h=p*q+k) :
    4*energy (p*q) h=((p:ℤ)^2-1)*((q:ℤ)^2-1)+(k:ℤ)^2-1 := by
  have po:=hp.out.odd_of_ne_two op
  have qo:=hq.out.odd_of_ne_two oq
  have ln:=lp.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)
  have ep:=par_mid po qo ok lp (by simpa only [Nat.mul_comm q p] using pos)
  have eq:=par_mid qo po ok lq pos
  have en:=par_mid (po.mul qo) (by decide : Odd (1:ℕ)) ok ln (by simpa only [one_mul] using pos)
  rw [energy_eq ne op oq]
  push_cast at en
  linear_combination en-ep-eq

/-- The arithmetic mean of the ordinary signed prefixes. -/
noncomputable def mean (N : ℕ) [NeZero N] : ℝ := (∑x : ZMod N,(signedPrefix N x:ℝ))/N

/-- Centered covariance with the normalization 1/N. -/
noncomputable def covariance (N h : ℕ) [NeZero N] : ℝ :=
  (∑x : ZMod N,((signedPrefix N (x+h):ℝ)-mean N)*((signedPrefix N x:ℝ)-mean N))/N

theorem covariance_difference (N h : ℕ) [NeZero N] :
    2*(N:ℝ)*(covariance N 0-covariance N h)=energy N h := by
  let F (x : ZMod N):ℝ:=(signedPrefix N x:ℝ)-mean N
  have eq : (energy N h:ℝ)=∑x,(F (x+h)-F x)^2 := by
    unfold energy
    push_cast
    apply sum_congr rfl
    intro x _
    dsimp [F]; ring
  have term (x : ZMod N) : (F (x+h)-F x)^2=(F (x+h))^2+F x^2-2*(F (x+h)*F x) := by ring
  have same := Equiv.sum_comp (Equiv.addRight (h:ZMod N)) (fun x=>F x^2)
  change ∑x : ZMod N,F (x+h)^2=∑x,F x^2 at same
  have nz : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  rw [eq]
  simp only [term,sum_sub_distrib,sum_add_distrib,←mul_sum,same]
  unfold covariance
  simp only [Nat.cast_zero,add_zero,←sq]
  change 2*(N:ℝ)*((∑x,F x^2)/N-(∑x,F (x+h)*F x)/N)=_
  field_simp; ring

private theorem real_variance (ne : p≠q) (op : p≠2) (oq : q≠2) :
    12*(((p*q:ℕ):ℝ))*covariance (p*q) 0=((p:ℝ)^2-1)*((q:ℝ)^2-1) := by
  let N:=p*q
  have cmp (x : ZMod N) : ordinary N x=((signedPrefix N x:ℝ):ℂ) := by simp [ordinary,signedPrefix]
  have avg : ((N:ℂ)⁻¹*∑x,ordinary N x)=((mean N:ℝ):ℂ) := by simp [mean,cmp,div_eq_inv_mul]
  have gap (x : ZMod N) : ‖ordinary N x-((N:ℂ)⁻¹*∑y,ordinary N y)‖^2=
      ((signedPrefix N x:ℝ)-mean N)^2 := by rw [avg,cmp,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have prev:=JacobiPrefixVariance.variance ne op oq
  change 12*(∑x : ZMod N,‖ordinary N x-((N:ℂ)⁻¹*∑y,ordinary N y)‖^2)=_ at prev
  simp only [gap] at prev
  have nz : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  change 12*(N:ℝ)*covariance N 0=_
  unfold covariance
  simp only [Nat.cast_zero,add_zero,←sq]
  rw [←prev]; field_simp; ring

/-- All admissible midpoint lags carry exactly the zero-lag variance
plus a public correction. This equation is cleared of denominators. -/
theorem midpoint_covariance (ne : p≠q) (op : p≠2) (oq : q≠2) {k h : ℕ} (ok : Odd k)
    (lp : k<p) (lq : k<q) (pos : 2*h+k=p*q ∨ 2*h=p*q+k) :
    8*((p*q:ℕ):ℝ)*(covariance (p*q) h+covariance (p*q) 0/2)=1-(k:ℝ)^2 := by
  have mid:=middle ne op oq ok lp lq pos
  have num : 4*(energy (p*q) h:ℝ)=((p:ℝ)^2-1)*((q:ℝ)^2-1)+(k:ℝ)^2-1 := by exact_mod_cast mid
  have diff:=covariance_difference (p*q) h
  have base:=real_variance ne op oq
  linear_combination base-num-4*diff

/-- The two offsets at distance j from the central adjacent sites agree,
with an explicitly known correction. -/
theorem midpoint_pair (ne : p≠q) (op : p≠2) (oq : q≠2) {j : ℕ}
    (lp : 2*j+1<p) (lq : 2*j+1<q) :
    let N:=p*q
    ∀h∈({N/2-j,N/2+1+j}:Finset ℕ),
      2*(N:ℝ)*(covariance N h+covariance N 0/2)=-(j:ℝ)*(j+1) := by
  let N:=p*q
  have large:=(lp.trans_le (Nat.le_mul_of_pos_right p hq.out.pos))
  have odd:=Nat.odd_iff.mp ((hp.out.odd_of_ne_two op).mul (hq.out.odd_of_ne_two oq))
  change 2*j+1<N at large
  change N%2=1 at odd
  dsimp only
  intro h hm
  simp only [mem_insert,mem_singleton] at hm
  have pos : 2*h+(2*j+1)=N ∨ 2*h=N+(2*j+1) := by
    change h=N/2-j ∨ h=N/2+1+j at hm
    omega
  have eq:=midpoint_covariance ne op oq (k:=2*j+1) ⟨j,rfl⟩ lp lq pos
  push_cast at eq ⊢
  linear_combination eq/4

/-- Two distinct 1,024-bit primes have a contiguous block of 2^1023
central lag values described by the same variance and public offsets. -/
theorem balanced_midpoint (ne : p≠q) (lp : 2^1023≤p) (lq : 2^1023≤q)
    {j : ℕ} (bound : j<2^1022) :
    let N:=p*q
    ∀h∈({N/2-j,N/2+1+j}:Finset ℕ),
      2*(N:ℝ)*(covariance N h+covariance N 0/2)=-(j:ℝ)*(j+1) := by
  apply midpoint_pair ne <;> omega

private theorem second_parabola {m : ℕ} (hm : 0<m) (h : ℕ) :
    parabola m (h+2)-2*parabola m (h+1)+parabola m h=2*kernel m (h+1) := by
  have a:=PrimeFactors.FilterSwapPhaseMoment.triangle_succ h (kernel m)
  have b:=PrimeFactors.FilterSwapPhaseMoment.triangle_succ (h+1) (kernel m)
  simp only [triangle_kernel hm,sum_range_succ] at a b
  linear_combination b-a

omit [NeZero (p*q)] in
private theorem public_kernel (ne : p≠q) {u : ℕ} (unit : ¬p*q∣u) :
    -(kernel (p*q) u-kernel p u-kernel q u)=
      if (p*q).gcd u=1 then -1 else ((p*q).gcd u:ℤ)-1 := by
  by_cases a : p∣u
  · have b : ¬q∣u := fun h=>unit (((Nat.coprime_primes hp.out hq.out).mpr ne).mul_dvd_of_dvd_of_dvd a h)
    have g : (p*q).gcd u=p := by
      rw [mul_comm p q]; exact Nat.gcd_mul_of_coprime_of_dvd (hq.out.coprime_iff_not_dvd.mpr b) a
    simp [kernel,unit,a,b,g,hp.out.ne_one]; ring
  · by_cases b : q∣u
    · have g := Nat.gcd_mul_of_coprime_of_dvd (hp.out.coprime_iff_not_dvd.mpr a) b
      simp [kernel,unit,a,b,g,hq.out.ne_one]
    · have g : (p*q).Coprime u := Nat.coprime_mul_iff_left.mpr ⟨hp.out.coprime_iff_not_dvd.mpr a,hq.out.coprime_iff_not_dvd.mpr b⟩
      simp [kernel,unit,a,b,show (p*q).gcd u=1 from g]

/-- At every nonzero lag modulo N the centered covariance curvature is
public. When it differs from −1 the same gcd is already a proper divisor. -/
theorem public_curvature (ne : p≠q) (op : p≠2) (oq : q≠2) (h : ℕ) (nz : ¬p*q∣h+1) :
    ((p*q:ℕ):ℝ)*(covariance (p*q) (h+2)-2*covariance (p*q) (h+1)+covariance (p*q) h)=
      if (p*q).gcd (h+1)=1 then -1 else ((p*q).gcd (h+1):ℝ)-1 := by
  let N:=p*q
  have ec : energy N (h+2)-2*energy N (h+1)+energy N h=
      2*(kernel N (h+1)-kernel p (h+1)-kernel q (h+1)) := by
    simp only [N,energy_eq ne op oq]
    linear_combination second_parabola (Nat.mul_pos hp.out.pos hq.out.pos) h-
      second_parabola hp.out.pos h-second_parabola hq.out.pos h
  have ev : -(energy N (h+2)-2*energy N (h+1)+energy N h)=
      2*(if N.gcd (h+1)=1 then -1 else (N.gcd (h+1):ℤ)-1) := by
    rw [ec,←public_kernel ne nz]; ring
  have er : -((energy N (h+2):ℝ)-2*energy N (h+1)+energy N h)=
      2*(if N.gcd (h+1)=1 then -1 else (N.gcd (h+1):ℝ)-1) := by exact_mod_cast ev
  change (N:ℝ)*(covariance N (h+2)-2*covariance N (h+1)+covariance N h)=_
  linear_combination (er-covariance_difference N (h+2)+2*covariance_difference N (h+1)-
    covariance_difference N h)/2

/-- Lag 3 and two different pairs of near-midpoint lags at N=77. -/
theorem seventy_seven :
    energy 77 3=186 ∧ energy 77 36=1446 ∧ energy 77 41=1446 ∧
    energy 77 38=1440 ∧ energy 77 39=1440 := by
  letI : Fact (Nat.Prime 7):=⟨by decide⟩
  letI : Fact (Nat.Prime 11):=⟨by decide⟩
  have e:=energy_eq (p:=7) (q:=11) (by decide) (by decide) (by decide)
  norm_num [show (77:ℕ)=7*11 by decide,e,parabola]

end PrimeFactors.JacobiPrefixLagCovariance
