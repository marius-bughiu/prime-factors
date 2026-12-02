import PrimeFactors.JacobiPrefixFourierBudget
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/-! # Locating a large value of a short trigonometric polynomial on a coarse grid

The indices are signed integers in [−J,J]. Rounding a frequency down to
a multiple of 1/K changes the score by at most 2πJ/K times the coefficient
one-norm. The sampled scores have an exact finite Parseval identity whenever
the indices are distinct modulo K. -/

namespace PrimeFactors.OddGridCoarseFourier

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

noncomputable def phase (z : ℤ) (x : ℝ) : ℂ := circleMap 0 1 (-2*Real.pi*z*x)
noncomputable def score (z : ι→ℤ) (c : ι→ℂ) (x : ℝ) : ℂ := ∑i, c i*phase (z i) x

theorem phase_grid {K : ℕ} [NeZero K] (z : ℤ) (q : ℕ) :
    phase z ((q:ℝ)/K)=ZMod.stdAddChar (-((q:ZMod K)*(z:ZMod K))) := by
  rw [←show ((-(q:ℤ)*z:ℤ):ZMod K) = -((q:ZMod K)*(z:ZMod K)) by push_cast; ring,ZMod.stdAddChar_coe]
  simp only [phase,circleMap,Complex.ofReal_one,one_mul,zero_add]
  push_cast; congr 1; ring

theorem score_lip {J : ℕ} (z : ι→ℤ) (c : ι→ℂ) (size : ∀i,(z i).natAbs≤J) (x y : ℝ) :
    ‖score z c x-score z c y‖ ≤ (2*Real.pi*J*|x-y|)*(∑i,‖c i‖) := by
  have bound (i : ι) : ‖phase (z i) x-phase (z i) y‖≤2*Real.pi*J*|x-y| := by
    have h:=(lipschitzWith_circleMap 0 1).dist_le_mul (-2*Real.pi*(z i)*x) (-2*Real.pi*(z i)*y)
    rw [dist_eq_norm,Real.dist_eq] at h
    have zi : |(z i:ℝ)|≤J := by exact_mod_cast (show |z i|≤(J:ℤ) by simpa only [←Int.natCast_natAbs] using (Int.ofNat_le.mpr (size i)))
    change ‖circleMap 0 1 _-circleMap 0 1 _‖≤_
    apply h.trans
    have co : ((Real.nnabs 1:NNReal):ℝ)=1:=by norm_num
    rw [co,one_mul,←mul_sub,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zi (by positivity)) (abs_nonneg _)
  rw [score,score,←sum_sub_distrib,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum; intro i _
  rw [←mul_sub,norm_mul,mul_comm (2*Real.pi*J*|x-y|)]
  exact mul_le_mul_of_nonneg_left (bound i) (norm_nonneg _)

/-- The coarse sample index obtained by rounding down. No wraparound or
implicit nearest-integer search is involved. -/
def bucket (d K x : ℕ) := K*x/d

theorem bucket_lt {d K x : ℕ} (dp : 0<d) (kp : 0<K) (hx : x<d) : bucket d K x<K :=
  (Nat.div_lt_iff_lt_mul dp).mpr (Nat.mul_lt_mul_of_pos_left hx kp)

theorem bucket_distance {d K : ℕ} (dp : 0<d) (kp : 0<K) (x : ℕ) :
    |(x:ℝ)/d-(bucket d K x:ℝ)/K|≤1/(K:ℝ) := by
  have dl : bucket d K x*d≤K*x:=Nat.div_mul_le_self ..
  have dh : K*x<(bucket d K x+1)*d:=(Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have dpR : (0:ℝ)<d := by exact_mod_cast dp
  have kpR : (0:ℝ)<K := by exact_mod_cast kp
  have loR : (bucket d K x:ℝ)*d≤K*x := by exact_mod_cast dl
  have hiR : (K:ℝ)*x<((bucket d K x:ℝ)+1)*d := by exact_mod_cast dh
  have le : (bucket d K x:ℝ)/K≤(x:ℝ)/d := (div_le_div_iff₀ kpR dpR).mpr (by linarith only [loR])
  rw [abs_of_nonneg (sub_nonneg.mpr le)]
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ)<d*K by positivity)).mp
  field_simp [dpR.ne',kpR.ne']
  nlinarith only [hiR]

/-- A direct evaluation uses one term per supplied coefficient per coarse
sample. The two endpoint bounds leave a margin for inexact samples. -/
theorem locate {d J K : ℕ} (dp : 0<d) (kp : 0<K) (fine : 256*J≤K)
    (z : ι→ℤ) (c : ι→ℂ) (size : ∀i,(z i).natAbs≤J) (T : ℝ) (mass : ∑i,‖c i‖≤T)
    (x : ℕ) (large : T≤8*‖score z c ((x:ℝ)/d)‖) (approx : ℕ→ℂ)
    (cert : ‖score z c ((bucket d K x:ℝ)/K)-approx (bucket d K x)‖≤T/64) :
    5*T≤64*‖approx (bucket d K x)‖ := by
  let b:=bucket d K x
  have tp : 0≤T := (sum_nonneg (fun _ _=>norm_nonneg _)).trans mass
  have kpR : 0<(K:ℝ):=by exact_mod_cast kp
  have ratio : (2*Real.pi*J)*(1/(K:ℝ))≤1/32 := by
    rw [one_div,←div_eq_mul_inv,div_le_iff₀ kpR]
    have factor := mul_le_mul_of_nonneg_right Real.pi_le_four (Nat.cast_nonneg J : (0:ℝ)≤J)
    have order : (256:ℝ)*J≤K:=by exact_mod_cast fine
    linarith only [factor,order]
  have delta:=score_lip z c size ((x:ℝ)/d) ((b:ℝ)/K)
  have gap:=mul_le_mul_of_nonneg_left (bucket_distance dp kp x) (show (0:ℝ)≤2*Real.pi*J by positivity)
  have changeScore : ‖score z c ((x:ℝ)/d)-score z c ((b:ℝ)/K)‖≤T/32 := by
    apply delta.trans
    calc _ ≤ (1/32:ℝ)*T := mul_le_mul (gap.trans ratio) mass (sum_nonneg (fun _ _=>norm_nonneg _)) (by norm_num)
         _ = _ := by ring
  have near:=norm_sub_norm_le (score z c ((x:ℝ)/d)) (score z c ((b:ℝ)/K))
  have read:=norm_sub_norm_le (score z c ((b:ℝ)/K)) (approx b)
  change 5*T≤64*‖approx b‖
  change ‖score z c ((b:ℝ)/K)-approx b‖≤T/64 at cert
  linarith only [large,changeScore,cert,near,read]

/-- Sufficient errors on individual coefficients and phases for the
coarse comparison. Sums of the rounded complex numbers can be exact,
for example when they are dyadic rationals. -/
theorem evaluation_error (z : ι→ℤ) (c b u : ι→ℂ) (x T : ℝ)
    (mass : ∑i,‖c i‖≤T) (terms : (Fintype.card ι:ℝ)≤T)
    (coef : ∀i, ‖c i-b i‖≤1/256) (unit : ∀i, ‖phase (z i) x-u i‖≤1/256) :
    ‖score z c x-∑i,b i*u i‖≤T/64 := by
  have one (i : ι) : ‖phase (z i) x‖=1:=by rw [phase,norm_circleMap_zero,abs_one]
  have point (i : ι) : ‖c i*phase (z i) x-b i*u i‖≤(‖c i‖+2)/256 := by
    have ub : ‖u i‖≤2:=by
      have q:=norm_sub_norm_le (u i) (phase (z i) x)
      rw [one,norm_sub_rev] at q
      linarith only [q,unit i]
    rw [show c i*phase (z i) x-b i*u i=c i*(phase (z i) x-u i)+(c i-b i)*u i by ring]
    apply (norm_add_le ..).trans
    simp only [norm_mul]
    have complexErr:=mul_le_mul (coef i) ub (norm_nonneg _) (by norm_num)
    nlinarith only [complexErr,mul_le_mul_of_nonneg_left (unit i) (norm_nonneg (c i))]
  have total : ∑i,(‖c i‖+2)/256≤T/64 := by
    rw [←sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
    have tp : 0≤T := (sum_nonneg (fun _ _=>norm_nonneg _)).trans mass
    linarith only [mass,terms,tp]
  rw [score,←sum_sub_distrib]
  exact ((norm_sum_le ..).trans (sum_le_sum (fun i _=>point i))).trans total

/-- Exact Parseval on the auxiliary grid. Its modulus need not be prime. -/
theorem energy {K : ℕ} [NeZero K] (z : ι→ℤ) (c : ι→ℂ)
    (inj : Function.Injective (fun i=>(z i:ZMod K))) :
    ∑m : ZMod K,‖score z c ((m.val:ℝ)/K)‖^2=(K:ℝ)*∑i,‖c i‖^2 := by
  classical
  let e (i : ι):ZMod K:=z i
  let g:=Function.extend e c (fun _=>0)
  have off (x : ZMod K) (nx : x∉univ.image e) : g x=0:=by
    apply Function.extend_apply'; rintro ⟨i,rfl⟩; exact nx (mem_image_of_mem _ (mem_univ i))
  have on (i : ι) : g (e i)=c i:=inj.extend_apply ..
  have sums {R : Type} [AddCommMonoid R] (f : ZMod K→R) (zero : ∀x,x∉univ.image e→f x=0) :
      ∑x,f x=∑i,f (e i) := by
    rw [←sum_subset (s₁:=univ.image e) (s₂:=univ) (subset_univ _) (fun x _ hx=>zero x hx),sum_image]
    intro i _ j _ eq; exact inj eq
  have fft (m : ZMod K) : score z c ((m.val:ℝ)/K)=ZMod.dft g m:=by
    rw [ZMod.dft_apply,sums (fun x=>ZMod.stdAddChar (-(x*m)) • g x) (fun x hx=>by simp [off x hx])]
    simp only [score,phase_grid,ZMod.natCast_zmod_val,smul_eq_mul,on,e]
    apply sum_congr rfl; intro i _
    rw [mul_comm (m:ZMod K),mul_comm (c _) _]
  simp_rw [fft]
  rw [JacobiPrefixFourierBudget.parseval,sums (fun x=>‖g x‖^2) (fun x hx=>by simp [off x hx])]
  simp only [on]

/-- Certified error T/64 allows the comparison to use the rational
threshold 5T/64. Every selected bin has true magnitude at least T/16. -/
noncomputable def kept (K : ℕ) [NeZero K] (T : ℝ) (approx : ℕ→ℂ) : Finset (ZMod K) :=
  univ.filter (fun m=>5*T≤64*‖approx m.val‖)

theorem kept_energy {K : ℕ} [NeZero K] (z : ι→ℤ) (c : ι→ℂ) (T : ℝ) (tp : 0≤T)
    (inj : Function.Injective (fun i=>(z i:ZMod K))) (approx : ℕ→ℂ)
    (cert : ∀m : ZMod K, ‖score z c ((m.val:ℝ)/K)-approx m.val‖≤T/64) :
    ((kept K T approx).card:ℝ)*T^2≤256*K*∑i,‖c i‖^2 := by
  let S:=kept K T approx
  let v (m : ZMod K):=score z c ((m.val:ℝ)/K)
  have each (m : ZMod K) (hm : m∈S) : T≤16*‖v m‖ := by
    have read:=norm_sub_norm_le (approx m.val) (v m)
    rw [norm_sub_rev] at read
    have yes : 5*T≤64*‖approx m.val‖:=(mem_filter.mp hm).2
    have acc : ‖v m-approx m.val‖≤T/64:=cert m
    linarith only [yes,read,acc]
  calc
    _ = ∑_m∈S,T^2 := by simp [S]
    _ ≤ ∑m∈S,(16*‖v m‖)^2 :=sum_le_sum (fun m hm=>pow_le_pow_left₀ tp (each m hm) 2)
    _ ≤ ∑m : ZMod K,(16*‖v m‖)^2 :=sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by simp only [mul_pow,←mul_sum,v,energy z c inj]; ring

/-- Each bucket can be listed from its public endpoints with at most
floor(d/K)+2 consecutive integer candidates. -/
noncomputable def interval (d K m : ℕ) := Icc (m*d/K) (m*d/K+d/K+1)

theorem bucket_interval {d K : ℕ} (dp : 0<d) (kp : 0<K) (x : ℕ) :
    x∈interval d K (bucket d K x) := by
  let b:=bucket d K x
  have lower : b*d≤K*x:=Nat.div_mul_le_self ..
  have upper : K*x<(b+1)*d:=(Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)
  have l1 : b*d<(b*d/K+1)*K:=(Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  have l2 : d<(d/K+1)*K:=(Nat.div_lt_iff_lt_mul kp).mp (Nat.lt_succ_self _)
  have out : K*x<K*(b*d/K+d/K+2):=by nlinarith only [upper,l1,l2]
  have h:=Nat.lt_of_mul_lt_mul_left out
  exact mem_Icc.mpr ⟨Nat.div_le_of_le_mul' lower,by change x≤b*d/K+d/K+1; omega⟩

theorem interval_card (d K m : ℕ) : (interval d K m).card=d/K+2 := by
  rw [interval,Nat.card_Icc]
  generalize m*d/K=u
  generalize d/K=v
  omega

end PrimeFactors.OddGridCoarseFourier
