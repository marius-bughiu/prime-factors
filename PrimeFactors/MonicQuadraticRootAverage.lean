import PrimeFactors.MonicQuadraticRootCount
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Complex.ExponentialBounds

/-! # Averaging an arbitrary choice of monic quadratic at each modulus

After fixing the gcd t of the complementary divisors, the reduced
ordered divisor pairs lie below the hyperbola xy ≤ U/t². -/
namespace PrimeFactors.MonicQuadraticRootAverage

open Finset MonicQuadraticRootCount

private noncomputable def pairs (U : ℕ) := (Icc 1 U).sigma Nat.divisors
private def weight (z : Σ _ : ℕ, ℕ) := z.2.gcd (z.1/z.2)
private noncomputable def box (U M : ℕ) := (Icc 1 U).biUnion fun a=>{a} ×ˢ Icc 1 (M/a)

private theorem hyperbola (U M : ℕ) :
    ((box U M).card:ℝ)≤(M:ℝ)*(harmonic U:ℝ) := by
  have H : (box U M).card ≤ ∑ a∈Icc 1 U,M/a := by
    refine card_biUnion_le.trans (sum_le_sum (fun a _=>?_))
    simp [card_product,Nat.card_Icc]
  have H' : ((box U M).card:ℝ)≤∑ a∈Icc 1 U,((M/a:ℕ):ℝ):=by exact_mod_cast H
  apply H'.trans
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  apply sum_le_sum; intro a _
  simpa only [Rat.cast_inv,Rat.cast_natCast,←div_eq_mul_inv] using (Nat.cast_div_le (α:=ℝ) (m:=M) (n:=a))

private def reduced (t : ℕ) (z : Σ _ : ℕ, ℕ) : ℕ×ℕ := (z.2/t,(z.1/z.2)/t)

private theorem coords {U t : ℕ} {z : Σ _ : ℕ, ℕ} (h : z∈pairs U) (same : weight z=t) :
    let w:=reduced t z
    0<t ∧ 0<w.1 ∧ 0<w.2 ∧ z.2=t*w.1 ∧ z.1=t^2*(w.1*w.2) ∧ z.1≤U := by
  obtain ⟨hb,hd⟩:=mem_sigma.mp h
  have pos:=Nat.pos_of_mem_divisors hd
  have kd:=(Nat.mem_divisors.mp hd).1
  have td1 : t∣z.2:=same ▸ Nat.gcd_dvd_left ..
  have td2 : t∣z.1/z.2:=same ▸ Nat.gcd_dvd_right ..
  have k1:= Nat.mul_div_cancel' td1
  have k2:= Nat.mul_div_cancel' td2
  have prod:= Nat.mul_div_cancel' kd
  have tp : 0<t:=same ▸ Nat.gcd_pos_of_pos_left _ pos
  have mul : z.1=t^2*((z.2/t)*((z.1/z.2)/t)) := by
    calc z.1=z.2*(z.1/z.2):=prod.symm
         _ = (t*(z.2/t))*(t*((z.1/z.2)/t)):=congrArg₂ (·*·) k1.symm k2.symm
         _ = _ := by ring
  have posM := (mem_Icc.mp hb).1
  have posA : 0<z.2/t:=by
    apply Nat.pos_of_ne_zero; intro hz
    exact pos.ne' (by simpa only [hz,Nat.mul_zero] using k1.symm)
  have posB : 0<(z.1/z.2)/t:=by
    apply Nat.pos_of_ne_zero; intro hz
    exact Nat.ne_of_gt posM (by simpa only [hz,Nat.mul_zero] using mul)
  exact ⟨tp,posA,posB,k1.symm,mul,(mem_Icc.mp hb).2⟩

private theorem boxes {U t : ℕ} :
    ((pairs U).filter fun z=>weight z=t).card≤(box U (U/t^2)).card := by
  apply card_le_card_of_injOn (s:=(pairs U).filter fun z=>weight z=t) (t:=box U (U/t^2)) (reduced t)
  · intro z hz
    obtain ⟨tp,ap,bp,_,prod,hi⟩:=coords (mem_filter.mp hz).1 (mem_filter.mp hz).2
    have pt:=(Nat.le_div_iff_mul_le (pow_pos tp 2)).mpr
      (show (reduced t z).1*(reduced t z).2*t^2≤U by rwa [Nat.mul_comm _ (t^2),←prod])
    have ax : (reduced t z).1≤U :=
      ((Nat.le_mul_of_pos_right _ bp).trans pt).trans (Nat.div_le_self ..)
    apply mem_biUnion.mpr
    exact ⟨_,mem_Icc.mpr ⟨ap,ax⟩,mem_product.mpr ⟨mem_singleton_self _,mem_Icc.mpr
      ⟨bp,(Nat.le_div_iff_mul_le ap).mpr ((Nat.mul_comm ..).trans_le pt)⟩⟩⟩
  · intro z hz w hw eq
    obtain ⟨_,_,_,z2,z1,_⟩:=coords (mem_filter.mp hz).1 (mem_filter.mp hz).2
    obtain ⟨_,_,_,w2,w1,_⟩:=coords (mem_filter.mp hw).1 (mem_filter.mp hw).2
    have e1 : z.1=w.1:=by rw [z1,w1,eq]
    have e2 : z.2=w.2:=by rw [z2,w2,eq]
    exact Sigma.ext e1 (heq_of_eq e2)

private theorem histogram (U : ℕ) :
    (∑ z∈pairs U,weight z)≤∑ t∈Icc 1 U.sqrt,t*(box U (U/t^2)).card := by
  have maps : Set.MapsTo weight (pairs U : Finset _) (Icc 1 U.sqrt) := by
    intro z hz
    obtain ⟨tp,ap,bp,_,prod,hi⟩:=coords hz (Eq.refl (weight z))
    exact mem_Icc.mpr ⟨tp,Nat.le_sqrt'.mpr ((Nat.le_mul_of_pos_right _ (Nat.mul_pos ap bp)).trans
      (prod ▸ hi))⟩
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_le_sum; intro t ht
  calc _ = ((pairs U).filter fun z=>weight z=t).card*t := by
         apply (sum_congr rfl fun z hz=>(mem_filter.mp hz).2).trans
         simp
       _ ≤ _ := by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_right _ boxes

/-- All moduli 1,…,U, arbitrary signed coefficient choices b(d),c(d).
The normalized mean is at most H_U H_{floor(sqrt U)}. -/
theorem total (U : ℕ) (b c : ℕ→ℤ) :
    (∑ d∈Icc 1 U,((roots d (b d) (c d)).card:ℝ))≤
      (U:ℝ)*(harmonic U:ℝ)*(harmonic U.sqrt:ℝ) := by
  have raw : (∑ d∈Icc 1 U,(roots d (b d) (c d)).card)≤∑ z∈pairs U,weight z := by
    rw [pairs,sum_sigma]; exact sum_le_sum fun d hd=>divisor_sum (mem_Icc.mp hd).1 _ _
  have costs : (∑ d∈Icc 1 U,((roots d (b d) (c d)).card:ℝ))≤
      ∑ t∈Icc 1 U.sqrt,(t:ℝ)*(box U (U/t^2)).card := by exact_mod_cast raw.trans (histogram U)
  apply costs.trans
  rw [harmonic_eq_sum_Icc (n:=U.sqrt),Rat.cast_sum,mul_sum]
  apply sum_le_sum; intro t ht
  have tp : 0<(t:ℝ):=by exact_mod_cast (mem_Icc.mp ht).1
  have div:=Nat.cast_div_le (α:=ℝ) (m:=U) (n:=t^2)
  rw [Nat.cast_pow] at div
  have hpos : (0:ℝ)≤harmonic U:=by rw [harmonic,Rat.cast_sum]; positivity
  have bound:= (hyperbola U (U/t^2)).trans (mul_le_mul_of_nonneg_right div hpos)
  simp only [Rat.cast_inv,Rat.cast_natCast]
  exact (mul_le_mul_of_nonneg_left bound tp.le).trans_eq (by field_simp; ring)

private noncomputable def term (X : ℕ) (b c : ℕ→ℤ) (d : ℕ) : ℝ :=
  ((X/d:ℕ):ℝ)^2*(roots d (b d) (c d)).card

private theorem finite_weights (n : ℕ) :
    (∑ i∈range n,((i:ℝ)+1)^2/2^i)+2*((n:ℝ)^2+4*n+6)/2^n=12 := by
  induction n with
  | zero=>norm_num
  | succ n ih=>
    rw [sum_range_succ,pow_succ,Nat.cast_succ]
    calc _ = (∑ i∈range n,((i:ℝ)+1)^2/2^i)+2*((n:ℝ)^2+4*n+6)/2^n := by ring
         _ = _ := ih

private theorem block (X T i : ℕ) (tp : 0<T) (b c : ℕ→ℤ) :
    (∑ d∈Ioc (2^i*T) (2^(i+1)*T), term X b c d)≤
    (2*(X:ℝ)^2/T*(1+Real.log (2*T))^2)*(((i:ℝ)+1)^2/2^i) := by
  let A:=2^i*T
  let B:=2^(i+1)*T
  let L:=1+Real.log (2*(T:ℝ))
  have apos : 0<A:=Nat.mul_pos (by positivity) tp
  have bpos : 0<B:=Nat.mul_pos (by positivity) tp
  have al : 0<(A:ℝ):=by exact_mod_cast apos
  have tr : 1≤(T:ℝ):=by exact_mod_cast tp
  have L1 : 1≤L:=by dsimp [L]; linarith only [Real.log_nonneg (by linarith only [tr] : 1≤2*(T:ℝ))]
  have cost : (∑ d∈Ioc A B,term X b c d)≤((X:ℝ)/A)^2*(∑ d∈Icc 1 B,((roots d (b d) (c d)).card:ℝ)) := by
    have sub : Ioc A B⊆Icc 1 B:=by intro d hd; have := mem_Ioc.mp hd; exact mem_Icc.mpr ⟨by omega,this.2⟩
    rw [mul_sum]
    refine (sum_le_sum (s:=Ioc A B) (fun d hd=>?_)).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity))
    have den : (A:ℝ)≤d:=by exact_mod_cast (mem_Ioc.mp hd).1.le
    have dv:=(Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d)).trans (div_le_div_of_nonneg_left (by positivity) al den)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) dv 2) (by positivity)
  have HB : (harmonic B:ℝ)≤((i:ℝ)+1)*L := by
    have e : (B:ℝ)=2^i*(2*(T:ℝ)):=by dsimp [B]; push_cast; rw [pow_succ]; ring
    have logB:=harmonic_le_one_add_log B
    rw [e,Real.log_mul (by positivity) (by positivity),Real.log_pow] at logB
    have hlog : Real.log 2≤L:=Real.log_two_lt_d9.le.trans ((by norm_num : (0.6931471808:ℝ)≤1).trans L1)
    have h:=mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ i by positivity)
    dsimp [L] at h ⊢
    linarith only [logB,h]
  have HS : (harmonic B.sqrt:ℝ)≤(harmonic B:ℝ) := by
    exact_mod_cast (show harmonic B.sqrt≤harmonic B by
      unfold harmonic
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sqrt_le_self B)); intros; positivity)
  have posH (n : ℕ) : 0≤(harmonic n:ℝ):=by rw [harmonic,Rat.cast_sum]; positivity
  have both := mul_le_mul HB (HS.trans HB) (posH _) ((posH _).trans HB)
  have h := cost.trans (mul_le_mul_of_nonneg_left (total B b c) (sq_nonneg _))
  calc _ ≤ ((X:ℝ)/A)^2*(B:ℝ)*(((i:ℝ)+1)*L)^2 := by
         apply h.trans
         rw [mul_assoc (B:ℝ),← mul_assoc, sq (((i:ℝ)+1)*L)]
         exact mul_le_mul_of_nonneg_left both (by positivity)
       _ = _ := by
         dsimp [A,B,L]; simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
         field_simp; ring

/-- Uniform floor-square tail above T. Each modulus may have different
signed coefficients. There is no dependence on the upper endpoint U. -/
theorem weighted_tail (X T U : ℕ) (tp : 0<T) (b c : ℕ→ℤ) :
    (∑ d∈Ioc T U,((X/d:ℕ):ℝ)^2*(roots d (b d) (c d)).card)≤
      24*(X:ℝ)^2/T*(1+Real.log (2*T))^2 := by
  let C:=2*(X:ℝ)^2/T*(1+Real.log (2*T))^2
  have whole (j : ℕ) : (∑ d∈Ioc T (2^j*T),term X b c d)≤
      C*(∑ i∈range j,((i:ℝ)+1)^2/2^i) := by
    induction j with
    | zero=>simp
    | succ j ih=>
      have ab : T≤2^j*T:=Nat.le_mul_of_pos_left _ (by positivity)
      have bc : 2^j*T≤2^(j+1)*T:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      rw [←Ioc_union_Ioc_eq_Ioc ab bc,sum_union (by
        apply disjoint_left.mpr; intro d h1 h2
        exact (not_le_of_gt (mem_Ioc.mp h2).1) (mem_Ioc.mp h1).2),sum_range_succ,mul_add]
      exact add_le_add ih (block X T j tp b c)
  have top : U≤2^U*T:=(Nat.lt_two_pow_self.le).trans (Nat.le_mul_of_pos_right _ tp)
  have covered : Ioc T U⊆Ioc T (2^U*T):=fun d hd=>mem_Ioc.mpr ⟨(mem_Ioc.mp hd).1,(mem_Ioc.mp hd).2.trans top⟩
  have h:= (sum_le_sum_of_subset_of_nonneg (f:=term X b c) covered (by intros; unfold term; positivity)).trans (whole U)
  have remain : 0≤2*((U:ℝ)^2+4*U+6)/2^U:=by positivity
  have limit : (∑ i∈range U,((i:ℝ)+1)^2/2^i)≤12:=by linarith only [finite_weights U,remain]
  exact h.trans ((mul_le_mul_of_nonneg_left limit (show 0≤C by dsimp [C]; positivity)).trans_eq (by dsimp [C]; ring))

private theorem log_dyadic (k : ℕ) : Real.log ((2:ℝ)^k)≤k := by
  rw [Real.log_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (Real.log_two_lt_d9.le.trans (by norm_num : (0.6931471808:ℝ)≤1)) (show (0:ℝ)≤k by positivity)

/-- Entire prefix through 2^k, with integer arithmetic on both sides. -/
theorem head_nat (b c : ℕ→ℤ) (k : ℕ) :
    (∑ d∈Icc 1 (2^k),(roots d (b d) (c d)).card)≤(k+1)^2*2^k := by
  let T:=2^k
  have H := harmonic_le_one_add_log T
  have tr : (T:ℝ)=(2:ℝ)^k:=by simp only [T,Nat.cast_pow,Nat.cast_ofNat]
  rw [tr] at H
  have hb : (harmonic T:ℝ)≤(k:ℝ)+1:=by linarith only [H,log_dyadic k]
  have hs : (harmonic T.sqrt:ℝ)≤harmonic T:=by
    exact_mod_cast (show harmonic T.sqrt≤harmonic T by
      unfold harmonic; apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sqrt_le_self T)); intros; positivity)
  have nonneg : 0≤(harmonic T.sqrt:ℝ):=by rw [harmonic,Rat.cast_sum]; positivity
  have h:=mul_le_mul hb (hs.trans hb) nonneg (by positivity)
  have bound : (∑ d∈Icc 1 T,((roots d (b d) (c d)).card:ℝ))≤((k:ℝ)+1)^2*(T:ℝ) := by
    refine (total T b c).trans ?_; rw [mul_assoc,mul_comm _ (T:ℝ),sq]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact_mod_cast bound

/-- Shifted integer-weight tail on the range shape used by the partner
count. The cutoff is T=2^k. -/
theorem tail_nat (b c : ℕ→ℤ) (k U : ℕ) :
    2^k*(∑ i∈range U,(roots (2^k+i+1) (b (2^k+i+1)) (c (2^k+i+1))).card*
      (U/(2^k+i+1))^2)≤24*(k+2)^2*U^2 := by
  let T:=2^k
  have tp : 0<T:=by unfold T; positivity
  have tr : (T:ℝ)=(2:ℝ)^k:=by simp only [T,Nat.cast_pow,Nat.cast_ofNat]
  have logcap : 1+Real.log (2*(T:ℝ))≤(k:ℝ)+2 := by
    rw [tr,mul_comm (2:ℝ),←pow_succ]
    have h:=log_dyadic (k+1)
    rw [Nat.cast_add_one] at h; linarith
  have logpos : 0≤1+Real.log (2*(T:ℝ)):=by
    have low : 1≤(T:ℝ):=by exact_mod_cast tp
    linarith only [Real.log_nonneg (by linarith only [low] : 1≤2*(T:ℝ))]
  have power:=pow_le_pow_left₀ logpos logcap 2
  have bound:= (weighted_tail U T (T+U) tp b c).trans
    (mul_le_mul_of_nonneg_left power (by positivity))
  have eq : Ioc T (T+U)=Ico (T+1) (T+1+U):=by ext d; simp only [mem_Ioc,mem_Ico]; omega
  rw [eq,sum_Ico_eq_sum_range] at bound
  simp only [Nat.add_sub_cancel_left] at bound
  have s : (∑ i∈range U,((roots (T+i+1) (b (T+i+1)) (c (T+i+1))).card:ℝ)*
        ((U/(T+i+1):ℕ):ℝ)^2)≤24*(U:ℝ)^2/T*((k:ℝ)+2)^2 := by
    convert bound using 1
    apply sum_congr rfl; intro i _; rw [show T+1+i=T+i+1 by omega,mul_comm]
  have tpos : (0:ℝ)<T:=by exact_mod_cast tp
  have h:=mul_le_mul_of_nonneg_left s tpos.le
  have eqR : (T:ℝ)*(24*(U:ℝ)^2/T*((k:ℝ)+2)^2)=24*((k:ℝ)+2)^2*U^2:=by field_simp; ring
  rw [eqR] at h
  exact_mod_cast h

end PrimeFactors.MonicQuadraticRootAverage
