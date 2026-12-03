import PrimeFactors.CubicReciprocalRateCounts
import PrimeFactors.FactorSum

/-! A public square and its root residue identify the separated leading
pointwise regime for the two central cubic congruences. -/
namespace PrimeFactors.CubicReciprocalRateGap

open CubicCoefficientPopulation CubicFixedSpectra
open scoped Classical

set_option exponentiation.threshold 4096

/-- The nonnegative square root selects the positive-predecessor line. -/
def high (N : ℕ) : Prop :=
  let t:=(24*N+1).sqrt
  t^2=24*N+1 ∧ t%12=5

theorem square_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q) :
    high (p*q) ↔ ∃g : ℕ, p=2*g+1 ∧ q=3*g+1 := by
  constructor
  · intro test
    let h:=(24*(p*q)+1).sqrt
    obtain ⟨eq,res⟩:=test
    change h^2=24*(p*q)+1 at eq
    change h%12=5 at res
    let g:=h/12
    have hg : h=12*g+5:=by dsimp only [g];omega
    rw [hg] at eq
    have product : (2*g+1)*(3*g+1)=p*q:=by nlinarith only [eq]
    have gp : 0<g:=by
      by_contra! no
      have zero : g=0:=by omega
      rw [zero] at product
      have large:=Nat.mul_le_mul pp.two_le qp.two_le
      omega
    obtain ⟨E,F⟩:=ordered_semiprime_pair_unique pp qp lt.le (by omega) (by omega) product
    exact ⟨g,E.symm,F.symm⟩
  · rintro ⟨g,rfl,rfl⟩
    unfold high
    rw [show 24*((2*g+1)*(3*g+1))+1=(12*g+5)^2 by ring,Nat.sqrt_eq']
    exact ⟨rfl,by omega⟩

private theorem pool_range (b : Bool) {n : ℕ} (pos : 0<n) :
    (n-1)^2≤(if b then n^2-n+1 else n^2) ∧ (if b then n^2-n+1 else n^2)≤n^2 := by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have eq : (a+1)^2=a^2+2*a+1:=by ring
  cases b <;> simp only [if_true,if_false,Bool.false_eq_true,Nat.succ_sub_one,Nat.succ_eq_add_one,eq] <;> omega

private theorem normalization {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q) (b : Bool) :
    letI : Fact p.Prime:=⟨pp⟩
    ∃ D : ℕ, ((p-1)*(q-1))^2≤D ∧ D≤(p*q)^2 ∧ rate b (p,q)=((localRows p q b).card:ℚ)^2/D := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  let D:=(pool b p).card*(pool b q).card
  have E : rate b (p,q)=((localRows p q b).card:ℚ)^2/D:=by
    simp only [rate,dif_pos (show p.Prime ∧ q.Prime ∧ p≠q from ⟨pp,qp,lt.ne⟩),
      CubicReciprocalPopulation.counts,CubicCoefficientSampling.sample_card,D,Nat.cast_pow]
  refine ⟨D,?_,?_,E⟩ <;> dsimp only [D] <;> rw [pool_card,pool_card,mul_pow]
  · exact Nat.mul_le_mul (pool_range b pp.pos).1 (pool_range b qp.pos).1
  · exact Nat.mul_le_mul (pool_range b pp.pos).2 (pool_range b qp.pos).2

private theorem compare {p q t L : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q) (b : Bool) (tp : 0<t) :
    letI : Fact p.Prime:=⟨pp⟩
    let h:=(localRows p q b).card
    (L*(p*q)<t*h → ((L:ℚ)/t)^2<rate b (p,q)) ∧
    (t*h<L*((p-1)*(q-1)) → rate b (p,q)<((L:ℚ)/t)^2) := by
  letI : Fact p.Prime:=⟨pp⟩
  obtain ⟨D,lo,hi,E⟩:=normalization pp qp lt b
  let h:=(localRows p q b).card
  have pb:=pp.one_lt;have qb:=qp.one_lt
  have dp : 0<D:=lt_of_lt_of_le (by exact pow_pos (Nat.mul_pos (by omega) (by omega)) 2) lo
  have positive : 0<(D:ℚ):=by exact_mod_cast dp
  have tpos : 0<(t:ℚ):=by exact_mod_cast tp
  dsimp only
  rw [E]
  constructor
  · intro hit
    have num:=Nat.pow_lt_pow_left hit (by decide : 2≠0)
    rw [mul_pow L,mul_pow t] at num
    have scaled:=Nat.mul_le_mul_left (L^2) hi
    rw [div_pow,div_lt_div_iff₀ (sq_pos_of_pos tpos) positive]
    exact_mod_cast (show L^2*D<(localRows p q b).card^2*t^2 by
      rw [mul_comm _ (t^2)];exact scaled.trans_lt num)
  · intro hit
    have num:=Nat.pow_lt_pow_left hit (by decide : 2≠0)
    rw [mul_pow L,mul_pow t] at num
    have scaled:=Nat.mul_le_mul_left (L^2) lo
    rw [div_pow,div_lt_div_iff₀ positive (sq_pos_of_pos tpos)]
    exact_mod_cast (show (localRows p q b).card^2*t^2<L^2*D by
      rw [mul_comm _ (t^2)];exact num.trans_le scaled)

/-- Explicit errors in the native count, including both repeated-root choices.
For any fixed small c the leading rate is 1/(6c)² at c=(p−1)(q−1)/g². -/
private theorem bracket {p q h g c L : ℕ} (lp : 0<L) (large : 100000*L≤p) (lt : p<q) (width : q≤2*p)
    (gp : g≤p) (lo : g^2≤6*h+3*g) (hi : 6*h≤g^2+33*p) (cpos : 0<c) (small : c≤12) :
    let A:=(p-1)*(q-1)
    (c*g^2≤A → (6*c*L-1)*h<L*A) ∧ (c*g^2=A → L*(p*q)<(6*c*L+1)*h) := by
  let A:=(p-1)*(q-1)
  have pl : p-1+1=p:=by omega
  have ql : q-1+1=q:=by omega
  have size : 50000*L*p<A:=by
    have grow:=Nat.mul_le_mul (show 50001*L≤p-1 by omega) (show p-1≤q-1 by omega)
    have extra : L*50002≤L*p:=Nat.mul_le_mul_left L (by omega)
    dsimp only [A];nlinarith only [grow,extra,lp,pl,congrArg (·*(50001*L)) pl]
  have span : p*q≤A+3*p:=by
    have expand : (p-1+1)*(q-1+1)=p*q:=by rw [pl,ql]
    dsimp only [A];nlinarith only [expand,pl,ql,width]
  change (c*g^2≤A → _ < L*A) ∧ (c*g^2=A → _)
  constructor
  · intro base
    let t:=6*c*L-1
    have tc : t+1=6*c*L:=Nat.sub_add_cancel (show 0<6*c*L by positivity)
    have cap:=Nat.mul_le_mul_left (t*c) hi
    have fit:=Nat.mul_le_mul_left t base
    have co : t*c≤72*L*12:=Nat.mul_le_mul (by dsimp [t];exact (Nat.sub_le ..).trans (Nat.mul_le_mul_right L (by omega))) small
    have err:=Nat.mul_le_mul_right (33*p) co
    have slack:=congrArg (·*A) tc
    apply @Nat.lt_of_mul_lt_mul_left (6*c) (t*h) (L*A)
    nlinarith only [cap,fit,err,slack,size]
  · intro base
    let t:=6*c*L+1
    have tc : t=6*c*L+1:=rfl
    have paid:=Nat.mul_le_mul_left (t*c) lo
    have fit:=congrArg (t * ·) base
    have cap : t*c≤73*L*12:=Nat.mul_le_mul (by dsimp [t];have le:=Nat.mul_le_mul_right L (show 6*c≤72 by omega);omega) small
    have err:=Nat.mul_le_mul cap (Nat.mul_le_mul_left 3 gp)
    have extent:=Nat.mul_le_mul_left (6*c*L) span
    have extra:=Nat.mul_le_mul_right (18*L*p) small
    have slack:=congrArg (·*A) tc
    apply @Nat.lt_of_mul_lt_mul_left (6*c) (L*(p*q)) (t*h)
    nlinarith only [paid,fit,err,extent,extra,slack,size]

/-- At sufficiently large balanced primes, both coefficient sampling conventions
give the same separated bands for the first two predecessor ratios. -/
theorem precision {p q L : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lp : 0<L) (large : 100000*L≤p) (band : q-1<2*(p-1)) (b : Bool) :
    (if high (p*q) then ((L:ℚ)/(36*L+1))^2<rate b (p,q) ∧ rate b (p,q)<((L:ℚ)/(36*L-1))^2
      else rate b (p,q)<((L:ℚ)/(72*L-1))^2) ∧
    ((∃g : ℕ, p=3*g+1 ∧ q=4*g+1) → ((L:ℚ)/(72*L+1))^2<rate b (p,q)) := by
  letI : Fact p.Prime:=⟨pp⟩
  let g:=(p-1).gcd (q-1)
  let a:=(p-1)/g
  let d:=(q-1)/g
  have gpos : 0<g:=Nat.gcd_pos_of_pos_left _ (by omega)
  have gp : g≤p:=le_trans (Nat.le_of_dvd (by omega : 0<p-1) (Nat.gcd_dvd_left ..)) (by omega)
  have A : g*a=p-1:=Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have B : g*d=q-1:=Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have order : a<d:=by apply Nat.lt_of_mul_lt_mul_left (a:=g);omega
  have width : d<2*a:=by apply Nat.lt_of_mul_lt_mul_left (a:=g);nlinarith only [band,A,B]
  have next : 2≤a:=by omega
  have upper : q≤2*p:=by omega
  obtain ⟨low,up⟩:=CubicReciprocalRateCounts.bounds (p:=p) lt b
  change g^2≤_ at low
  change _≤g^2+3*p+12*q+6*g at up
  have cap : 6*(localRows p q b).card≤g^2+33*p:=by omega
  have br (c : ℕ) (cp : 0<c) (cs : c≤12):=bracket lp large lt upper gp low cap cp cs
  have product : (a*d)*g^2=(p-1)*(q-1):=by rw [←A,←B];ring
  have ppos:=pp.one_lt;have qpos:=qp.one_lt
  constructor
  · split
    · rename_i test
      obtain ⟨f,P,Q⟩:=(square_iff pp qp lt).mp test
      have gf : g=f:=by simp [g,P,Q,Nat.gcd_mul_right]
      have size : 6*g^2=(p-1)*(q-1):=by rw [gf,P,Q];simp;ring
      obtain ⟨u,l⟩:=br 6 (by decide) (by decide)
      have pos : 1≤36*L:=by omega
      have lowRate:=(compare pp qp lt b (t:=36*L+1) (by omega)).1 (l size)
      have upperRate:=(compare pp qp lt b (t:=36*L-1) (by omega)).2 (u size.le)
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_sub pos] using
        And.intro lowRate upperRate
    · rename_i miss
      have excl : ¬(a=2 ∧ d=3) := by
        rintro ⟨aa,dd⟩;rw [aa] at A;rw [dd] at B
        exact miss ((square_iff pp qp lt).mpr ⟨g,by omega,by omega⟩)
      have size:=Nat.mul_le_mul (show 3≤a by omega) (show 4≤d by omega)
      have base : 12*g^2≤(p-1)*(q-1):=by rw [←product];exact Nat.mul_le_mul_right _ size
      have hit:=(compare pp qp lt b (t:=72*L-1) (by omega)).2 ((br 12 (by decide) (by decide)).1 base)
      simpa only [Nat.cast_sub (show 1≤72*L by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hit
  · rintro ⟨f,P,Q⟩
    have gf : g=f:=by simp [g,P,Q,Nat.gcd_mul_right]
    have size : 12*g^2=(p-1)*(q-1):=by rw [gf,P,Q];simp;ring
    have hit:=(compare pp qp lt b (t:=72*L+1) (by omega)).1 ((br 12 (by decide) (by decide)).2 size)
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hit

/-- At sufficiently large balanced primes, both coefficient sampling conventions
give the same separated bands for the first two predecessor ratios. -/
theorem pointwise {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (large : 100000≤p) (band : q-1<2*(p-1)) (b : Bool) :
    (if high (p*q) then 1/(37:ℚ)^2<rate b (p,q) ∧ rate b (p,q)<1/(35:ℚ)^2
      else rate b (p,q)<1/(71:ℚ)^2) ∧
    ((∃g : ℕ, p=3*g+1 ∧ q=4*g+1) → 1/(73:ℚ)^2<rate b (p,q)) := by
  convert precision pp qp lt (by decide : 0<1) (by simpa using large) band b using 1 <;> norm_num

/-- The factor 2^1006 fits the error budget even at the lower 1024-bit endpoint. -/
theorem full_width_precision {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (b : Bool) :
    let L:=(2:ℚ)^1006
    (if high (p*q) then (L/(36*L+1))^2<rate b (p,q) ∧ rate b (p,q)<(L/(36*L-1))^2
      else rate b (p,q)<(L/(72*L-1))^2) ∧
    ((∃g : ℕ, p=3*g+1 ∧ q=4*g+1) → (L/(72*L+1))^2<rate b (p,q)) := by
  have ne : 2^1023≠p:=fun e=>(Nat.Prime.not_prime_pow (by decide : 2≤1023)) (e ▸ pp)
  have twice : 2^1024=2*2^1023:=by decide +kernel
  have result:=precision pp qp lt (show 0<(2:ℕ)^1006 by positivity)
    ((by decide +kernel : 100000*2^1006≤2^1023).trans lo) (by omega) b
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using result

/-- All full-width balanced inputs meet the finite size requirements. -/
theorem full_width {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (b : Bool) :
    (if high (p*q) then 1/(37:ℚ)^2<rate b (p,q) ∧ rate b (p,q)<1/(35:ℚ)^2
      else rate b (p,q)<1/(71:ℚ)^2) ∧
    ((∃g : ℕ, p=3*g+1 ∧ q=4*g+1) → 1/(73:ℚ)^2<rate b (p,q)) := by
  have ne : 2^1023≠p:=fun e=>(Nat.Prime.not_prime_pow (by decide : 2≤1023)) (e ▸ pp)
  have twice : 2^1024=2*2^1023:=by decide +kernel
  apply pointwise pp qp lt ((by decide +kernel : 100000≤2^1023).trans lo) (by omega)

end PrimeFactors.CubicReciprocalRateGap
