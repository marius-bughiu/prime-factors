import PrimeFactors.CubicReciprocalSliceEndpoints
import PrimeFactors.LucasNeighborRateGap
import PrimeFactors.UniformLucasNormPopulation

/-! The exact square count has cross terms between different signed gcds.
Each such cross term is at most linear in the prime band. The population
mean is controlled by the previously counted second moments. -/
namespace PrimeFactors.CubicReciprocalSlicePopulation

open Finset CubicReciprocalSliceCount CubicReciprocalSliceCRT
open LucasNeighborConcentration UniformLucasNormCount MixedPrefixSample
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open private opposite from PrimeFactors.LucasNeighborConcentration
open private product_wide from PrimeFactors.UniformLucasNormPopulation
open scoped Classical

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

private theorem scale (a b : ℕ) :
    K (2*a+1) (2*b+1)=2+(cell a b false false-1)+(cell a b true false-1)+
      (cell a b false true-1)+(cell a b true true-1) := by
  have lane (i j : Bool) : ((2*(a+i.toNat)).gcd (2*(b+j.toNat))-1)/2=cell a b i j-1:=by
    rw [Nat.gcd_mul_left];unfold cell;omega
  have ff:=lane false false;have ft:=lane false true;have tf:=lane true false;have tt:=lane true true
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at ff ft tf tt
  unfold K
  simp only [Nat.add_sub_cancel]
  rw [show 2*a+1+1=2*(a+1) by omega,show 2*b+1+1=2*(b+1) by omega,ff,ft,tf,tt]

/-- Pointwise comparison to the sum of the four squared Lucas counts.
This bound uses distinct half-neighbors and a common upper endpoint H. -/
theorem square_bound {a b H : ℕ} (ap : 0<a) (lt : a<b) (hi : b+1≤H) :
    (K (2*a+1) (2*b+1))^2≤mass a b+36*H := by
  let t (i j : Bool):=cell a b i j-1
  have val (i j : Bool) : t i j≤H:=by
    have d:=Nat.gcd_le_left (b+j.toNat) (by omega : 0<a+i.toNat)
    have ii : i.toNat≤1:=by cases i <;> decide
    dsimp only [t,cell];omega
  have pr (i j : Bool) : t i j*t i (!j)≤H ∧ t i j*t (!i) j≤H ∧ t i j*t (!i) (!j)≤2*H:=by
    obtain ⟨r,c⟩:=products a b i j
    have alt:=opposite lt i j
    have ii : i.toNat≤1:=by cases i <;> decide
    have jj : j.toNat≤1:=by cases j <;> decide
    have row:=(Nat.le_of_dvd (by omega : 0<a+i.toNat) r).trans (by omega : a+i.toNat≤H)
    have col:=(Nat.le_of_dvd (by omega : 0<b+j.toNat) c).trans (by omega : b+j.toNat≤H)
    have up (i j k l : Bool) : t i j*t k l≤cell a b i j*cell a b k l :=
      Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
    exact ⟨(up ..).trans row,(up ..).trans col,(up ..).trans (alt.trans (by omega))⟩
  have a1:=pr false false;have b1:=pr false true;have c1:=pr true false
  simp only [Bool.not_true,Bool.not_false] at a1 b1 c1
  rw [scale]
  change (2+t false false+t true false+t false true+t true true)^2≤
    (t false false)^2+(t false true)^2+(t true false)^2+(t true true)^2+36*H
  nlinarith only [val false false,val true false,val false true,val true true,
    a1.1,a1.2.1,a1.2.2,b1.2.1,b1.2.2,c1.1,show 1≤H by omega]

/-- The probability for one uniform coefficient, conditional on this
product. The optional gate removes the two repeated-root choices locally. -/
noncomputable def rate (reg : Bool) (z : ℕ×ℕ) : ℚ :=
  ((if reg then K z.1 z.2-2 else K z.1 z.2:ℕ)^2:ℕ) /
    (((if reg then z.1-2 else z.1)*(if reg then z.2-2 else z.2):ℕ):ℚ)

theorem measured {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) (po : 2<p) (qo : 2<q) (reg : Bool) :
    rate reg (p,q)=((sample reg (p*q) (p*q)).card:ℚ)/(sample reg (p*q) 1).card := by
  rw [CubicReciprocalSliceCRT.count ne po qo,denominator ne po qo];rfl

private theorem at_pair (reg : Bool) {z : ℕ×ℕ} (hz : z∈eligible) :
    3*(X:ℚ)^2*rate reg z≤2*(∑s : Bool×Bool, (((common z.1 z.2 s-1)/2:ℕ):ℚ)^2)+72*X := by
  obtain ⟨pm,qm,lt⟩:=eligible_props hz
  obtain ⟨⟨pl,pu⟩,pp⟩:=mem_primes.mp pm
  obtain ⟨⟨ql,qu⟩,qp⟩:=mem_primes.mp qm
  have xp : 3<X:=by decide +kernel
  have od:=Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have oq:=Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  let a:=z.1/2;let b:=z.2/2
  have pa : 2*a+1=z.1:=by dsimp only [a];omega
  have qb : 2*b+1=z.2:=by dsimp only [b];omega
  have op : 0<a:=by dsimp only [a];omega
  have cmp : a<b:=by omega
  have hi : b+1≤X:=by omega
  have exactC:=LucasNeighborRateGap.counts 1 op cmp (pa ▸ pp) (qb ▸ qp) (by simp)
  have cd:=UniformLucasNormExact.exact_count 1 pp qp lt.ne (by omega) (by omega) (by simp)
  rw [pa,qb] at exactC
  have estimate:=square_bound op cmp hi
  rw [pa,qb,←exactC.1,cd] at estimate
  have wide:=product_wide hz
  have h1 : z.1-2+2=z.1:=by omega
  have h2 : z.2-2+2=z.2:=by omega
  have gate : (z.1-2)*(z.2-2)+2*z.1+2*z.2=z.1*z.2+4:=by
    nlinarith only [h1,h2,congrArg₂ Nat.mul h1 h2]
  have cap : 16*X≤X^2:=by decide +kernel
  let den:=(if reg then z.1-2 else z.1)*(if reg then z.2-2 else z.2)
  have lower : 3*X^2≤2*den:=by cases reg <;> simp only [den,Bool.false_eq_true,if_false,if_true] <;> omega
  have lq : 3*(X:ℚ)^2≤2*den:=by exact_mod_cast lower
  have bound : ((if reg then K z.1 z.2-2 else K z.1 z.2)^2:ℕ)≤
      (∑s : Bool×Bool, ((common z.1 z.2 s-1)/2)^2)+36*X :=
    (Nat.pow_le_pow_left (by cases reg <;> simp) 2).trans estimate
  have bq : (((if reg then K z.1 z.2-2 else K z.1 z.2:ℕ):ℚ))^2≤
      (∑s : Bool×Bool, (((common z.1 z.2 s-1)/2:ℕ):ℚ)^2)+36*(X:ℚ):=by exact_mod_cast bound
  let num:ℚ:=((if reg then K z.1 z.2-2 else K z.1 z.2:ℕ):ℚ)^2
  have dp : 0<(den:ℚ):=by exact_mod_cast (show 0<den by nlinarith only [lower,xp])
  have one : 3*(X:ℚ)^2*(num/den)≤2*num := by
    rw [←mul_div_assoc,div_le_iff₀ dp,mul_right_comm (2:ℚ)]
    exact mul_le_mul_of_nonneg_right lq (sq_nonneg _)
  have obs : rate reg z=num/den:=by simp only [rate,num,den,Nat.cast_pow]
  rw [obs];dsimp only [num] at one;linarith

theorem mean_lt (reg : Bool) : (∑z∈eligible,rate reg z)/eligible.card<1/(2:ℚ)^997 := by
  let g (z : ℕ×ℕ) (s : Bool×Bool) : ℚ:=(((common z.1 z.2 s-1)/2:ℕ):ℚ)^2
  have m (s : Bool×Bool) : (∑z∈eligible,g z s)≤(X:ℚ)^3:=by
    dsimp only [g];exact_mod_cast UniformLucasNormPopulation.sign_mass s
  have total : (∑z∈eligible,∑s : Bool×Bool,g z s)≤4*(X:ℚ)^3:=by
    rw [sum_comm]
    exact (sum_le_sum (fun s _=>m s)).trans_eq (by simp)
  have sum:=sum_le_sum (fun z hz=>at_pair reg hz)
  change (∑z∈eligible,3*(X:ℚ)^2*rate reg z)≤∑z∈eligible,(2*(∑s : Bool×Bool,g z s)+72*(X:ℚ)) at sum
  rw [←mul_sum,sum_add_distrib,←mul_sum] at sum
  simp only [sum_const,nsmul_eq_mul] at sum
  have pop : (X:ℚ)^2<21000000*(eligible.card:ℚ):=by
    exact_mod_cast (show X^2<21000000*eligible.card by
      rw [show X^2=2^2046 by decide +kernel];exact ChebyshevPrimeSample.eligible_count)
  have xp : 0<(X:ℚ):=by exact_mod_cast (by decide +kernel : 0<X)
  have ep : 0<(eligible.card:ℚ):=by nlinarith only [pop,sq_nonneg (X:ℚ)]
  have charge : 3*(X:ℚ)*(∑z∈eligible,rate reg z)<168000072*(eligible.card:ℚ):=by
    apply lt_of_mul_lt_mul_left (a:=(X:ℚ)) _ xp.le
    nlinarith only [sum,total,mul_lt_mul_of_pos_left pop xp]
  have num : (2:ℚ)^997*168000072≤3*(X:ℚ):=by exact_mod_cast (by decide +kernel : 2^997*168000072≤3*X)
  rw [div_lt_div_iff₀ ep (by positivity),one_mul]
  have nn : 0≤∑z∈eligible,rate reg z:=sum_nonneg fun _ _=>by unfold rate;positivity
  exact lt_of_mul_lt_mul_left (a:=(168000072:ℚ)) (by
    nlinarith only [charge,mul_le_mul_of_nonneg_right num nn]) (by positivity)

end PrimeFactors.CubicReciprocalSlicePopulation
