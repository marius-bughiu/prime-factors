import PrimeFactors.CubicPowerCollisionCRT
import PrimeFactors.CubicCyclotomicPartners

/-! Uniform distinct-pair collision probabilities, conditional on each product,
followed by a uniformly weighted average over eligible prime pairs. -/
namespace PrimeFactors.CubicPowerCollisionPopulation

open Finset CubicPowerCollision CubicPowerCollisionCRT CubicPowerPermutation CubicIrreducibleFamily
open MixedPrefixSample CubicCyclotomicPartners
open scoped Classical
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_sample from PrimeFactors.MixedPrefixSample
open private mem_primes from PrimeFactors.MixedPrefixSample
open private two_factor from PrimeFactors.CubicPowerPermutationCriterion
open private bad from PrimeFactors.CubicCyclotomicPartners

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

/-- Count of two ordered unequal inputs which return the same output at the product. -/
noncomputable def hits (n : ℕ) : ℕ :=
  if nz : n=0 then 0 else
    letI : NeZero n:=⟨nz⟩
    (different (coefficientMap (n:=n) n)).card

noncomputable def rate (n : ℕ) : ℚ := (hits n : ℚ)/(n^2*(n^2-1) : ℕ)

private theorem hits_eq (n : ℕ) [NeZero n] : hits n=(different (coefficientMap (n:=n) n)).card := by
  simp only [hits,dif_neg (NeZero.ne n)]

private theorem coprime_on_two {p q : ℕ} [Fact p.Prime] (qp : q.Prime) (large : 3<q) (qm : q∣M p) :
    q.Coprime (p^2-1) := by
  apply qp.coprime_iff_not_dvd.mpr
  rw [two_factor,qp.dvd_mul]
  have pp:=(Fact.out : p.Prime).pos
  have P : p=(p-1)+1:=by omega
  rintro (minus|plus)
  · have eq : M p=(p-1)*(p+2)+3:=by
      obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne'
      rw [eq];simp only [M,Nat.succ_sub_one,Nat.succ_eq_add_one];ring
    exact (by have dv : q∣3:= (Nat.dvd_add_right (dvd_mul_of_dvd_left minus _)).mp (eq ▸ qm)
              have := Nat.le_of_dvd (by decide : 0<3) dv
              omega)
  · have eq : M p=p*(p+1)+1:=by unfold M;ring
    exact qp.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right plus _)).mp (eq ▸ qm))

private theorem exception_cap {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    (largeP : 3≤p) (large : 3<q) (qm : q∣M p) (inj : Function.Injective (powerRow (p:=q) p)) :
    2*hits (p*q) ≤ (p*q)^2*(q-1) := by
  have bound:=Nat.mul_le_mul_right (q^2) (local_half largeP Fact.out large qm (coprime_on_two Fact.out large qm))
  have eq:=crt_count co
  rw [inj_zero _ inj,zero_add,add_mul,mul_pow] at eq
  have shape := Nat.add_right_cancel eq
  rw [hits_eq,shape,mul_pow]
  convert bound using 1 <;> ring

private theorem scale {p q X C : ℕ} (xp : 0<X) (px : X≤p) (qx : X≤q) (full : 2*X^2≤p*q)
    (h : C≤(p*q)^2*(q-1)) : 2*X^3*C≤(p*q)^2*((p*q)^2-1) := by
  have b : 2*X^3≤(p*q)*p := by
    have := Nat.mul_le_mul full px
    nlinarith only [this]
  have bound:=Nat.mul_le_mul_right (q-1) b
  have reach : (p*q)*p*(q-1)≤(p*q)^2-1:=by
    obtain ⟨k,eq⟩:=Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    rw [eq]
    simp only [Nat.succ_sub_one]
    have pos : 0<p := by omega
    have diff : (p*(k+1))^2 = (p*(k+1))*p*k + (p*(k+1))*p := by ring
    have pp : 0<(p*(k+1))*p := by positivity
    change (p*(k+1))*p*k ≤ (p*(k+1))^2-1
    omega
  have scaled := Nat.mul_le_mul_left ((p*q)^2) (bound.trans reach)
  exact (Nat.mul_le_mul_left (2*X^3) h).trans (by simpa only [Nat.mul_left_comm] using scaled)

private theorem actual {p q : ℕ} (ok : (p,q)∈eligible) :
    4*X^3*hits (p*q)≤(p*q)^2*((p*q)^2-1) ∧ ((p,q)∉exceptional → hits (p*q)=0) := by
  obtain ⟨hp,hq,ord⟩:=eligible_props ok
  obtain ⟨⟨pl,pu⟩,pp⟩:=mem_primes.mp hp
  obtain ⟨⟨ql,qu⟩,qp⟩:=mem_primes.mp hq
  change X≤p at pl; change p<2*X at pu; change X≤q at ql; change q<2*X at qu
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  change p<q at ord
  have co:=(Nat.coprime_primes pp qp).mpr ord.ne
  have x5 : 5<X:=by decide +kernel
  have evenX : X%2=0:=by decide +kernel
  have po:=pp.eq_two_or_odd
  have pl' : X<p := by
    by_contra! h
    have eq : p=X:=by omega
    rw [eq] at po
    omega
  have gap : q+1<2*p:=by omega
  have ok' : (p,q)∈sample (fun _=>True):= by simpa only [eligible] using ok
  have ordMem : (p,q)∈ordered (fun _=>True) := (mem_sample.mp ok').1
  have full : 2*X^2≤p*q:=(mem_ordered.mp ordMem).2.2.2.1
  have crit:=balanced (by omega : 2<p) ord gap
  have exclusive:=CubicCyclotomicPartners.exclusive co (by omega) ord.le (by omega)
  have both : (p,q)∈exceptional ↔ p∣M q ∨ q∣M p := by
    change (p,q)∈bad eligible ↔ _
    simp only [bad,mem_filter,ok,true_and]
  by_cases left : q∣M p
  · have right : ¬p∣M q:=fun h=>exclusive ⟨h,left⟩
    refine ⟨?_,fun no=>False.elim (no (both.mpr (.inr left)))⟩
    calc _ = 2*X^3*(2*hits (p*q)):=by ring
         _ ≤ _:=scale (by omega) pl ql full (exception_cap co (by omega) (by omega) left (crit.2.mpr right).1)

  · by_cases right : p∣M q
    · have h:=exception_cap co.symm (by omega) (by omega) right (crit.1.mpr left).1
      have b:=scale (by omega : 0<X) ql pl (Nat.mul_comm p q ▸ full) h
      rw [Nat.mul_comm q p] at b
      exact ⟨by convert b using 1;ring,fun no=>False.elim (no (both.mpr (.inl right)))⟩
    · have z:=inj_zero _ ((product_bijective ord.ne).mpr ⟨crit.1.mpr left,crit.2.mpr right⟩).1
      rw [←hits_eq] at z
      simp only [z,Nat.mul_zero,Nat.zero_le,implies_true,and_self]

/-- Every eligible product, even one selected to be exceptional. -/
theorem pointwise {p q : ℕ} (ok : (p,q)∈eligible) : 4*(X:ℚ)^3*rate (p*q)≤1 := by
  have b:= (actual ok).1
  obtain ⟨hp,hq,_⟩:=eligible_props ok
  have P:=(prime_props hp).2.2.one_lt
  have Q:=(prime_props hq).2.2.one_lt
  have N : 2≤p*q:= (Nat.le_mul_of_pos_right p (by omega)).trans' P
  have N2 : 2≤(p*q)^2:=by nlinarith
  have posD : 0<(p*q)^2-1:=by omega
  have den : (0:ℚ)<((p*q)^2*((p*q)^2-1):ℕ) := by exact_mod_cast Nat.mul_pos (by omega : 0<(p*q)^2) posD
  rw [rate,←mul_div_assoc,div_le_iff₀ den,one_mul]
  exact_mod_cast b

noncomputable def mean : ℚ := (∑ z∈eligible,rate (z.1*z.2))/eligible.card

/-- Uniformly sample a product, then uniformly sample a distinct ordered input pair for it. -/
theorem population : mean < 1/(2:ℚ)^4077 := by
  have bound:=sum_le_sum (s:=eligible) (fun z hz => show 4*(X:ℚ)^3*rate (z.1*z.2)≤
    (if z∈exceptional then (1:ℚ) else 0) by
      by_cases yes : z∈exceptional
      · rw [if_pos yes];exact pointwise hz
      · rw [if_neg yes, rate, (actual hz).2 yes];simp)
  have sub : exceptional⊆eligible:=filter_subset _ _
  rw [←mul_sum,sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul,mul_one] at bound
  have rare := CubicCyclotomicPartners.rare
  have pos : 0<(eligible.card:ℚ):=by exact_mod_cast (show 0<eligible.card by omega)
  have rareQ : (2:ℚ)^1006*(exceptional.card:ℚ)<eligible.card:=by exact_mod_cast rare
  have pay := mul_le_mul_of_nonneg_left bound (show 0≤(2:ℚ)^1006 by positivity)
  have eq : (2:ℚ)^1006*(4*(X:ℚ)^3)=(2:ℚ)^4077:=by exact_mod_cast (show 2^1006*(4*X^3)=2^4077 by decide +kernel)
  rw [←mul_assoc,eq] at pay
  rw [mean,div_lt_div_iff₀ pos (by positivity),one_mul,mul_comm]
  exact pay.trans_lt rareQ

end PrimeFactors.CubicPowerCollisionPopulation
