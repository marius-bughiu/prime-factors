import PrimeFactors.CubicPowerRamificationProduct
import PrimeFactors.CubicCyclotomicPartners

/-! A uniformly selected eligible product, followed by one uniformly
selected input on its full or initially regular coefficient plane. -/
namespace PrimeFactors.CubicPowerRamification

open Finset CubicIrreducibleFamily CubicPowerPermutation CubicCyclotomicPartners MixedPrefixSample
open scoped Classical
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open private bad from PrimeFactors.CubicCyclotomicPartners

set_option exponentiation.threshold 8192
attribute [local irreducible] eligible primes

noncomputable def rate (conditioned : Bool) (n : ℕ) : ℚ :=
  if nz : n=0 then 0 else
    letI : NeZero n:=⟨nz⟩
    ((observed n).card:ℚ)/(if conditioned then (accepted n).card else n^2 : ℕ)

private theorem local_coprime {p q : ℕ} [Fact p.Prime] (qp : q.Prime) (large : 3<q) (qm : q∣M p) :
    q.Coprime (p^2-1) := by
  apply qp.coprime_iff_not_dvd.mpr
  intro no
  have div:=Nat.dvd_gcd no qm
  change q∣(p^2-1).gcd (p^2+p+1) at div
  rw [CubicRootOrderSharpness.branch_gcd (Fact.out : p.Prime).two_le] at div
  split at div
  · have :=Nat.le_of_dvd (by decide : 0<3) div;omega
  · exact qp.not_dvd_one div

private theorem fixed_product (b : Bool) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (co : p.Coprime q) (large : 3<q) (qm : q∣M p) (good : Function.Bijective (powerRow (p:=q) p))
    (band : q<2*p) (pl : X≤p) : (X:ℚ)*rate b (p*q)≤2 := by
  have small := exceptional_rate co large qm (local_coprime Fact.out large qm) good band
  have pos : 0<(accepted (p*q)).card:=by omega
  have total : (accepted (p*q)).card≤(p*q)^2:=by
    simpa only [Fintype.card_prod,ZMod.card,sq] using card_le_univ (accepted (p*q))
  have dn : (accepted (p*q)).card≤(if b then (accepted (p*q)).card else (p*q)^2) := by split <;> omega
  have den : (0:ℚ)<((if b then (accepted (p*q)).card else (p*q)^2 : ℕ):ℚ):=by exact_mod_cast pos.trans_le dn
  rw [rate,dif_neg (NeZero.ne _),←mul_div_assoc,div_le_iff₀ den]
  exact_mod_cast (Nat.mul_le_mul_right (observed (p*q)).card pl).trans
    (small.le.trans (Nat.mul_le_mul_left 2 dn))

/-- The factor 2/X bounds the chance even on a product selected to have
a cyclotomic exception. Outside the exceptional set the chance is zero. -/
theorem pointwise (b : Bool) {p q : ℕ} (ok : (p,q)∈eligible) :
    (X:ℚ)*rate b (p*q)≤ (if (p,q)∈exceptional then 2 else 0) := by
  obtain ⟨hp,hq,ord⟩:=eligible_props ok
  obtain ⟨⟨pl,pu⟩,pp⟩:=mem_primes.mp hp
  obtain ⟨⟨ql,qu⟩,qp⟩:=mem_primes.mp hq
  change X≤p at pl;change p<2*X at pu;change X≤q at ql;change q<2*X at qu
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  change p<q at ord
  have co:=(Nat.coprime_primes pp qp).mpr ord.ne
  have x5 : 5<X:=by decide +kernel
  have strict:= (prime_props hp).1
  have gap : q+1<2*p:=by omega
  have crit:=balanced (by omega : 2<p) ord gap
  have excl:=exclusive co (by omega) ord.le (by omega)
  have ex : (p,q)∈exceptional ↔ p∣M q ∨ q∣M p:=by
    change (p,q)∈bad eligible ↔ _
    simp only [bad,mem_filter,ok,true_and]
  by_cases left : q∣M p
  · rw [if_pos (ex.mpr (.inr left))]
    exact fixed_product b co (by omega) left (crit.2.mpr (fun k=>excl ⟨k,left⟩)) (by omega) pl
  by_cases right : p∣M q
  · rw [if_pos (ex.mpr (.inl right)),Nat.mul_comm p q]
    exact fixed_product b co.symm (by omega) right (crit.1.mpr left) (by omega) ql
  · have z:=zero co (crit.1.mpr left) (crit.2.mpr right)
    rw [if_neg (fun yes=>(ex.mp yes).elim right left),rate,dif_neg (NeZero.ne _),z]
    simp

noncomputable def mean (b : Bool) : ℚ := (∑ z∈eligible,rate b (z.1*z.2))/eligible.card

/-- Valid for either denominator. Products are sampled uniformly first.
The conditional version then draws a uniform regular row for that product. -/
theorem population (conditioned : Bool) : mean conditioned<1/(2:ℚ)^2028 := by
  have bound:=sum_le_sum (s:=eligible) (fun z hz=>pointwise conditioned (p:=z.1) (q:=z.2) hz)
  have sub : exceptional⊆eligible:=filter_subset _ _
  rw [←mul_sum,sum_ite_mem,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul] at bound
  have rare:=CubicCyclotomicPartners.rare
  have pos : 0<(eligible.card:ℚ):=by exact_mod_cast (show 0<eligible.card by omega)
  have rareQ : (2:ℚ)^1006*(exceptional.card:ℚ)<eligible.card:=by exact_mod_cast rare
  have mul:=mul_le_mul_of_nonneg_left bound (show 0≤(2:ℚ)^1005 by positivity)
  have eq : (2:ℚ)^1005*(X:ℚ)=(2:ℚ)^2028:=by exact_mod_cast (show 2^1005*X=2^2028 by decide +kernel)
  rw [←mul_assoc,eq] at mul
  rw [mean,div_lt_div_iff₀ pos (by positivity),one_mul,mul_comm]
  apply mul.trans_lt
  calc (2:ℚ)^1005*((exceptional.card:ℚ)*2) = 2^1006*(exceptional.card:ℚ) := by ring
       _ < _ := rareQ

end PrimeFactors.CubicPowerRamification
