import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.OrderDivisorSumBits
import PrimeFactors.CommonPredecessorTail

/-! Count the unit bases passing Fermat's congruence on a fixed product of two
primes. Average the exact conditional fraction over the project's balanced,
full-width prime-pair population. -/
namespace PrimeFactors.FermatPassPopulation

open Finset MixedPrefixSample
open private lane lane_mem lane_card from PrimeFactors.CommonPredecessorTail
open private prime_props eligible_props from PrimeFactors.SingleBasePopulation

set_option exponentiation.threshold 8192

/-- The bases passing the exponent `e` congruence. -/
noncomputable def passing (n e : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  univ.filter fun u => u^e = 1

/-- On every divisor of the public predecessor the two local kernels have
exactly the same size, even if the two individual local group orders differ. -/
theorem divisor_count {p q e : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (dvd : e ∣ p*q-1) :
    (passing (p*q) e).card = (e.gcd ((p-1).gcd (q-1)))^2 := by
  have localGcd {a b : ℕ} (dv : e∣b) : e.gcd a=e.gcd (a.gcd b) := by
    rw [Nat.gcd_comm a b, ←Nat.gcd_assoc, Nat.gcd_eq_left dv]
  rw [passing, SingleBaseRepeat.gap_count hp hq ne,
    localGcd (a:=p-1) dvd, gcd_predecessor_product hp.pos hq.pos,
    localGcd (a:=q-1) dvd, Nat.mul_comm p q, gcd_predecessor_product hq.pos hp.pos,
    Nat.gcd_comm (q-1) (p-1), sq]

/-- The usual Fermat pass has exactly `g²` bases, where `g` is the gcd of
the two prime predecessors. -/
theorem pass_count {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    (passing (p*q) (p*q-1)).card = ((p-1).gcd (q-1))^2 := by
  rw [divisor_count hp hq ne dvd_rfl,Nat.gcd_eq_right]
  rw [←gcd_predecessor_product hp.pos hq.pos]
  exact Nat.gcd_dvd_right ..

/-- The uniform-unit pass fraction is at most one sixth whenever the two
predecessors are within a strict factor of two. This includes every two
distinct odd primes of the same bit width. -/
theorem one_sixth {p q : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (close : q-1 < 2*(p-1)) :
    6*(passing (p*q) (p*q-1)).card ≤ Fintype.card (ZMod (p*q))ˣ := by
  let g := (p-1).gcd (q-1)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt hp.one_lt)
  obtain ⟨u,hu⟩ : g∣p-1 := Nat.gcd_dvd_left ..
  obtain ⟨v,hv⟩ : g∣q-1 := Nat.gcd_dvd_right ..
  have gap : g*u<g*v := by rw [←hu,←hv]; have := hp.one_lt; omega
  have small : g*v<g*(2*u) := by rw [←hv,show g*(2*u)=2*(g*u) by ring,←hu]; exact close
  have uv := Nat.lt_of_mul_lt_mul_left gap
  have vu := Nat.lt_of_mul_lt_mul_left small
  have six : 6≤u*v := (Nat.mul_le_mul (by omega : 2≤u) (by omega : 3≤v))
  rw [pass_count hp hq lt.ne, SingleBaseRepeat.unit_count hp hq lt.ne]
  change 6*g^2 ≤ (p-1)*(q-1)
  rw [hu,hv,show g*u*(g*v)=(u*v)*g^2 by ring]
  exact Nat.mul_le_mul_right _ six

/-- Among those passing, an additional exponent `e∣N−1` gives a nonidentity
for the following exact number of bases. -/
theorem distinguished_count {p q e : ℕ} [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (dvd : e∣p*q-1) :
    ((passing (p*q) (p*q-1)) \ (passing (p*q) e)).card =
      ((p-1).gcd (q-1))^2 - (e.gcd ((p-1).gcd (q-1)))^2 := by
  have sub : passing (p*q) e ⊆ passing (p*q) (p*q-1) := by
    intro u hu
    obtain ⟨k,hd⟩ := dvd
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hd,pow_mul,(mem_filter.mp hu).2,one_pow]
  rw [card_sdiff sub,pass_count hp hq ne,divisor_count hp hq ne dvd]

private def common (z : ℕ×ℕ) : ℕ := (z.1-1).gcd (z.2-1)

/-- Group the pairs by their actual common divisor. Each fiber has at most
`⌊U/d⌋²` elements, so its contribution to the gcd-square sum is at most `U²`. -/
theorem square_mass (U : ℕ) (S : Finset (ℕ×ℕ))
    (bounds : ∀ z∈S, 1<z.1 ∧ z.1-1≤U ∧ 1<z.2 ∧ z.2-1≤U) :
    ∑ z∈S, ((z.1-1).gcd (z.2-1))^2 ≤ U^3 := by
  have into : ∀ z∈S, common z∈Icc 1 U := by
    intro z hz
    obtain ⟨a,b,c,h⟩ := bounds z hz
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ (by omega), (Nat.gcd_le_left _ (by omega)).trans b⟩
  have cost (d : ℕ) (hd : d∈Icc 1 U) :
      ∑ z∈S.filter (fun z => common z=d), (common z)^2 ≤ U^2 := by
    let L := lane Nat.succ U d
    have sub : S.filter (fun z => common z=d) ⊆ L×ˢL := by
      intro z hz
      obtain ⟨hm,he⟩ := mem_filter.mp hz
      obtain ⟨a,b,c,h⟩ := bounds z hm
      have dp := (mem_Icc.mp hd).1
      dsimp only [L]
      rw [←he] at dp ⊢
      apply mem_product.mpr
      constructor
      · have := lane_mem Nat.succ (by omega : 0<z.1-1) b dp (Nat.gcd_dvd_left (z.1-1) (z.2-1))
        simpa only [show (z.1-1).succ=z.1 by omega] using this
      · have := lane_mem Nat.succ (by omega : 0<z.2-1) h dp (Nat.gcd_dvd_right (z.1-1) (z.2-1))
        simpa only [show (z.2-1).succ=z.2 by omega] using this
    have size := card_le_card sub
    rw [card_product,←sq] at size
    calc
      _ = ∑ _z∈S.filter (fun z => common z=d), d^2 := sum_congr rfl fun _ hz => congrArg (·^2) (mem_filter.mp hz).2
      _ = (S.filter (fun z => common z=d)).card * d^2 := by simp
      _ ≤ (U/d)^2 * d^2 := Nat.mul_le_mul_right _ (size.trans (Nat.pow_le_pow_left (lane_card ..) 2))
      _ ≤ U^2 := by rw [←mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self ..) 2
  calc
    _ = ∑ d∈Icc 1 U, ∑ z∈S.filter (fun z => common z=d), (common z)^2 :=
      (sum_fiberwise_of_maps_to into (fun z => (common z)^2)).symm
    _ ≤ ∑ _d∈Icc 1 U, U^2 := sum_le_sum cost
    _ = U^3 := by simp [Nat.card_Icc,pow_succ,mul_comm]

/-- Actual conditional probability under the uniform unit distribution. -/
noncomputable def passRate (n : ℕ) : ℚ :=
  if hz : n=0 then 0 else
    letI : NeZero n := ⟨hz⟩
    ((passing n (n-1)).card : ℚ) / Fintype.card (ZMod n)ˣ

/-- Choose an eligible sorted pair uniformly, and a unit uniformly given that pair. -/
noncomputable def meanPass : ℚ := (∑ z∈eligible, passRate (z.1*z.2)) / eligible.card

attribute [local irreducible] MixedPrefixSample.eligible MixedPrefixSample.primes

private theorem scaled_rate {z : ℕ×ℕ} (hz : z∈eligible) :
    (X:ℚ)^2 * passRate (z.1*z.2) ≤ (common z:ℚ)^2 := by
  obtain ⟨p,q,lt⟩ := eligible_props hz
  obtain ⟨pl,_,pp⟩ := prime_props p
  obtain ⟨ql,_,qp⟩ := prime_props q
  have nz := Nat.mul_ne_zero pp.ne_zero qp.ne_zero
  letI : NeZero (z.1*z.2) := ⟨nz⟩
  have low : (X:ℚ)^2 ≤ ((z.1-1:ℕ):ℚ)*((z.2-1:ℕ):ℚ) := by
    exact_mod_cast (show X^2≤(z.1-1)*(z.2-1) by rw [sq]; exact Nat.mul_le_mul pl ql)
  have pos : (0:ℚ)<((z.1-1:ℕ):ℚ)*((z.2-1:ℕ):ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt pp.one_lt) (Nat.sub_pos_of_lt qp.one_lt)
  simp only [passRate,dif_neg nz,pass_count pp qp lt.ne,SingleBaseRepeat.unit_count pp qp lt.ne,
    Nat.cast_mul,Nat.cast_pow,common]
  rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm]
  exact mul_le_mul_of_nonneg_left low (sq_nonneg _)

private theorem total_rate : (∑ z∈eligible, passRate (z.1*z.2)) ≤ 8*X := by
  have mass := square_mass (2*X) eligible (by
    intro z hz
    obtain ⟨p,q,_⟩ := eligible_props hz
    obtain ⟨_,pu,pp⟩ := prime_props p
    obtain ⟨_,qu,qp⟩ := prime_props q
    exact ⟨pp.one_lt,pu,qp.one_lt,qu⟩)
  have massQ : (∑ z∈eligible, (common z:ℚ)^2) ≤ (2*(X:ℚ))^3 := by exact_mod_cast mass
  have total := sum_le_sum (fun z (hz : z∈eligible) => scaled_rate hz)
  rw [←mul_sum] at total
  have xpos : 0<(X:ℚ) := by exact_mod_cast (by decide +kernel : 0<X)
  have H : (∑ z∈eligible, passRate (z.1*z.2)) ≤ 8*X := by
    apply le_of_mul_le_mul_left (a := (X:ℚ)^2) _ (by positivity)
    exact (total.trans massQ).trans_eq (by ring)
  exact H

private theorem normalize {s : ℚ} {n : ℕ} (H : s ≤ 8*X) (den : 2^2046<21000000*n) :
    s/n < 1/(2:ℚ)^995 := by
  have budget : (2^995*(8*X))*21000000≤2^2046 := by decide +kernel
  have key := Nat.lt_of_mul_lt_mul_right (by simpa only [mul_comm 21000000] using budget.trans_lt den)
  have keyQ : (2:ℚ)^995*(8*X)<n := by exact_mod_cast key
  have dp : 0<(n:ℚ) := by exact_mod_cast (by omega : 0<n)
  rw [div_lt_div_iff₀ dp (by positivity),one_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_lt keyQ

/-- Unconditional upper bound on the full-width mean. -/
theorem mean_lt : meanPass < 1/(2:ℚ)^995 := normalize total_rate ChebyshevPrimeSample.eligible_count

end PrimeFactors.FermatPassPopulation
