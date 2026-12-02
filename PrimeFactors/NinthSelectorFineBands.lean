import PrimeFactors.NinthSelectorMean

/-! # Right-prime counts at one finer modulus for the public width selector

We fix the first odd factor. A congruence for its product then prescribes
one right residue. Every coarse class is partitioned into its finer lifts. -/

namespace PrimeFactors.NinthSelectorFineBands

open Finset LastGridPrimeFrequency WideResiduePrimeSupply
open private PrimeFactors.LastGridPrimeFrequency.sizes PrimeFactors.LastGridPrimeFrequency.tolerance
  PrimeFactors.LastGridPrimeFrequency.class_error from PrimeFactors.LastGridPrimeFrequency
open private PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap PrimeFactors.UnconditionalPrimePairSumFrequency.difference from PrimeFactors.UnconditionalPrimePairSumFrequency
open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- The extra BMOR endpoint inputs, all in the right interval at modulus 8192. -/
def FineEndpoints (c : ℝ) : Prop := ∀ a<8192, Odd a →
    let A:=start true
    |((through 8192 a A).card:ℝ)-c/4096|≤(A:ℝ)/(840*(Real.log A)^2) ∧
    |((through 8192 a (A+W)).card:ℝ)-(c+increment A W)/4096|≤((A+W:ℕ):ℝ)/(840*(Real.log (A+W:ℕ))^2)

/-- Prime counts with any endpoint modulus in the same right interval. -/
noncomputable def primes (m a : ℕ) := inBand m a (start true) W

private theorem fine_error {c : ℝ} (fine : FineEndpoints c) {a : ℕ} (h : a<8192) (odd : Odd a) :
    |((primes 8192 a).card:ℝ)-center true/64|≤0.06848*(center true/64) := by
  let A:=start true
  obtain ⟨lo,hi⟩:=fine a h odd
  have low:=(PrimeFactors.LastGridPrimeFrequency.sizes true).1
  have cap₁:=lo.trans (PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap low)
  have cap₂:=hi.trans (PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap (low.trans (Nat.le_add_right _ W)))
  rw [add_div] at cap₂
  have sum : ((primes 8192 a).card:ℝ)+(through 8192 a A).card=(through 8192 a (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add 8192 a A W
  have err:=PrimeFactors.UnconditionalPrimePairSumFrequency.difference cap₁ cap₂ sum
  have room : (A:ℝ)/(840*700^2)+((A+W:ℕ):ℝ)/(840*700^2)≤0.06848*((W:ℝ)/710/4096) := by norm_num [A,start,W,X]
  have inc:=increment_lower low (PrimeFactors.LastGridPrimeFrequency.sizes true).2
  have abstr {w i : ℝ} (h : w/710 ≤ i) : 0.06848*(w/710/4096)≤0.06848*(i/64/64) := by linarith
  change |((primes 8192 a).card:ℝ)-increment A W/64/64|≤_
  rw [div_div,show (64:ℝ)*64=4096 by norm_num]
  exact err.trans (room.trans (abstr inc))

private theorem coarse_error {r : ℝ} (right : Endpoints true r) {a : ℕ} (h : a<128) (odd : Odd a) :
    |((primes 128 a).card:ℝ)-center true|≤0.00107*center true := by
  let u : U:=ZMod.unitOfCoprime a (odd.coprime_two_right.pow_right 7)
  have eq : u.val.val=a := by simp [u,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt h]
  simpa only [band,PrimeFactors.LastGridPrimeFrequency.tolerance,if_true,eq,primes] using
    PrimeFactors.LastGridPrimeFrequency.class_error right u

/-- A residue band is the disjoint union of its lifts to any multiple of
its modulus. This identity does not enumerate the actual primes. -/
private theorem partition {m h a : ℕ} (mp : 0<m) (hp : 0<h) (low : a<m) :
    (primes m a).card=∑ j∈range h,(primes (m*h) (a+m*j)).card := by
  have eq : primes m a=(range h).biUnion fun j=>primes (m*h) (a+m*j) := by
    ext q
    simp only [primes,mem_band,mem_biUnion,mem_range]
    constructor
    · rintro ⟨qp,qa,l,u⟩
      let b:=q%(m*h)
      have rem : b%m=a := (Nat.mod_mod_of_dvd _ (dvd_mul_right m h)).trans qa
      have small : b<m*h := Nat.mod_lt _ (Nat.mul_pos mp hp)
      exact ⟨b/m,(Nat.div_lt_iff_lt_mul mp).mpr (by simpa only [Nat.mul_comm m h] using small),qp,
        by change b=a+m*(b/m); rw [←rem,Nat.mod_add_div],l,u⟩
    · rintro ⟨j,_,qp,qa,l,u⟩
      have e:=congrArg (·%m) qa
      simp only [Nat.mod_mod_of_dvd _ (dvd_mul_right m h),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low] at e
      exact ⟨qp,e,l,u⟩
  rw [eq,card_biUnion]
  intro j _ k _ different
  apply disjoint_left.mpr
  intro q hq hq'
  have a₁:=(mem_band.mp (show q∈inBand (m*h) (a+m*j) (start true) W from hq)).2.1
  have a₂:=(mem_band.mp (show q∈inBand (m*h) (a+m*k) (start true) W from hq')).2.1
  exact different (Nat.eq_of_mul_eq_mul_left mp (Nat.add_left_cancel (a₁.symm.trans a₂)))

private theorem class_bounds {m h a M : ℕ} {lo hi : ℝ} (mp : 0<m) (hp : 0<h) (low : a<m)
    (even : 2∣m) (odd : Odd a) (eq : m*h=M)
    (limits : ∀ b<M, Odd b → lo≤((primes M b).card:ℝ) ∧ ((primes M b).card:ℝ)≤hi) :
    (h:ℝ)*lo≤(primes m a).card ∧ ((primes m a).card:ℝ)≤h*hi := by
  have one {j : ℕ} (bound : j∈range h) := limits (a+m*j) (by
    rw [←eq]; have less:=Nat.mul_le_mul_left m (mem_range.mp bound : j+1≤h)
    rw [Nat.mul_succ] at less; omega) (by
    apply Nat.odd_iff.mpr; rw [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_zero_of_dvd even,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod,Nat.odd_iff.mp odd])
  rw [partition mp hp low,Nat.cast_sum,eq]
  constructor
  · simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range h) (fun j hj=>(one hj).1)
  · simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range h) (fun j hj=>(one hj).2)

/-- Count a coarse class by its 128-residue lifts. -/
theorem coarse {r : ℝ} (right : Endpoints true r) {m h a : ℕ} (mp : 0<m) (hp : 0<h)
    (low : a<m) (even : 2∣m) (odd : Odd a) (eq : m*h=128) :
    (h:ℝ)*(0.99893*center true)≤(primes m a).card ∧ ((primes m a).card:ℝ)≤h*(1.00107*center true) := by
  apply class_bounds mp hp low even odd eq
  intro b low odd
  have v:=abs_le.mp (coarse_error right low odd)
  constructor <;> linarith only [v.1,v.2]

/-- Count a coarse class by its 8192-residue lifts. -/
theorem fine {r : ℝ} (info : FineEndpoints r) {m h a : ℕ} (mp : 0<m) (hp : 0<h)
    (low : a<m) (even : 2∣m) (odd : Odd a) (eq : m*h=8192) :
    (h:ℝ)*(0.93152*(center true/64))≤(primes m a).card ∧ ((primes m a).card:ℝ)≤h*(1.06848*(center true/64)) := by
  apply class_bounds mp hp low even odd eq
  intro b hi bo
  have v:=abs_le.mp (fine_error info hi bo)
  constructor <;> linarith only [v.1,v.2]

end PrimeFactors.NinthSelectorFineBands
