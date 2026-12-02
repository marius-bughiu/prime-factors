import PrimeFactors.MonicQuadraticRootAverage
import PrimeFactors.AffinePowerMenuPopulation

/-! # Rare local power coincidences for a whole signed monic quadratic menu

Both coefficients range independently over the full signed interval,
including zero. The public exponent is positive on the eligible sample. -/
namespace PrimeFactors.SignedMonicPowerPopulation

open Finset MixedPrefixSample AffinePowerLocalPopulation MonicQuadraticRootCount
open private union_weight from PrimeFactors.AffinePowerMenuPopulation
set_option exponentiation.threshold 8192

/-- The nonnegative natural exponent, with truncation inactive on the sample. -/
def exponent (b c : ℤ) (n : ℕ) := ((n:ℤ)^2+b*n+c).toNat

noncomputable def coefficients (K : ℕ) := Icc (-((2^K:ℕ):ℤ)) ((2^K:ℕ):ℤ)

noncomputable def products (B K : ℕ) :=
  ((coefficients K) ×ˢ (coefficients K)).biUnion fun z=>hitProducts (exponent z.1 z.2) B

private theorem positive {n H : ℕ} (hp : 0<H) (low : 2*H≤n)
    {b c : ℤ} (bl : -(H:ℤ)≤b) (cl : -(H:ℤ)≤c) : 0<(n:ℤ)^2+b*n+c := by
  have hn : (0:ℤ)≤n := by positivity
  have hpos : (0:ℤ)<H:=by exact_mod_cast hp
  have large : 2*(H:ℤ)≤n:=by exact_mod_cast low
  have bln:=mul_le_mul_of_nonneg_right bl hn
  nlinarith only [mul_nonneg (sub_nonneg.mpr large) hn,
    mul_nonneg (show 0≤(n:ℤ)-2 by omega) hpos.le,bln,cl,hpos]

private theorem room {p q K : ℕ} (pm : p∈primes) (qm : q∈primes) (cap : 2^K≤X) :
    2*2^K≤p*q := by
  have kp : 2^K≤p:=cap.trans (mem_Ico.mp (mem_filter.mp pm).1).1
  exact (Nat.mul_le_mul (mem_filter.mp qm).2.two_le kp).trans_eq (Nat.mul_comm q p)

theorem exponent_pos {p q K : ℕ} (pm : p∈primes) (qm : q∈primes) (cap : 2^K≤X)
    {b c : ℤ} (bs : b∈coefficients K) (cs : c∈coefficients K) : 0<exponent b c (p*q) := by
  have h:=positive (by positivity) (room pm qm cap) (mem_Icc.mp bs).1 (mem_Icc.mp cs).1
  unfold exponent; omega

private theorem prime_pos {p : ℕ} (h : p∈primes) : 0<p := (mem_filter.mp h).2.pos

attribute [local irreducible] primes eligible hitProducts

theorem weights {K : ℕ} (cap : 2^K≤X) {b c : ℤ} (bs : b∈coefficients K) (cs : c∈coefficients K) :
    PartnerBound (exponent b c) (fun d=>(roots d b c).card) := by
  refine of_residues (E:=exponent b c) (w:=fun d=>(roots d b c).card) (fun d=>roots d b c) ?_ (fun {_} _=>le_rfl)
  intro p q d pm qm dp prior hit
  have pp := prime_pos pm
  have hh:=positive (by positivity) (room pm qm cap) (mem_Icc.mp bs).1 (mem_Icc.mp cs).1
  have divI := Int.natCast_dvd_natCast.mpr hit
  rw [exponent,Int.toNat_of_nonneg hh.le] at divI
  have p1 : p≡1 [MOD d] := by
    simpa only [Nat.sub_add_cancel pp,zero_add] using (Nat.modEq_zero_iff_dvd.mpr prior).add_right 1
  have pz : (p:ZMod d)=1 := by simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff ..).mpr p1
  have reduced := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr divI
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ dp),?_⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,pz,one_mul,
    ZMod.natCast_mod] using reduced

def price (B J : ℕ) :=
  2*((2^B)^2*(J+1)^2*(2^J)^2*(2*(B*(2*X)/1023))+2*(24*(J+2)^2)*(2*X)^2)

/-- A budget for a single choice of coefficients using the two verified
root-count sums, with arbitrary dyadic cutoff. -/
theorem one_budget {B K J : ℕ} (cap : 2^K≤X) (small : 2^B≤X) (cutoff : 2^J≤2*X)
    {b c : ℤ} (bs : b∈coefficients K) (cs : c∈coefficients K) :
    2^J*(hitProducts (exponent b c) B).card≤price B J := by
  let w:=fun d=>(roots d b c).card
  have h := weighted_cutoff_budget (exponent b c) w (weights cap bs cs) (t:=1) (by decide)
    small cutoff (MonicQuadraticRootAverage.head_nat (fun _=>b) (fun _=>c) J)
    (MonicQuadraticRootAverage.tail_nat (fun _=>b) (fun _=>c) J (2*X))
  simpa only [price,one_mul,mul_one] using h

/-- All signed coefficients including both endpoints. -/
theorem budget {B K J : ℕ} (cap : 2^K≤X) (small : 2^B≤X) (cutoff : 2^J≤2*X) :
    2^J*(products B K).card≤(2*2^K+1)^2*price B J := by
  have count : (coefficients K).card=2*2^K+1:=by rw [coefficients,Int.card_Icc]; omega
  have H := union_weight ((coefficients K) ×ˢ (coefficients K))
    (fun z=>hitProducts (exponent z.1 z.2) B) (2^J) (price B J) (fun z hz=>
      one_budget cap small cutoff (mem_product.mp hz).1 (mem_product.mp hz).2)
  simpa only [products,card_product,count,sq] using H

attribute [local irreducible] products

private theorem population {B K J V : ℕ} (cap : 2^K≤X) (small : 2^B≤X) (cutoff : 2^J≤2*X)
    (cost : (21000000*2^V)*((2*2^K+1)^2*price B J)≤2^J*2^2046) :
    2^V*(products B K).card<eligible.card := by
  have h := ((Nat.mul_le_mul_left (21000000*2^V) (budget cap small cutoff)).trans cost).trans_lt
    (Nat.mul_lt_mul_of_pos_left ChebyshevPrimeSample.eligible_count (pow_pos (by decide) J))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^J*21000000)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem height256 : 2^79*(products 256 64).card<eligible.card :=
  population (J:=259) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem height16 : 2^415*(products 16 16).card<eligible.card :=
  population (J:=501) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeFactors.SignedMonicPowerPopulation
