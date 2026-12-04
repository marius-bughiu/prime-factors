import PrimeFactors.PerturbedRadixPopulation
import PrimeFactors.BelowRadixWindowPopulation
import PrimeFactors.AboveRadixWindowPopulation

/-! # Proper gcds throughout the signed neighborhood of a radix candidate

Both signs of an integer perturbation, every binary width, both factors and
both signs of the discriminant are included in one population count.
-/
namespace PrimeFactors.UnrestrictedRadixNeighborhood

open Finset MixedPrefixSample CarryFreeRadixProduct
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def center (B n : ℕ) := high B n*B+cross B n

/-- Actual gcd event, including zero and negative candidates via integer absolute value. -/
def Admits (J p q : ℕ) : Prop := ∃ k : ℕ, ∃ z : ℤ, z.natAbs≤J ∧
  let g := (p*q).gcd (((center (2^k) (p*q) : ℕ) : ℤ)+z).natAbs
  1<g ∧ g<p*q

noncomputable def hits (J : ℕ) : Finset (ℕ×ℕ) :=
  eligible.filter fun z => Admits J z.1 z.2

/-- Taking the absolute value cannot increase the distance from a
nonnegative center. -/
theorem signed_window (c : ℕ) (z : ℤ) {J : ℕ} (budget : z.natAbs≤J) :
    ((c:ℤ)+z).natAbs≤c+J ∧ c≤((c:ℤ)+z).natAbs+J := by
  constructor
  · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left budget c)
  · have h := Int.natAbs_add_le ((c:ℤ)+z) (-z)
    simp only [add_neg_cancel_right,Int.natAbs_neg,Int.natAbs_natCast] at h
    omega

private theorem cross_le_middle (B n : ℕ) : cross B n≤middle B n := by
  have cap := (Nat.sqrt_le_sqrt (Nat.sub_le ((middle B n)^2) (4*high B n*low B n))).trans_eq
    (Nat.sqrt_eq' _)
  dsimp only [cross]
  omega

private theorem branches_nat {p q J k t : ℕ}
    (pl : X≤p) (ql : X≤q) (pu : p<2*X) (qu : q<2*X) (kp : 0<k) (tp : 0<t)
    (tl : t≤center (2^k) (p*q)+J) (tr : center (2^k) (p*q)≤t+J) (dv : p∣t ∨ q∣t) :
    PerturbedRadixPopulation.Admits J p q ∨ BelowRadixWindowPopulation.Admits p q J ∨
      AboveRadixWindowPopulation.Admits J p q := by
  let B := (2:ℕ)^k
  let n := p*q
  let L := high B n*B
  have bp : 0<B := Nat.two_pow_pos _
  change t≤L+cross B n+J at tl
  change L+cross B n≤t+J at tr
  have quotient : n/B=L+middle B n := RadixMiddleWindow.quotient B n
  have crossCap := cross_le_middle B n
  by_cases over : n/B<t
  · exact Or.inr (Or.inr ⟨k,t,kp,over,by change t≤n/B+J; omega,dv⟩)
  have ap : 0<high B n := by
    by_cases small : k≤1023
    · have low : B≤X := Nat.pow_le_pow_right (by decide) small
      exact Nat.div_pos (by rw [pow_two]; exact Nat.mul_le_mul (low.trans pl) (low.trans ql))
        (pow_pos bp _)
    · have big : 2*X≤B := (show 2*X=2^1024 by decide +kernel).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      have belowP : n/B<p := (Nat.div_lt_iff_lt_mul bp).mpr
        (Nat.mul_lt_mul_of_pos_left (qu.trans_le big) ((Nat.two_pow_pos _).trans_le pl))
      have belowQ : n/B<q := (Nat.div_lt_iff_lt_mul bp).mpr
        (by simpa only [n,mul_comm p q] using (Nat.mul_lt_mul_of_pos_left (pu.trans_le big)
          ((Nat.two_pow_pos _).trans_le ql)))
      rcases dv with pd|qd
      · have := Nat.le_of_dvd tp pd; omega
      · have := Nat.le_of_dvd tp qd; omega
  by_cases under : t<L
  · right
    left
    refine ⟨k,kp,ap,?_⟩
    have low : 0<L-t := by omega
    have cap : L-t≤J := by omega
    rcases dv with pd|qd
    · exact Or.inl ⟨t,tp,low,cap,pd⟩
    · right
      unfold BelowRadixWindowPopulation.Below
      rw [mul_comm q p]
      exact ⟨t,tp,low,cap,qd⟩
  · left
    have restore : L+(t-L)=t := Nat.add_sub_of_le (le_of_not_gt under)
    refine ⟨k,t-L,kp,ap,?_,?_,?_,?_⟩
    · change t-L≤middle B n
      omega
    · change t-L≤cross B n+J
      omega
    · change cross B n≤t-L+J
      omega
    · simpa only [show high (2^k) (p*q)*2^k+(t-L)=t from restore] using dv

private theorem divides_one {p q t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (nontrivial : 1<(p*q).gcd t) : p∣t ∨ q∣t := by
  obtain ⟨l,hl,factor⟩ := Nat.exists_prime_and_dvd (show (p*q).gcd t≠1 by omega)
  have dt := factor.trans (Nat.gcd_dvd_right ..)
  rcases hl.dvd_mul.mp (factor.trans (Nat.gcd_dvd_left ..)) with h|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp h ▸ dt)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl hq).mp h ▸ dt)

private theorem close_multiples {d s t J : ℕ} (ds : d∣s) (dt : d∣t) (small : J<d)
    (lo : t≤s+J) (hi : s≤t+J) : s=t := by
  rcases lt_trichotomy s t with less|same|more
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt less) (Nat.dvd_sub dt ds)
    omega
  · exact same
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt more) (Nat.dvd_sub ds dt)
    omega

attribute [local irreducible] eligible primes sample ordered

theorem branches {p q J : ℕ} (budget : J≤2^128) (pair : (p,q)∈eligible) (hit : Admits J p q) :
    PerturbedRadixPopulation.Admits J p q ∨ BelowRadixWindowPopulation.Admits p q J ∨
      AboveRadixWindowPopulation.Admits J p q := by
  rw [eligible,sample,mem_filter] at pair
  obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp pair.1
  rw [primes,mem_filter] at P Q
  obtain ⟨pi,hp⟩ := P
  obtain ⟨qi,hq⟩ := Q
  obtain ⟨pl,pu⟩ := mem_Ico.mp pi
  obtain ⟨ql,qu⟩ := mem_Ico.mp qi
  obtain ⟨k,z,short,proper⟩ := hit
  let t := (((center (2^k) (p*q) : ℕ) : ℤ)+z).natAbs
  change 1<(p*q).gcd t ∧ (p*q).gcd t<p*q at proper
  obtain ⟨tl,tr⟩ := signed_window (center (2^k) (p*q)) z short
  change t≤_ at tl
  change _≤t+_ at tr
  have dv := divides_one hp hq proper.1
  have tp : 0<t := by
    by_contra! h
    rw [show t=0 by omega,Nat.gcd_zero_right] at proper
    omega
  by_cases zero : k=0
  · have c : center (2^k) (p*q)=p*q := by simp [zero,center,cross,high,middle,low,Nat.mod_one]
    rw [c] at tl tr
    have sx : J<X := budget.trans_lt (by decide +kernel)
    have same : p*q=t := dv.elim
      (fun pd => close_multiples (dvd_mul_right ..) pd (sx.trans_le pl) tl tr)
      (fun qd => close_multiples (dvd_mul_left ..) qd (sx.trans_le ql) tl tr)
    rw [←same,Nat.gcd_self] at proper
    omega
  · exact branches_nat pl ql pu qu (Nat.pos_of_ne_zero zero) tp tl tr dv

theorem capacity {J : ℕ} (budget : J≤2^128) :
    (hits J).card≤2^1718+2^1537*(2*J+1)+2^1035*J+130*2^1153 := by
  have sub : hits J ⊆
      (PerturbedRadixPopulation.hits J ∪ BelowRadixWindowPopulation.hits J) ∪
        AboveRadixWindowPopulation.hits J := by
    rintro ⟨p,q⟩ h
    obtain ⟨pair,hit⟩ := (mem_filter.mp h : (p,q)∈eligible ∧ Admits J p q)
    rcases branches budget pair hit with a|b|c
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pair,a⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨pair,b⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨pair,c⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add (PerturbedRadixPopulation.capacity
      (budget.trans (by decide +kernel : 2^128≤2^682))) (BelowRadixWindowPopulation.capacity budget)))
    (AboveRadixWindowPopulation.capacity budget)))

/-- Fraction among the actual prime pairs, conditioned on a full-width
product, including all offsets and widths simultaneously. -/
theorem fraction {J : ℕ} (budget : J≤2^128) :
    2^303*(hits J).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  have numerator := (capacity budget).trans (show _≤
      2^1718+2^1537*(2*2^128+1)+2^1035*2^128+130*2^1153 by gcongr)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^303) numerator)).trans_lt
    ((by decide +kernel :
      21000000*(2^303*(2^1718+2^1537*(2*2^128+1)+2^1035*2^128+130*2^1153))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.UnrestrictedRadixNeighborhood
