import PrimeFactors.AffinePowerMenuPopulation
import PrimeFactors.QuadraticPartnerRoots
import PrimeFactors.DivisorWeightedTail

/-! A finite upper bound on the number of balanced products admitting a
local power collision anywhere in the primitive quadratic menu kN²±c. -/
namespace PrimeFactors.PrimitiveQuadraticPowerMenu

open Finset MixedPrefixSample AffineExponentLanes AffinePowerLocalPopulation AffinePowerMenuPopulation
open private mem_coefficients union_weight from PrimeFactors.AffinePowerMenuPopulation
open scoped Classical
set_option exponentiation.threshold 8192

private theorem band {p : ℕ} (h : p∈primes) : X≤p ∧ p<2*X ∧ p.Prime := by
  obtain ⟨hl,pp⟩ := mem_filter.mp h
  exact ⟨(mem_Ico.mp hl).1,(mem_Ico.mp hl).2,pp⟩

attribute [local irreducible] primes eligible hitProducts

/-- This covers either orientation, including p=q. An admitted positive
multiple of q below 2q would have to be q itself, but p-1 is even. -/
theorem partner_unit {p q : ℕ} (pm : p∈primes) (qm : q∈primes) : q.Coprime (p-1) := by
  obtain ⟨pl,pu,pp⟩ := band pm
  obtain ⟨ql,_,qp⟩ := band qm
  have large : 2<X := by decide +kernel
  apply qp.coprime_iff_not_dvd.mpr
  intro div
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : p-1≠0) div (by omega)
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  omega

def exponent (plus : Bool) (k c n : ℕ) := affine plus k c (n^2)

private noncomputable def target (plus : Bool) (c d : ℕ) : ZMod d := if plus then -(c:ZMod d) else c

private noncomputable def lanes (plus : Bool) (k c d : ℕ) :=
  (range d).filter fun a : ℕ => IsUnit (k:ZMod d) ∧ IsUnit (a:ZMod d) ∧
    (k:ZMod d)*(a:ZMod d)^2=target plus c d

private theorem lane_count (plus : Bool) (k c : ℕ) {d : ℕ} (dp : 0<d) :
    (lanes plus k c d).card≤d.divisors.card := by
  let S := lanes plus k c d
  change S.card≤_
  by_cases present : S.Nonempty
  · obtain ⟨b,hb⟩ := present
    obtain ⟨_,ku,bu,square⟩ := mem_filter.mp hb
    let u : (ZMod d)ˣ := bu.unit^2
    have sub : S ⊆ (range d).filter fun a : ℕ => (a:ZMod d)^2=u.val := by
      intro a ha
      obtain ⟨ar,_,_,same⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨ar,?_⟩
      change (a:ZMod d)^2=(bu.unit.val)^2
      rw [IsUnit.unit_spec]
      exact ku.mul_left_cancel (same.trans square.symm)
    exact (card_le_card sub).trans (QuadraticPartnerRoots.any_unit dp u)
  · rw [not_nonempty_iff_eq_empty.mp present,card_empty]
    exact Nat.zero_le _

private theorem square_prior {p d : ℕ} (pos : 0<p) (prior : d∣p-1) : d∣p^2-1 := by
  apply prior.trans
  refine ⟨p+1,?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  have h : 0 < (j+1)^2 := by positivity
  apply (Nat.sub_eq_iff_eq_add h).mpr
  ring

/-- The partner residues for every positive divisor d are bounded by the
number of divisors of d, by comparing their squares to any admitted square. -/
theorem weights (plus : Bool) {k c : ℕ} (kp : 0<k) (cop : k.Coprime c) (small : c≤X) :
    PartnerBound (exponent plus k c) (fun d => d.divisors.card) := by
  refine of_residues (E:=exponent plus k c) (w:=fun d => d.divisors.card)
    (lanes plus k c) ?_ (fun {_} dp => lane_count plus k c dp)
  intro p q d pm qm dp prior hit
  obtain ⟨_,_,pp⟩ := band pm
  obtain ⟨ql,_,qp⟩ := band qm
  have prior' := square_prior pp.pos prior
  have hit' : d∣affine plus k c (p^2*q^2) := by simpa only [exponent,mul_pow] using hit
  have room : c≤k*(p^2*q^2) := by
    have qcap : q≤q^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ qp.pos
    exact ((small.trans ql).trans qcap).trans ((Nat.le_mul_of_pos_left _ (pow_pos pp.pos 2)).trans
      (Nat.le_mul_of_pos_left _ kp))
  have kU := (ZMod.isUnit_iff_coprime k d).mpr (slope_unit plus cop (pow_pos pp.pos 2) room prior' hit')
  have qU := (ZMod.isUnit_iff_coprime q d).mpr ((partner_unit pm qm).of_dvd_right prior)
  have square := weighted plus (pow_pos pp.pos 2) room prior' hit'
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ dp),kU,?_,?_⟩
  · simpa only [ZMod.natCast_mod] using qU
  · simpa only [target,ZMod.natCast_mod,Nat.cast_pow] using square

/-- The order cutoff is 2^J and the ratio terms have height at most 2^B. -/
def perBudget (B J : ℕ) :=
  2*((2^B)^2*(J+1)*(2^J)^2*(2*(B*(2*X)/1023)) + 2*(J+5)*(2*X)^2)

/-- The weighted population theorem applies to each signed primitive form. -/
theorem one_budget (plus : Bool) {B J k c : ℕ} (kp : 0<k) (cop : k.Coprime c) (cs : c≤X)
    (bs : 2^B≤X) (ju : 2^J≤2*X) :
    2^J*(hitProducts (exponent plus k c) B).card ≤ perBudget B J := by
  have bound := weighted_cutoff_budget (exponent plus k c) (fun d => d.divisors.card)
    (weights plus kp cop cs) (t:=1) (by decide) bs ju
    (DivisorWeightedTail.head J) (DivisorWeightedTail.floor_square_sharp J (2*X))
  simpa only [one_mul,mul_one,perBudget] using bound

noncomputable def products (B K : ℕ) :=
  ((univ : Finset Bool) ×ˢ coefficients (2^K)).biUnion fun z =>
    hitProducts (exponent z.1 z.2.1 z.2.2) B

private theorem menu_budget {K J B : ℕ} (ks : 2^(K+1)≤X) (bs : 2^B≤X) (ju : 2^J≤2*X) :
    2^J*(products B (K+1)).card ≤ 2*(3*(2^K)^2)*perBudget B J := by
  let S := (univ : Finset Bool) ×ˢ coefficients (2^(K+1))
  let F (z : Bool × ℕ × ℕ) := hitProducts (exponent z.1 z.2.1 z.2.2) B
  have sub := union_weight S F (2^J) (perBudget B J) (by
    rintro ⟨sg,k,c⟩ h
    obtain ⟨hk,hc,cop⟩ := mem_coefficients.mp (mem_product.mp h).2
    exact one_budget sg hk.1 cop (hc.2.trans ks) bs ju)
  have size : S.card ≤ 2*(3*(2^K)^2) := by
    change ((univ : Finset Bool) ×ˢ coefficients (2^(K+1))).card ≤ _
    rw [card_product,card_univ,Fintype.card_bool,pow_succ,Nat.mul_comm (2^K)]
    exact Nat.mul_le_mul_left _ (coefficient_count _)
  exact sub.trans (Nat.mul_le_mul_right _ size)

attribute [local irreducible] products

private theorem apply_budget {K L B J V : ℕ} (width : K+1=L)
    (ks : 2^(K+1)≤X) (bs : 2^B≤X) (ju : 2^J≤2*X)
    (price : (21000000*2^V)*(2*(3*(2^K)^2)*perBudget B J) ≤ 2^J*2^2046) :
    2^V*(products B L).card < eligible.card := by
  subst L
  have h := ((Nat.mul_le_mul_left (21000000*2^V) (menu_budget ks bs ju)).trans price).trans_lt
    (Nat.mul_lt_mul_of_pos_left ChebyshevPrimeSample.eligible_count (pow_pos (by decide) J))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^J*21000000)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

/-- The probability uses the uniform set of entire, sorted, exact-width products. -/
theorem height256 : 2^91*(products 256 64).card < eligible.card :=
  apply_budget (K:=63) (J:=257) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem height16 : 2^428*(products 16 16).card < eligible.card :=
  apply_budget (K:=15) (J:=499) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- At N=551, 3N²+2 matches at 29. Neither N²±1 nor 3N±2 matches at a prime
of N for the same ratio 5/4. The list supplies residues before taking gcds. -/
theorem classroom :
    Nat.Prime 19 ∧ Nat.Prime 29 ∧ 19*29=551 ∧ exponent true 3 2 551=910805 ∧
    (5:ZMod 551)^910805=28 ∧ (4:ZMod 551)^910805=492 ∧ Nat.gcd (492-28) 551=29 ∧
    (5:ZMod 551)^303600=49 ∧ (4:ZMod 551)^303600=197 ∧ Nat.gcd (197-49) 551=1 ∧
    (5:ZMod 551)^303602=123 ∧ (4:ZMod 551)^303602=397 ∧ Nat.gcd (397-123) 551=1 ∧
    (5:ZMod 551)^1651=93 ∧ (4:ZMod 551)^1651=370 ∧ Nat.gcd (370-93) 551=1 ∧
    (5:ZMod 551)^1655=270 ∧ (4:ZMod 551)^1655=499 ∧ Nat.gcd (499-270) 551=1 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,by decide,?_,?_,by decide,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,by decide⟩ <;> reduce_mod_char

end PrimeFactors.PrimitiveQuadraticPowerMenu
