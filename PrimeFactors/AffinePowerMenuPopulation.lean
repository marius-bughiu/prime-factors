import PrimeFactors.AffinePowerLocalPopulation
import PrimeFactors.ChebyshevPrimeSample
import Mathlib.Tactic.ReduceModChar

/-! Simultaneous population bounds for the whole family of signed affine
exponents kN±c at bounded coefficient height, allowing local power collisions
at either prime. -/
namespace PrimeFactors.AffinePowerMenuPopulation

open Finset MixedPrefixSample AffineExponentLanes AffinePowerLocalPopulation

set_option exponentiation.threshold 8192

attribute [local irreducible] hitProducts eligible

/-- All positive, coprime coefficient pairs with height at most H. -/
noncomputable def coefficients (H : ℕ) :=
  ((Icc 1 H) ×ˢ (Icc 1 H)).filter fun z : ℕ×ℕ => z.1.Coprime z.2

private theorem mem_coefficients {H k c : ℕ} :
    (k,c)∈coefficients H ↔ (0<k ∧ k≤H) ∧ (0<c ∧ c≤H) ∧ k.Coprime c := by
  simp only [coefficients,mem_filter,mem_product,mem_Icc,and_assoc,Nat.lt_iff_add_one_le]

/-- At height 2h, h² pairs are both even and therefore absent. -/
theorem coefficient_count (h : ℕ) : (coefficients (2*h)).card ≤ 3*h^2 := by
  let small := (Icc 1 h) ×ˢ (Icc 1 h)
  let big := (Icc 1 (2*h)) ×ˢ (Icc 1 (2*h))
  let twice (z : ℕ×ℕ) := (2*z.1,2*z.2)
  let evenPairs := small.image twice
  have inj : Function.Injective twice := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    dsimp [twice] at a b
    exact Prod.ext (by omega) (by omega)
  have size : evenPairs.card=h^2 := by simp [evenPairs,card_image_of_injective _ inj,small,Nat.card_Icc,sq]
  have sub : coefficients (2*h)∪evenPairs ⊆ big := by
    intro z hz
    rcases mem_union.mp hz with first|second
    · exact (mem_filter.mp first).1
    · obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp second
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      have va := mem_Icc.mp ha
      have vb := mem_Icc.mp hb
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp [twice]; omega,by dsimp [twice]; omega⟩,
        mem_Icc.mpr ⟨by dsimp [twice]; omega,by dsimp [twice]; omega⟩⟩
  have disj : Disjoint (coefficients (2*h)) evenPairs := by
    apply disjoint_left.mpr
    intro z hz he
    obtain ⟨⟨k,c⟩,_,rfl⟩ := mem_image.mp he
    have cop : Nat.Coprime (2*k) (2*c) := (mem_filter.mp hz).2
    have dvd : 2 ∣ Nat.gcd (2*k) (2*c) := Nat.dvd_gcd (dvd_mul_right ..) (dvd_mul_right ..)
    rw [cop.gcd_eq_one] at dvd
    exact (by decide : ¬2∣1) dvd
  have bound := card_le_card sub
  rw [card_union_of_disjoint disj,size] at bound
  have whole : big.card=4*h^2 := by simp [big,Nat.card_Icc]; ring
  omega

/-- A common multiplicative weight can be charged before taking the union. -/
private theorem union_weight {ι α : Type*} [DecidableEq α] (S : Finset ι) (f : ι→Finset α)
    (T C : ℕ) (price : ∀ i∈S,T*(f i).card≤C) :
    T*(S.biUnion f).card ≤ S.card*C := by
  calc
    _ ≤ T*(∑ i∈S,(f i).card) := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i∈S,T*(f i).card := mul_sum ..
    _ ≤ ∑ _i∈S,C := sum_le_sum price
    _ = _ := by simp

/-- Product witnesses for either sign of every primitive exponent kN±c with
positive coefficients at most 2^K and ratio terms at most 2^B. -/
noncomputable def menuProducts (B K : ℕ) :=
  ((univ : Finset Bool) ×ˢ coefficients (2^K)).biUnion fun z =>
    hitProducts (affine z.1 z.2.1 z.2.2) B

theorem mem_menuProducts {B K : ℕ} {z : ℕ×ℕ} : z ∈ menuProducts B K ↔
    ∃ sign k c, (0<k ∧ k≤2^K) ∧ (0<c ∧ c≤2^K) ∧ k.Coprime c ∧
      z ∈ hitProducts (affine sign k c) B := by
  constructor
  · intro h
    obtain ⟨⟨sg,k,c⟩,hp,hz⟩ := mem_biUnion.mp h
    obtain ⟨hk,hc,cop⟩ := mem_coefficients.mp (mem_product.mp hp).2
    exact ⟨sg,k,c,hk,hc,cop,hz⟩
  · rintro ⟨sg,k,c,hk,hc,cop,hz⟩
    exact mem_biUnion.mpr ⟨(sg,k,c),mem_product.mpr ⟨mem_univ _,mem_coefficients.mpr ⟨hk,hc,cop⟩⟩,hz⟩

def perBudget (B T : ℕ) := 2*((2^B)^2*T^2*(2*(B*(2*X)/1023)) + 2*(2*X)^2)

/-- The union bound permits data-dependent selection of the exponent, sign,
ratio, and local prime. -/
theorem menu_budget {K B T : ℕ} (ks : 2^(K+1)≤X) (bs : 2^B≤X)
    (tp : 0<T) (tu : T≤2*X) :
    T*(menuProducts B (K+1)).card ≤ 2*(3*(2^K)^2)*perBudget B T := by
  let S := (univ : Finset Bool) ×ˢ coefficients (2^(K+1))
  let F (z : Bool × ℕ × ℕ) := hitProducts (affine z.1 z.2.1 z.2.2) B
  have sub := union_weight S F T (perBudget B T) (by
    rintro ⟨sg,k,c⟩ h
    obtain ⟨hk,hc,cop⟩ := mem_coefficients.mp (mem_product.mp h).2
    exact two_sided_budget _ (one_lane sg hk.1 hc.1 cop (hc.2.trans ks)) bs tp tu)
  have size : S.card ≤ 2*(3*(2^K)^2) := by
    change ((univ : Finset Bool) ×ˢ coefficients (2^(K+1))).card ≤ _
    rw [card_product,card_univ,Fintype.card_bool,pow_succ,Nat.mul_comm (2^K)]
    exact Nat.mul_le_mul_left _ (coefficient_count _)
  exact sub.trans (Nat.mul_le_mul_right _ size)

attribute [local irreducible] menuProducts

private theorem normalize {s n B K T V : ℕ}
    (tp : 0<T) (budget : T*s ≤ 2*(3*(2^K)^2)*perBudget B T)
    (price : (21000000*2^V)*(2*(3*(2^K)^2)*perBudget B T) ≤ T*2^2046)
    (den : 2^2046 < 21000000*n) : 2^V*s < n := by
  have h := ((Nat.mul_le_mul_left (21000000*2^V) budget).trans price).trans_lt
    (Nat.mul_lt_mul_of_pos_left den tp)
  apply Nat.lt_of_mul_lt_mul_left (a:=T*21000000)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

private theorem apply_budget {K J B T V : ℕ} (width : K+1=J)
    (ks : 2^(K+1)≤X) (bs : 2^B≤X) (tp : 0<T) (tu : T≤2*X)
    (price : (21000000*2^V)*(2*(3*(2^K)^2)*perBudget B T) ≤ T*2^2046) :
    2^V*(menuProducts B J).card < eligible.card := by
  subst J
  exact normalize tp (menu_budget ks bs tp tu) price ChebyshevPrimeSample.eligible_count

/-- All primitive affine exponents with coefficients ≤2^64, applied to all
ratios with positive numerator and denominator ≤2^256, at either prime. -/
theorem height256 : 2^99*(menuProducts 256 64).card < eligible.card :=
  apply_budget (K:=63) (T:=2^257) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- With both the coefficient and ratio height at most 65,536. -/
theorem height16 : 2^437*(menuProducts 16 16).card < eligible.card :=
  apply_budget (K:=15) (T:=2^499) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- A bounded local control. The ratio 3/2 matches only at 29 for the public
exponent 2·667+3. Neither neighboring exponent 666 or 668 has a local match. -/
theorem classroom :
    Nat.Prime 23 ∧ Nat.Prime 29 ∧ 23*29=667 ∧ affine true 2 3 667=1337 ∧
    (3:ZMod 667)^666=660 ∧ (2:ZMod 667)^666=179 ∧ Nat.gcd (660-179) 667=1 ∧
    (3:ZMod 667)^668=604 ∧ (2:ZMod 667)^668=49 ∧ Nat.gcd (604-49) 667=1 ∧
    (3:ZMod 667)^1337=568 ∧ (2:ZMod 667)^1337=133 ∧ Nat.gcd (568-133) 667=29 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_,by decide,?_,?_,by decide,?_,?_,by decide⟩ <;>
    reduce_mod_char

end PrimeFactors.AffinePowerMenuPopulation
