import PrimeFactors.TiltedOrbits
import PrimeFactors.TiltedUnordered
import PrimeFactors.TiltedPrefix
import PrimeFactors.TiltedResidues
import PrimeFactors.RareRows
import PrimeFactors.RotationSquareClassDensity

/-! A choice of factor order before generating a tilted row. On a
prefix where the weight is a unit the label encodes the orientation.
Negating the label exchanges the two possible strict comparisons. -/
namespace PrimeFactors.TiltedOrientation
open Finset TiltedOrbits

private theorem complementary {r x y : ℕ} [NeZero r]
    (unit : (x : ZMod r) ≠ 0) (neg : (y : ZMod r) = -x) :
    x%r + y%r = r := by
  have eq := congrArg ZMod.val neg
  letI : NeZero (x:ZMod r) := ⟨unit⟩
  rw [ZMod.val_neg_of_ne_zero (x : ZMod r), ZMod.val_natCast, ZMod.val_natCast] at eq
  have lt := Nat.mod_lt x (NeZero.pos r)
  omega

/-- At each usable prime the opposite trace residue determines both
opposite unit digits, even when other primes allow many merged lifts. -/
theorem local_sign {r j k u v : ℕ} [Fact r.Prime] {a C F N : ZMod r}
    (unit : 2*a ≠ 0) (pos : N ≠ 0)
    (pair : (j:ZMod r)*k=N) (other : (u:ZMod r)*v=N)
    (row : C=2*a*j) (second : F=2*a*u) (opp : C+F=0) :
    j%r + u%r = r ∧ k%r + v%r = r := by
  have nonzero : (j:ZMod r)*k ≠ 0 := pair.trans_ne pos
  have jn := left_ne_zero_of_mul nonzero
  have kn := right_ne_zero_of_mul nonzero
  have ju : (u:ZMod r) = -j := by
    apply mul_left_cancel₀ unit
    rw [row,second] at opp
    linear_combination opp
  have kv : (v:ZMod r) = -k := by
    apply mul_left_cancel₀ jn
    rw [ju] at other
    linear_combination pair - other
  exact ⟨complementary jn ju, complementary kn kv⟩

/-- C and F are labels for the same pair of weights. The prefix contains
no bad prime. If the order comparison is strict for C then it reverses for F. -/
theorem reverse_label {L : List ℕ} {a C F N : ℤ} {j k u v : ℕ}
    (strict : digits L j < digits L k)
    (good : ∀ r ∈ L, r.Prime ∧ (2:ZMod r)*a ≠ 0 ∧ (N:ZMod r) ≠ 0)
    (rows : ∀ r ∈ L, (j:ZMod r)*k=N ∧ (u:ZMod r)*v=N ∧
        (C:ZMod r)=2*a*j ∧ (F:ZMod r)=2*a*u ∧ (C:ZMod r)+F=0) :
    digits L v < digits L u := by
  apply TiltedOrbits.reverse _ strict
  intro r hr
  obtain ⟨hp,ha,hn⟩ := good r hr
  letI : Fact r.Prime := ⟨hp⟩
  obtain ⟨hj,hu,hc,hf,ho⟩ := rows r hr
  exact local_sign ha hn hj hu hc hf ho

/-- Taking the negative of a unit lane is allowed in the potential
population regardless of which weights are selected by the algorithm. -/
theorem sign_lift {m a t j N C : ℤ}
    (st : m ∣ t*N-a*j^2) (row : m^2 ∣ C*j-(a*j^2+t*N))
    (stride : 12 ∣ a+t*N) (label : 24 ∣ C-(a+t*N)) :
    m ∣ t*N-a*(-j)^2 ∧ m^2 ∣ (-C)*(-j)-(a*(-j)^2+t*N) ∧
    24 ∣ -C-(a+t*N) := by
  rw [neg_sq, neg_mul_neg]
  refine ⟨st,row,?_⟩
  obtain ⟨b,hb⟩ := stride
  obtain ⟨c,hc⟩ := label
  exact ⟨-c-b,by linear_combination -hc - 2*hb⟩

/-- Counting strict records via the disjoint set of their negatives.
The potential population need only contain both sets. -/
theorem half {α : Type*} [DecidableEq α] (actual possible : Finset α)
    (flip : α → α) (inj : Function.Injective flip)
    (inside : actual ⊆ possible) (opposite : ∀ x ∈ actual, flip x ∈ possible)
    (excluded : ∀ x ∈ actual, flip x ∉ actual) :
    2*actual.card ≤ possible.card := by
  have dis : Disjoint actual (actual.image flip) := by
    apply disjoint_left.mpr
    intro x hx ho
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact excluded y hy hx
  have sub : actual ∪ actual.image flip ⊆ possible :=
    union_subset inside (image_subset_iff.mpr opposite)
  have size := card_le_card sub
  rwa [card_union_of_disjoint dis,card_image_of_injective _ inj,←two_mul] at size

/-- A tie on all prefix digits is bounded separately. Each remaining digit
must still be a unit. The estimate charges all possible lifts before merging. -/
theorem tied {B R N : ℕ} (sq : Squarefree B) (rp : 0 < R) (co : Nat.Coprime B R)
    (lanes : Finset ℕ) (size : ∀ j ∈ lanes, j < B*R)
    (unit : ∀ j ∈ lanes, Nat.Coprime j R)
    (root : ∀ j ∈ lanes, j^2 ≡ N [MOD B]) :
    lanes.card ≤ 2^B.primeFactors.card * R.totient := by
  let roots := (range B).filter fun j => j^2 ≡ N [MOD B]
  let code (j : ℕ) := (j%B,j%R)
  have into (j : ℕ) (h : j ∈ lanes) :
      code j ∈ roots ×ˢ RotationSquareClassDensity.units R := by
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt j (Nat.pos_of_ne_zero sq.ne_zero)),?_⟩,?_⟩
    · exact ((Nat.mod_modEq j B).pow 2).trans (root j h)
    · apply RotationSquareClassDensity.mem_units.mpr
      refine ⟨Nat.mod_lt j rp,?_⟩
      change Nat.Coprime (j%R) R
      unfold Nat.Coprime
      rw [(Nat.mod_modEq j R).gcd_eq]
      exact unit j h
  have inj : Set.InjOn code (lanes : Set ℕ) := by
    intro x hx y hy same
    have e : x ≡ y [MOD B*R] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg Prod.fst same,congrArg Prod.snd same⟩
    exact e.eq_of_lt_of_lt (size x hx) (size y hy)
  have h := card_le_card_of_injOn code into inj
  rw [card_product, RotationSquareClassDensity.card_units] at h
  exact h.trans (Nat.mul_le_mul_right _ (rareRows_square_roots _ _ sq))

/-- Clean and exceptional terms share the same outward rounding. Never
halve a previously capped count without accounting for fixed orbits. -/
theorem total {strict bad ties cleanCap badCap fixedCap : ℕ}
    (h : 2*strict ≤ cleanCap) (hb : bad ≤ badCap) (ht : ties ≤ fixedCap) :
    strict+bad+ties ≤ (cleanCap+2*badCap)/2 + fixedCap := by omega

open TiltedPrefix

/-- Number of full CRT periods in the two-sided range including all shifts. -/
abbrev duration : ℕ := 6284644

/-- Each row ends at the indicated failure count. Counts of cells in this
group and records remaining at its start are rounded up in units of 2^360.
The companion driver computes the inputs from the two sign cases. -/
noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(4, 296065, 6488092489237, 1),
   (5, 811568, 211397225553, 5),
   (6, 2304994, 17498321835, 30),
   (7, 5501295, 1233228723, 173),
   (8, 11258774, 78028639, 980),
   (9, 20063505, 4172197, 5667),
   (10, 31507830, 210292, 31902),
   (11, 44024493, 15766, 174574),
   (12, 55161142, 6757, 483435),
   (13, 62380244, 5297, 571332),
   (15, 123904790, 4086, 628465),
   (18, 120764533, 2020, 698294),
   (20, 31550627, 427, 785581),
   (23, 12383747, 108, 897807),
   (26, 1330190, 9, 1047441),
   (29, 76725, 1, 1256929),
   (34, 2430, 1, 1571161),
   (40, 2, 1, 2094882),
   (50, 1, 1, 3142322),
   (56, 1, 1, 6284644)]
  -- END GROUPS

theorem span :
    duration = (2*TiltedUnordered.height+2*period-3)/period ∧
    period*duration < TiltedUnordered.limit := by
  decide +kernel

/-- The arithmetic is checked on the supplied certificate. The Euler
products yielding the group bounds are evaluated by a separate calculation. -/
theorem price :
    validAt duration 0 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 27502736417151325903229694453549987739794321033944854606941650532595965856440118638434892687094977262738515457352774189056 ∧
    10*(chargeAt duration 0 plan * 2^360) < previous ∧
    100*chargeAt duration 0 plan < 69*charge 0 groups := by
  decide +kernel

theorem control :
    2930093*3190001 = 9346999600093 ∧
    digits [11,7,5] 3190001 < digits [11,7,5] 2930093 ∧
    3190001 % 385 = 276 ∧
    83*3190001+61*2930093 = 390144756+24*385^2*15 := by
  decide +kernel

end PrimeFactors.TiltedOrientation
