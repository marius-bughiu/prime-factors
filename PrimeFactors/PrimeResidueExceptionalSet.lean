import PrimeFactors.PrimePairTwistBound
import PrimeFactors.PrimePairCollisionSpectrum

/-! A second-moment estimate for prime residue classes, projected to the square
of an observed product residue. Counts of exceptional classes use uniform
weight on residues. Counts of prime pairs use the finite prime sample. -/

namespace PrimeFactors.PrimeResidueExceptionalSet

open Finset MixedPrefixSample SumResiduePrimePairs PrimePairCollisionSpectrum
open scoped Classical

/-- Residue classes whose count differs from its mean by more than the tolerance. -/
noncomputable def exceptional {G : Type*} [Fintype G] (n : G → ℝ) (μ t : ℝ) : Finset G :=
  univ.filter fun r => t < |n r - μ|

theorem exceptional_energy {G : Type*} [Fintype G] (n : G → ℝ) (μ : ℝ) {t B : ℝ}
    (ht : 0 ≤ t) (energy : ∑ r, (n r - μ)^2 ≤ B^2) :
    ((exceptional n μ t).card : ℝ) * t^2 ≤ B^2 := by
  let E := exceptional n μ t
  calc
    (E.card : ℝ)*t^2 = ∑ _r ∈ E, t^2 := by simp
    _ ≤ ∑ r ∈ E, (n r-μ)^2 := by
      apply sum_le_sum
      intro r hr
      have h : t < |n r-μ| := (mem_filter.mp hr).2
      simpa using (sq_le_sq' (by linarith [abs_nonneg (n r-μ)] : -|n r-μ| ≤ t) h.le)
    _ ≤ ∑ r, (n r-μ)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ E)
      (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := energy

/-- Units which are quadratic residues, or squares of any prescribed set of roots. -/
noncomputable def squares {m : ℕ} (s : Finset (ZMod m)ˣ) : Finset (ZMod m)ˣ :=
  s.image fun r => r^2

private theorem neg_ne {m : ℕ} [Fact m.Prime] (h : (2 : ZMod m) ≠ 0)
    (r : (ZMod m)ˣ) : r ≠ -r := by
  intro eq
  have e : (r : ZMod m) = -(r : ZMod m) := congrArg Units.val eq
  exact (mul_ne_zero h r.ne_zero) (by linear_combination e : 2*(r : ZMod m)=0)

private theorem square_mem {m : ℕ} (E : Finset (ZMod m)ˣ) {s r : (ZMod m)ˣ}
    (hs : s∈E) (sq : s^2=r^2) : r^2∈squares E := mem_image.mpr ⟨s,hs,sq⟩

private theorem good_root_bounds {m : ℕ} [NeZero m] (n : (ZMod m)ˣ → ℝ) (μ t : ℝ)
    (r : (ZMod m)ˣ) (good : r^2 ∉ squares (exceptional n μ t)) :
    |n r-μ| ≤ t ∧ |n (-r)-μ| ≤ t := by
  have root (s : (ZMod m)ˣ) (sq : s^2=r^2) : s ∉ exceptional n μ t :=
    fun hs => good (square_mem (s:=s) (r:=r) _ hs sq)
  have mr := root r rfl
  have minus : (-r)^2 = r^2 := Units.ext (by simp only [Units.val_pow_eq_pow_val,Units.val_neg,neg_sq])
  have mn := root (-r) minus
  simpa only [exceptional,mem_filter,mem_univ,true_and,not_lt] using And.intro mr mn

theorem square_classes {m : ℕ} [Fact m.Prime] (h : (2 : ZMod m) ≠ 0) :
    2*(squares (univ : Finset (ZMod m)ˣ)).card = m.totient := by
  have fiber (a : (ZMod m)ˣ) (ha : a ∈ squares univ) :
      (univ.filter (fun r : (ZMod m)ˣ => r^2=a)).card = 2 := by
    obtain ⟨r,_,rfl⟩ := mem_image.mp ha
    have eq : univ.filter (fun s : (ZMod m)ˣ => s^2=r^2) = {r,-r} := by
      ext s
      simp [Units.sq_eq_sq_iff_eq_or_eq_neg]
    rw [eq,card_pair (neg_ne h r)]
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset (ZMod m)ˣ)
    (squares univ) (fun r => r^2)
  simp only [sum_congr rfl fiber, sum_const, nsmul_eq_mul] at eq
  have all : univ.filter (fun r : (ZMod m)ˣ => r^2∈squares univ) = univ :=
    filter_true_of_mem (fun r hr => mem_image.mpr ⟨r,hr,rfl⟩)
  rw [all,card_univ,ZMod.card_units_eq_totient] at eq
  simpa only [mul_comm] using eq

/-- Chebyshev's inequality in sample-size units. Multiplying by F gives the
exceptional fraction, with denominator F kept explicit. -/
theorem scaled_energy {G : Type*} [Fintype G] (n : G → ℝ) {F H k B : ℝ}
    (f : 0 < F) (kpos : 0 < k) (h : 0 ≤ H)
    (energy : ∑ r, (n r-H/F)^2 ≤ B^2) :
    ((exceptional n (H/F) (H/F/k)).card : ℝ)*H^2 ≤ B^2 * F^2*k^2 := by
  have bound := exceptional_energy n (H/F) (t:=H/F/k) (by positivity) energy
  field_simp [f.ne',kpos.ne'] at bound
  rw [div_div]
  nlinarith only [(div_le_iff₀ (by positivity)).mp bound]

/-- With the sample size and modulus used in the 511-bit example, fewer than
one in 2^231 unit classes differs from the mean by more than one part in 2^120. -/
theorem root_counts {G : Type*} [Fintype G] (n : G → ℝ) {F H : ℝ}
    (f : 0 < F) (fmax : F ≤ 2^511) (h : 5*2^1009 ≤ H)
    (energy : ∑ r, (n r-H/F)^2 ≤ ((2:ℝ)^520)^2) :
    let E := exceptional n (H/F) (H/F/2^120)
    (E.card:ℝ) < 2^280 ∧ 2^231*(E.card:ℝ) < F := by
  let E := exceptional n (H/F) (H/F/2^120)
  have scale := scaled_energy n f (by positivity : 0 < (2:ℝ)^120)
    (le_trans (by positivity) h) energy
  change (E.card:ℝ)*H^2 ≤ _ at scale
  have fscale : F^2 ≤ 2^511*F := by nlinarith only [mul_le_mul_of_nonneg_right fmax f.le]
  have hs : (5*(2:ℝ)^1009)^2 ≤ H^2 := by gcongr
  have hab : (E.card:ℝ)*(5*2^1009)^2 ≤ ((2:ℝ)^520)^2*(2^511*F)*(2^120)^2 := calc
    _ ≤ (E.card:ℝ)*H^2 := by gcongr
    _ ≤ _ := scale.trans (by gcongr)
  have relative : 2^231*(E.card:ℝ) < F := by
    by_contra! bad
    have contra := hab.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bad (by positivity))
        (by positivity)) (by positivity))
    have epos : (0:ℝ)<E.card := by
      by_contra! enon
      norm_num at enon
      rw [enon] at bad
      norm_num at bad
      linarith
    norm_num1 at contra
    linarith
  change (E.card:ℝ) < 2^280 ∧ _
  constructor
  · have := relative.trans_le fmax
    norm_num1 at this ⊢
    linarith
  · exact relative

/-- For every product square, equal-residue pairs come from the two root
classes. The square image of the exceptional set counts a product at most once. -/
theorem square_fraction {m : ℕ} [Fact m.Prime] (h : (2:ZMod m) ≠ 0)
    (E : Finset (ZMod m)ˣ) (root_bound : 2^231*E.card < m.totient) :
    2^230*(squares E).card < (squares (univ : Finset (ZMod m)ˣ)).card := by
  have sc := square_classes h
  have le : (squares E).card ≤ E.card := card_image_le
  omega

/-- All distinct prime pairs in the sample giving the observed product class. -/
noncomputable def productPairs {m : ℕ} (P : Finset ℕ) (a : (ZMod m)ˣ) :=
  (pairs P).filter fun z => (z.1 : ZMod m)*z.2 = a

/-- The numerator in that product class, restricting to equal prime residues. -/
noncomputable def samePairs {m : ℕ} (P : Finset ℕ) (a : (ZMod m)ˣ) :=
  (hits P m).filter fun z => (z.1 : ZMod m)*z.2 = a

private theorem pairs_mem {P : Finset ℕ} {p q : ℕ} :
    (p,q) ∈ pairs P ↔ p∈P ∧ q∈P ∧ p<q := by
  simp only [pairs,mem_filter,mem_offDiag]
  exact ⟨fun ⟨⟨hp,hq,_⟩,lt⟩ => ⟨hp,hq,lt⟩,
    fun ⟨hp,hq,lt⟩ => ⟨⟨hp,hq,lt.ne⟩,lt⟩⟩

/-- Exact numerator, doubled to keep its expression integral. -/
theorem numerator {m : ℕ} [Fact m.Prime] (htwo : (2:ZMod m) ≠ 0)
    (P : Finset ℕ) (r : (ZMod m)ˣ) :
    let bins := fun a : (ZMod m)ˣ => P.filter fun p : ℕ => (p:ZMod m) = a
    2*(samePairs P (r^2)).card =
      (bins r).card*((bins r).card-1) + (bins (-r)).card*((bins (-r)).card-1) := by
  let bins := fun a : (ZMod m)ˣ => P.filter fun p : ℕ => (p:ZMod m) = a
  have disj : Disjoint (pairs (bins r)) (pairs (bins (-r))) := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ hp hn
    have he := (mem_filter.mp (pairs_mem.mp hp).1).2.symm.trans
      (mem_filter.mp (pairs_mem.mp hn).1).2
    exact neg_ne htwo r (Units.ext he)
  have union : samePairs P (r^2) = pairs (bins r) ∪ pairs (bins (-r)) := by
    ext ⟨p,q⟩
    simp only [samePairs,hits,mem_filter,pairs_mem,mem_union,bins, ← ZMod.natCast_eq_natCast_iff',
      Units.val_pow_eq_pow_val, Units.val_neg]
    constructor
    · rintro ⟨⟨⟨hp,hq,lt⟩,eq⟩,prod⟩
      rw [←eq,←pow_two] at prod
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp prod with root | root
      · exact Or.inl ⟨⟨hp,root⟩,⟨hq,eq.symm.trans root⟩,lt⟩
      · exact Or.inr ⟨⟨hp,root⟩,⟨hq,eq.symm.trans root⟩,lt⟩
    · rintro (⟨⟨hp,ep⟩,⟨hq,eq⟩,lt⟩ | ⟨⟨hp,ep⟩,⟨hq,eq⟩,lt⟩)
      all_goals exact ⟨⟨⟨hp,hq,lt⟩,ep.trans eq.symm⟩,by rw [ep,eq]; ring⟩
  change 2*(samePairs P (r^2)).card = _
  rw [union,card_union_of_disjoint disj,Nat.mul_add,pairs_card,pairs_card]

/-- For each product class the centered convolution is bounded by the whole
variance. The permutation r ↦ a/r preserves the second moment. -/
theorem convolution_bound {G : Type*} [CommGroup G] [Fintype G] (n : G → ℝ)
    (a : G) {μ B : ℝ} (center : ∑ r, (n r - μ) = 0)
    (variance : ∑ r, (n r-μ)^2 ≤ B^2) :
    |(∑ r, n r*n (a/r)) - (Fintype.card G : ℝ)*μ^2| ≤ B^2 := by
  let d := fun r => n r - μ
  let e := Equiv.divLeft a
  have sp := e.sum_comp d
  have qp := e.sum_comp (fun r => (d r)^2)
  change ∑ r, d (a/r) = ∑ r, d r at sp
  change ∑ r, (d (a/r))^2 = ∑ r, (d r)^2 at qp
  have diff : (∑ r, n r*n (a/r)) - (Fintype.card G : ℝ)*μ^2 =
      ∑ r, d r*d (a/r) := by
    have eq : (∑ r, n r*n (a/r)) =
        ∑ r, (d r*d (a/r) + μ*d r + μ*d (a/r) + μ^2) := by
      apply sum_congr rfl
      intro r _
      simp only [d]
      ring
    rw [eq]
    simp only [sum_add_distrib,← mul_sum,sp,show ∑ r, d r = 0 from center,mul_zero,add_zero,
      sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [diff,abs_le]
  have point (sgn : ℝ) (hs : sgn^2=1) : ∑ r, (2*sgn)*(d r*d (a/r)) ≤
      ∑ r, ((d r)^2 + (d (a/r))^2) := by
    apply sum_le_sum
    intro r _
    nlinarith only [sq_nonneg (d r-sgn*d (a/r)),congrArg (fun z => z*(d (a/r))^2) hs]
  have low := point (-1) (by norm_num)
  have high := point 1 (by norm_num)
  simp only [← mul_sum,sum_add_distrib,qp] at low high
  change ∑ r, (d r)^2 ≤ B^2 at variance
  constructor <;> linarith only [low,high,variance]

private noncomputable def ordered {m : ℕ} (P : Finset ℕ) (a : (ZMod m)ˣ) :=
  (P ×ˢ P).filter fun z => (z.1:ZMod m)*z.2=a

private noncomputable def unitClass (m p : ℕ) : (ZMod m)ˣ :=
  if h : p.Coprime m then ZMod.unitOfCoprime p h else 1

private theorem unitClass_coe {m p : ℕ} (h : m.Coprime p) :
    (unitClass m p : ZMod m) = p := by
  unfold unitClass
  rw [dif_pos h.symm,ZMod.coe_unitOfCoprime]

private theorem ordered_convolution {m : ℕ} [NeZero m] (P : Finset ℕ)
    (unit : ∀ p∈P, m.Coprime p) (a : (ZMod m)ˣ) :
    (ordered P a).card = ∑ r, classSize P r * classSize P (a/r) := by
  have eq := sum_card_fiberwise_eq_card_filter (ordered P a) (univ : Finset (ZMod m)ˣ)
    (fun z => unitClass m z.1)
  rw [filter_true_of_mem (fun _ _ => mem_univ _) ] at eq
  rw [← eq]
  apply sum_congr rfl
  intro r _
  rw [classSize,classSize,←card_product]
  congr 1
  ext ⟨p,q⟩
  simp only [ordered,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨hp,hq⟩,prod⟩,cr⟩
    have ep : (p:ZMod m) = r := (unitClass_coe (unit p hp)).symm.trans (congrArg Units.val cr)
    have eq : unitClass m q * r = a := by
      apply Units.ext
      rw [Units.val_mul,unitClass_coe (unit q hq),←ep,mul_comm,prod]
    exact ⟨⟨hp,ep⟩,hq,(unitClass_coe (unit q hq)).symm.trans
      (congrArg Units.val (eq_div_iff_mul_eq'.mpr eq))⟩
  · rintro ⟨⟨hp,ep⟩,hq,eq⟩
    refine ⟨⟨⟨hp,hq⟩,?_⟩,Units.ext ((unitClass_coe (unit p hp)).trans ep)⟩
    rw [ep,eq,←Units.val_mul,mul_div_cancel]

private theorem ordered_split {m : ℕ} (P : Finset ℕ) (a : (ZMod m)ˣ) :
    ∃ d ≤ P.card, (ordered P a).card = 2*(productPairs P a).card+d := by
  let S := ordered P a
  let lo := fun z : ℕ×ℕ => z.1<z.2
  let eq := fun z : ℕ×ℕ => z.1=z.2
  have swap {p q : ℕ} : (p,q)∈S ↔ (q,p)∈S := by
    simp [S,ordered,and_comm,mul_comm]
  have left : S.filter lo = productPairs P a := by
    ext ⟨p,q⟩
    simp only [lo,S,ordered,productPairs,mem_filter,mem_product,pairs_mem]
    tauto
  have diag : (S.filter eq).card ≤ P.card := by
    rw [←diag_card P]
    apply card_le_card
    rintro ⟨p,q⟩ hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    exact mem_diag.mpr ⟨(mem_product.mp (mem_filter.mp h).1).1,e⟩
  refine ⟨(S.filter eq).card,diag,?_⟩
  have hi : (S.filter fun z => z.2<z.1).card = (S.filter lo).card := by
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨p,q⟩ hz
      exact mem_filter.mpr ⟨swap.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    · rintro ⟨p,q⟩ hz
      exact mem_filter.mpr ⟨swap.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    all_goals intro _ _; rfl
  have first := filter_card_add_filter_neg_card_eq_card (s:=S) lo
  have second := filter_card_add_filter_neg_card_eq_card (s:=S.filter fun z => ¬lo z) eq
  have d : (S.filter (fun z => ¬lo z)).filter eq = S.filter eq := by
    ext ⟨p,q⟩
    simp only [mem_filter,lo,eq]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have g : (S.filter (fun z => ¬lo z)).filter (fun z => ¬eq z) = S.filter (fun z => z.2<z.1) := by
    ext ⟨p,q⟩
    simp only [mem_filter,lo,eq]
    exact ⟨fun h => ⟨h.1.1,by omega⟩, fun h => ⟨⟨h.1,by omega⟩,by omega⟩⟩
  rw [d,g,hi] at second
  rw [←left]
  change S.card = _
  omega

/-- A nonsquare observed product cannot arise from equal unit residues. -/
theorem nonsquare_numerator {m : ℕ} [NeZero m] (P : Finset ℕ) (unit : ∀ p∈P, m.Coprime p)
    (a : (ZMod m)ˣ) (ns : a ∉ squares univ) : samePairs P a = ∅ := by
  apply eq_empty_of_forall_not_mem
  rintro ⟨p,q⟩ hz
  obtain ⟨hit,prod⟩ := mem_filter.mp hz
  obtain ⟨pair,modEq⟩ := mem_filter.mp hit
  have hp := (pairs_mem.mp pair).1
  let r := unitClass m p
  apply ns (mem_image.mpr ⟨r,mem_univ _,?_⟩)
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,pow_two,show (r:ZMod m) = p from unitClass_coe (unit p hp)]
  rwa [←(ZMod.natCast_eq_natCast_iff' ..).mpr modEq] at prod

/-- Every observed unit product, including a nonsquare, has a separately
controlled denominator. Removing repeated primes costs at most the sample size. -/
theorem denominator_bound {m : ℕ} [NeZero m] (P : Finset ℕ)
    (unit : ∀ p∈P, m.Coprime p) (a : (ZMod m)ˣ) {B : ℝ}
    (variance : ∑ r : (ZMod m)ˣ, ((classSize P r:ℝ) - (P.card:ℝ)/m.totient)^2 ≤ B^2) :
    |2*((productPairs P a).card:ℝ) - (P.card:ℝ)^2/m.totient| ≤ B^2+P.card := by
  let F : ℝ := m.totient
  let H : ℝ := P.card
  let n := fun r : (ZMod m)ˣ => (classSize P r:ℝ)
  have fp : 0 < F := by dsimp [F]; exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have center : ∑ r, (n r-H/F) = 0 := by
    have total := class_total P unit
    rw [sum_sub_distrib,show ∑ r, n r = H by dsimp [n,H]; exact_mod_cast total]
    simp only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul]
    change H-F*(H/F) = 0
    field_simp
  have bound := convolution_bound n a center variance
  have conv : (∑ r, n r*n (a/r)) = ((ordered P a).card:ℝ) := by
    dsimp [n]
    exact_mod_cast (ordered_convolution P unit a).symm
  rw [conv,ZMod.card_units_eq_totient] at bound
  change |((ordered P a).card:ℝ) - F*(H/F)^2| ≤ B^2 at bound
  rw [show F*(H/F)^2 = H^2/F by field_simp; ring] at bound
  obtain ⟨d,small,split⟩ := ordered_split P a
  have split' : ((ordered P a).card:ℝ) = 2*((productPairs P a).card:ℝ)+d := by exact_mod_cast split
  have sd : (d:ℝ) ≤ H := by dsimp [H]; exact_mod_cast small
  rw [split',abs_le] at bound
  rw [abs_le]
  change -(B^2+H) ≤ 2*_ - H^2/F ∧ 2*_ - H^2/F ≤ B^2+H
  have hpos : 0 ≤ H := Nat.cast_nonneg _
  constructor <;> linarith only [bound.1,bound.2,sd,hpos,Nat.cast_nonneg (α:=ℝ) d]

private theorem normalize_denominator {F H z : ℝ} (f : 0 < F) (fmax : F ≤ 2^511)
    (h : 5*2^1009 ≤ H) (bound : |z-H^2/F| ≤ ((2:ℝ)^520)^2+H) :
    2^471*|z-H^2/F| < H^2/F := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) h
  have hs : ((5:ℝ)*2^1009)^2 ≤ H^2 := by gcongr
  have small : 4*2^471*((2:ℝ)^520)^2*F < 3*H^2 := calc
    _ ≤ 4*2^471*((2:ℝ)^520)^2*2^511 := by gcongr
    _ < 3*((5:ℝ)*2^1009)^2 := by norm_num1
    _ ≤ _ := by gcongr
  have tiny : 4*2^471*F < H := calc
    _ ≤ 4*(2:ℝ)^471*2^511 := by gcongr
    _ < 5*(2:ℝ)^1009 := by norm_num1
    _ ≤ _ := h
  apply (lt_div_iff₀ f).mpr
  have prod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by positivity : 0≤(2:ℝ)^471)) f.le
  nlinarith only [prod,small,mul_lt_mul_of_pos_right tiny hp]

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192
attribute [local irreducible] upperPrimes primes eligible

open private PrimeFactors.SumResiduePrimePairs.units from PrimeFactors.SumResiduePrimePairs

private theorem sample_units (p : ℕ) (hp : p∈upperPrimes) : modulus.Coprime p :=
  PrimeFactors.SumResiduePrimePairs.units modulus_prime.pos (by decide +kernel) p hp

local instance : Fact modulus.Prime := ⟨modulus_prime⟩

private theorem sample_modulus :
    0 < (modulus.totient:ℝ) ∧ (modulus.totient:ℝ) ≤ 2^511 ∧
      5*2^1009 ≤ (upperPrimes.card:ℝ) := by
  rw [Nat.totient_prime modulus_prime]
  constructor
  · exact_mod_cast (by decide +kernel : 0 < modulus-1)
  · constructor
    · exact_mod_cast (by decide +kernel : modulus-1 ≤ 2^511)
    · exact_mod_cast (Nat.le_of_lt (Nat.lt_trans (Nat.lt_add_one _) supply))

private theorem cast_predecessor_product (n : ℕ) :
    ((n*(n-1):ℕ):ℝ) = (n:ℝ)*((n:ℝ)-1) := by
  cases n <;> simp

/-- Real-valued doubled numerator for use with the two variance bounds. -/
theorem sample_numerator (r : (ZMod modulus)ˣ) :
    let x := (classSize upperPrimes r:ℝ)
    let y := (classSize upperPrimes (-r):ℝ)
    2*((samePairs upperPrimes (r^2)).card:ℝ) = x*(x-1)+y*(y-1) := by
  let x := classSize upperPrimes r
  let y := classSize upperPrimes (-r)
  have eq : 2*(samePairs upperPrimes (r^2)).card = x*(x-1)+y*(y-1) :=
    numerator (by decide +kernel) upperPrimes r
  change 2*((samePairs upperPrimes (r^2)).card:ℝ) = (x:ℝ)*((x:ℝ)-1)+(y:ℝ)*((y:ℝ)-1)
  rw [←cast_predecessor_product,←cast_predecessor_product,←Nat.cast_add,←eq]
  simp

/-- The sole analytic input is the stated interval character estimate. -/
theorem sample_variance (input : PrimePairTwistBound.LeeThetaInput) :
    ∑ r : (ZMod modulus)ˣ,
      ((classSize upperPrimes r:ℝ) - (upperPrimes.card:ℝ)/modulus.totient)^2 ≤ ((2:ℝ)^520)^2 :=
  class_variance_bound upperPrimes sample_units (by positivity)
    (PrimePairTwistBound.upper_prime_twist input)

/-- Root classes outside a relative tolerance of one part in 2^120. -/
noncomputable def sampleRoots : Finset (ZMod modulus)ˣ :=
  let μ := (upperPrimes.card:ℝ)/modulus.totient
  exceptional (fun r : (ZMod modulus)ˣ => (classSize upperPrimes r:ℝ)) μ (μ/2^120)

theorem sample_exceptional (input : PrimePairTwistBound.LeeThetaInput) :
    sampleRoots.card < 2^280 ∧ 2^231*sampleRoots.card < modulus.totient ∧
    2^230*(squares sampleRoots).card < (squares (univ : Finset (ZMod modulus)ˣ)).card := by
  obtain ⟨f,fmax,h⟩ := sample_modulus
  obtain ⟨count,fraction⟩ := root_counts _ f fmax h (sample_variance input)
  change (sampleRoots.card:ℝ)<_ at count
  change 2^231*(sampleRoots.card:ℝ)<_ at fraction
  have bound : 2^231*sampleRoots.card < modulus.totient := by exact_mod_cast fraction
  exact ⟨by exact_mod_cast count,bound,square_fraction (by decide +kernel) _ bound⟩

/-- Outside the exceptional square images, both roots satisfy the tolerance. -/
theorem good_roots (r : (ZMod modulus)ˣ) (good : r^2 ∉ squares sampleRoots) :
    let μ := (upperPrimes.card:ℝ)/modulus.totient
    |(classSize upperPrimes r:ℝ)-μ| ≤ μ/2^120 ∧
      |(classSize upperPrimes (-r):ℝ)-μ| ≤ μ/2^120 :=
  @good_root_bounds modulus _ (fun s : (ZMod modulus)ˣ => (classSize upperPrimes s:ℝ))
    ((upperPrimes.card:ℝ)/modulus.totient) (((upperPrimes.card:ℝ)/modulus.totient)/2^120) r good

/-- Every observable unit product has almost the same total number of distinct
sample pairs. This is uniform, including the exceptional square classes. -/
theorem sample_denominator (input : PrimePairTwistBound.LeeThetaInput) (a : (ZMod modulus)ˣ) :
    let v := (upperPrimes.card:ℝ)^2/modulus.totient
    2^471*|2*((productPairs upperPrimes a).card:ℝ)-v| < v :=
  normalize_denominator sample_modulus.1 sample_modulus.2.1 sample_modulus.2.2
    (denominator_bound upperPrimes sample_units a (sample_variance input))

end PrimeFactors.PrimeResidueExceptionalSet
