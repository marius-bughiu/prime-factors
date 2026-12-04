import PrimeFactors.DedekindScoreFibers
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-! Count mixed fractional Dedekind-score collisions at a prescribed cyclic lag. -/
namespace PrimeFactors.DedekindLagCounts

open Finset DedekindLaneRanking
open scoped Classical

/-- A nontrivial fractional collision at a lag, with the global inverse
and identical-argument possibilities excluded. -/
def mixed {R : Type*} [CommRing R] (h a : R) : Prop :=
  IsUnit a ∧ IsUnit (a+h) ∧ h≠0 ∧ a*(a+h)-1≠0 ∧ h*(a*(a+h)-1)=0

theorem score {a h n : ℕ} (pos : 0<n) (ua : a.Coprime n) (ub : (a+h).Coprime n)
    (distinct : (h:ZMod n)≠0) (different : (a:ZMod n)*(a+h)≠1) :
    mixed (h:ZMod n) a ↔ Int.fract (DedekindLaneRanking.score a n) =
      Int.fract (DedekindLaneRanking.score (a+h) n) := by
  rw [DedekindScoreFibers.fraction_iff_product pos ua ub]
  have aa := (ZMod.isUnit_iff_coprime a n).mpr ua
  have bb := (ZMod.isUnit_iff_coprime (a+h) n).mpr ub
  simp [mixed,aa,Nat.cast_add] at bb ⊢
  simp [bb,distinct,different,sub_eq_zero]

theorem unit_lag {n : ℕ} (h a : ZMod n) (unit : IsUnit h) : ¬mixed h a := by
  rintro ⟨_,_,_,nonzero,zero⟩
  exact nonzero (unit.mul_left_cancel (zero.trans (mul_zero h).symm))

private theorem mapped {R T : Type*} [CommRing R] [CommRing T] (e : R ≃+* T) (h a : R) :
    mixed (e h) (e a) ↔ mixed h a := by
  have elem : e a*(e a+e h)-1=e (a*(a+h)-1) := by simp
  have zero (u : R) : e u=0 ↔ u=0 :=
    ⟨fun z => e.injective (z.trans e.map_zero.symm),fun z => z ▸ e.map_zero⟩
  unfold mixed
  rw [elem]
  simp only [←map_mul,←map_add,isUnit_map_iff,ne_eq,zero]

private theorem split {P Q : Type*} [Field P] [Field Q] (x : P) (y t : Q) (live : t≠0) :
    mixed (0,t) (x,y) ↔ (x≠0 ∧ x^2≠1) ∧ y*(y+t)=1 := by
  simp only [mixed,Prod.isUnit_iff,Prod.fst_add,Prod.snd_add,Prod.fst_mul,Prod.snd_mul,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_one,Prod.snd_one,Prod.fst_zero,Prod.snd_zero,
    Prod.ext_iff,not_and,zero_mul,add_zero,isUnit_iff_ne_zero,
    mul_eq_zero,live,false_or,sub_eq_zero,true_implies,ne_eq,pow_two,not_false_eq_true,
    not_true_eq_false,implies_true,true_and]
  constructor
  · tauto
  · rintro ⟨⟨nz,ninv⟩,eq⟩
    have left : y≠0 := by intro z; simp [z] at eq
    have right : y+t≠0 := by intro z; simp [z] at eq
    tauto

private theorem coordinates {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (ph : p∣h) (qh : ¬q∣h) (a : ZMod (p*q)) :
    let b := ZMod.chineseRemainder cop a
    mixed (h:ZMod (p*q)) a ↔ (b.1≠0 ∧ b.1^2≠1) ∧ b.2*(b.2+h)=1 := by
  let e := ZMod.chineseRemainder cop
  have eq : e (h:ZMod (p*q))=(0,(h:ZMod q)) := by
    rw [map_natCast]
    exact Prod.ext ((ZMod.natCast_zmod_eq_zero_iff_dvd h p).mpr ph) rfl
  change mixed (h:ZMod (p*q)) a ↔ _
  rw [←mapped e,eq]
  exact split _ _ _ (fun z => qh ((ZMod.natCast_zmod_eq_zero_iff_dvd h q).mp z))

/-- The nonmatching coordinate is free except for 0 and the signs of 1.
The other coordinate satisfies one quadratic equation. -/
theorem count_product {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (ph : p∣h) (qh : ¬q∣h) :
    Nat.card {a : ZMod (p*q) // mixed (h:ZMod (p*q)) a} =
      Nat.card {x : ZMod p // x≠0 ∧ x^2≠1} *
      Nat.card {y : ZMod q // y*(y+h)=1} := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.trans ?_ Equiv.subtypeProdEquivProd
  apply (ZMod.chineseRemainder cop).toEquiv.subtypeEquiv
  exact coordinates cop ph qh

/-- Any such collision forces the discriminant to be a square at the other prime. -/
theorem square_of_mixed {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (ph : p∣h) (qh : ¬q∣h) {a : ZMod (p*q)} (hit : mixed (h:ZMod (p*q)) a) :
    IsSquare ((h:ZMod q)^2+4) := by
  let y := (ZMod.chineseRemainder cop a).2
  have eq : y*(y+h)=1 := ((coordinates cop ph qh a).mp hit).2
  exact ⟨2*y+h,by linear_combination -4*eq⟩

private theorem free_count {p : ℕ} [Fact p.Prime] (odd : p≠2) :
    Nat.card {x : ZMod p // x≠0 ∧ x^2≠1} = p-3 := by
  have two : (2 : ZMod p)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  have diff : (-1:ZMod p)≠1 := by intro e; apply two; linear_combination -e
  have f : (univ.filter (fun x : ZMod p => x≠0 ∧ x^2≠1)) =
      univ \ ({0,1,-1} : Finset (ZMod p)) := by ext x; simp [sq_eq_one_iff]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,f,card_sdiff (subset_univ _)]
  simp [diff,Ne.symm diff,ZMod.card]

private theorem quadratic_count {q : ℕ} [Fact q.Prime] (odd : q≠2) (t : ZMod q) :
    (Nat.card {y : ZMod q // y*(y+t)=1} : ℤ)=quadraticChar (ZMod q) (t^2+4)+1 := by
  have two : (2:ZMod q)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  let e := (Equiv.mulLeft₀ (2:ZMod q) two).trans (Equiv.addRight t)
  have E : {y : ZMod q // y*(y+t)=1} ≃ {z : ZMod q // z^2=t^2+4} := by
    apply e.subtypeEquiv
    intro y
    change y*(y+t)=1 ↔ (2*y+t)^2=t^2+4
    constructor
    · intro h
      linear_combination 4*h
    · intro h
      apply mul_left_cancel₀ (mul_ne_zero two two)
      linear_combination h
  rw [Nat.card_congr E]
  simpa only [Set.toFinset_card,Nat.card_eq_fintype_card] using
    quadraticChar_card_sqrts (F:=ZMod q) (by rwa [ZMod.ringChar_zmod_n]) (t^2+4)

/-- Exact number of mixed starting numerators at a prescribed cyclic lag. -/
theorem count {p q h : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (op : p≠2) (oq : q≠2) (ph : p∣h) (qh : ¬q∣h) :
    (Nat.card {a : ZMod (p*q) // mixed (h:ZMod (p*q)) a} : ℤ) =
      (p-3:ℕ)*(quadraticChar (ZMod q) ((h:ZMod q)^2+4)+1) := by
  rw [count_product cop ph qh,free_count op,Nat.cast_mul,quadratic_count oq]

end PrimeFactors.DedekindLagCounts
