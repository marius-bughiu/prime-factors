import PrimeFactors.OddPrefixRationalBaseline
import PrimeFactors.OddPrefixSmallRationalProducts

/-! # Identifying two candidate rows in a reduced rational box -/

namespace PrimeFactors.OddPrefixRationalBox

open Finset OddPrefixRationalWrap OddPrefixRationalPeriods OddPrefixFirstWrap OddPrefixShiftKernel

/-- Only three distinct positive integral labels with numerators at most
three are available when the common scale is one. -/
private theorem integral_case {d : ℕ} [Fact d.Prime] (xs : Fin 4→U d) (labels : Fin 4→Fraction)
    (fits : ∀ i,Fits 1 (xs i) (labels i)) (unique : Function.Injective labels)
    (small : ∀ i,(labels i).num≤3) : False := by
  have den (i : Fin 4) : (labels i).den=1 := Nat.dvd_one.mp (fits i).divides
  have pos (i : Fin 4) : 0<(labels i).num := by
    obtain ⟨y,h,_⟩:=(fits i).lift
    rw [den,Nat.cast_one,one_mul] at h
    by_contra! no
    apply y.ne_zero
    rw [h,show (labels i).num=0 by omega,Nat.cast_zero]
  let n (i : Fin 4) : Fin 3:=⟨(labels i).num-1,by have:=small i; omega⟩
  have inj : Function.Injective n := by
    intro i j eq
    have eq':=congrArg Fin.val eq
    change (labels i).num-1=(labels j).num-1 at eq'
    have ni : (labels i).num=(labels j).num := by have:=pos i; have:=pos j; omega
    apply unique
    have di:=(den i).trans (den j).symm
    cases a:labels i; cases b:labels j; simp only [a,b] at ni di; congr
  have card:=Fintype.card_le_of_injective n inj
  norm_num at card

/-- Low numerators have no first-third ambiguity when all 2s phases fit
before their first wrap. -/
theorem identify_small {d s : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 0<s) (cop : s.Coprime d)
    {a b c e : U d} (pr : a*b=c*e) (room : 6*s<d)
    (small : ∀ i : Fin 4,(canonical s (![a,b,c,e] i)).num≤3)
    (read : ∀ j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  by_contra distinct
  let xs : Fin 4→U d:=![a,b,c,e]
  let labels i:=canonical s (xs i)
  have fits (i : Fin 4) : Fits s (xs i) (labels i) := canonical_fits sp cop _
  have unique : Function.Injective labels:=canonical_injective odd sp cop pr read distinct
  by_cases large : 11<d
  · have sites : 2*s≤ThirdGridFlatProfiles.cutoff d := by dsimp [ThirdGridFlatProfiles.cutoff]; omega
    have before (i : Fin 4) : 2*s*(labels i).num<d :=
      (Nat.mul_le_mul_left _ (small i)).trans_lt (by omega)
    have zero (t : ℕ) : ∑ i,wave (labels i).num (labels i).den t=0 :=
      OddPrefixRationalBaseline.canonical_waves odd sp cop sites before read t
    exact OddPrefixSmallRationalProducts.impossible large cop xs labels fits unique small
      (OddPrefixRationalBaseline.even_fibers sp xs labels fits (by decide) zero) zero pr
  · exact integral_case xs labels (fun i=>(show s=1 by omega) ▸ fits i) unique small

/-- At scale s the folded residues of the four supplied endings give four
reduced fractions. Their numerator upper bound need not be attained.
For numerators at most three, the conclusion requires only 6s<d. -/
theorem identify_box {d s M : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 0<s) (cop : s.Coprime d)
    {a b c e : U d} (pr : a*b=c*e) (room : 6*s<d)
    (box : M≤3 ∨ 2*s*M^2≤d)
    (upper : ∀ i : Fin 4,(canonical s (![a,b,c,e] i)).num≤M)
    (read : ∀ j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  classical
  let n (i : Fin 4):=(canonical s (![a,b,c,e] i)).num
  obtain ⟨i,_,top⟩:=exists_max_image univ n univ_nonempty
  have le (k : Fin 4) : n k≤n i :=top k (mem_univ k)
  by_cases tiny : n i≤3
  · exact identify_small odd sp cop pr room (fun k=>(le k).trans tiny) read
  · have bound:=upper i
    change n i≤M at bound
    have wide : 2*s*M^2≤d := box.resolve_left (by omega)
    exact OddPrefixRationalWrap.identify odd sp cop pr
      ((Nat.mul_le_mul_left (2*s) (Nat.pow_le_pow_left bound 2)).trans wide)
      (by omega : 4≤n i) le ⟨i,rfl⟩ read

open OddPrefixQuarterCollision (measured)
open private PrimeFactors.OddPrefixQuarterCollision.floors from PrimeFactors.OddPrefixQuarterCollision

/-- Two chosen products of 18-bit primes with the same public remainder.
Their actual inclusive prefix parities first disagree at site 159. -/
theorem measured_control :
    252617*252949=63899217533 ∧ 216431*220147=47646635357 ∧
    63899217533%4058=1693 ∧ 47646635357%4058=1693 ∧
    (∀j : Fin 159, measured 2029 63899217533 j=measured 2029 47646635357 j) ∧
    measured 2029 63899217533 147=1 ∧ measured 2029 47646635357 147=1 ∧
    measured 2029 63899217533 159=0 ∧ measured 2029 47646635357 159=1 ∧
    159*63899217533/2029=5007380772 ∧ 159*47646635357/2029=3733767876 := by
  have l (j : ℕ) : measured 2029 63899217533 j=
      PrimeFactors.OddPrefixQuarterCollision.floors 252617 252949 2029 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=252617) (q:=252949)
      (by norm_num) (by norm_num) (by decide) j 2029
  have r (j : ℕ) : measured 2029 47646635357 j=
      PrimeFactors.OddPrefixQuarterCollision.floors 216431 220147 2029 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=216431) (q:=220147)
      (by norm_num) (by norm_num) (by decide) j 2029
  simp only [l,r]
  decide +kernel

end PrimeFactors.OddPrefixRationalBox
