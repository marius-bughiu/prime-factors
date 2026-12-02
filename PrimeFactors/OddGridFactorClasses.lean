import PrimeFactors.OddGridProfileMultiplicity
import PrimeFactors.OddPrimePrefixRecovery

/-! # Candidate factor endings from supplied odd-grid readings

The public byte or other power-of-two modulus is unnecessary here. The
input is the product remainder modulo twice the odd width and the inclusive
prefix parities at positive numerators up to half that width. -/

namespace PrimeFactors.OddGridFactorClasses

open Finset OddGridProfileMultiplicity JacobiEighthParity
open scoped Classical
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

variable {d : ℕ} [NeZero d]

/-- r is the public product unit modulo d, and r₂ is the product remainder
modulo 2d. The bits argument supplies one reading at each required site. -/
noncomputable def possible (r : U d) (r₂ : ℕ) (bits : ℕ→ZMod 2) : Finset (U d) :=
  univ.filter fun c => ∀ j ∈ Icc 1 (d/2),
    word c (r/c) (j:ZMod d) = bits j - (j*r₂/d:ℕ) - (j/d:ℕ)

private theorem from_reading {p q : ℕ} (od : Odd d) (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : Odd p) (qo : Odd q) (pu : p.Coprime d) (qu : q.Coprime d) (j : ℕ) :
    word (ZMod.unitOfCoprime p pu) (ZMod.unitOfCoprime q qu) (j:ZMod d) =
      (characterSum (p*q) (j*(p*q)/d):ZMod 2) - (j*((p*q)%(d*2))/d:ℕ) - (j/d:ℕ) := by
  have f := PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit
    (d:=d) (a:=p*q) (Nat.mod_modEq (p*q) (d*2)).symm j
  rw [←f,FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne]
  unfold word
  have z : (j:ZMod 2)+j=0 := by rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
  linear_combination OddPrimePrefixRecovery.floor_column od po pu j +
    OddPrimePrefixRecovery.floor_column od qo qu j + z

/-- The public decoder returns precisely the candidate set counted by the
odd-grid multiplicity theorem. The true two endings enter its proof only. -/
theorem actual {p q : ℕ} (od : Odd d) (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (pu : p.Coprime d) (qu : q.Coprime d) :
    let a := ZMod.unitOfCoprime p pu
    let b := ZMod.unitOfCoprime q qu
    possible (a*b) ((p*q)%(d*2)) (fun j => (characterSum (p*q) (j*(p*q)/d):ZMod 2)) =
      candidates a b := by
  dsimp only
  let a := ZMod.unitOfCoprime p pu
  let b := ZMod.unitOfCoprime q qu
  ext c
  simp only [possible,candidates,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    funext j
    apply OddPrimePrefixRecovery.complete od
    intro i pos cap
    exact (from_reading od pp qp ne po qo pu qu i).trans (h i (mem_Icc.mpr ⟨pos,cap⟩)).symm
  · intro h i _
    exact (congrFun h (i:ZMod d)).symm.trans (from_reading od pp qp ne po qo pu qu i)

/-- Odd natural representative modulo 2d of a unit ending modulo odd d. -/
noncomputable def oddLift (x : U d) : ℕ :=
  if x.val.val%2=1 then x.val.val else x.val.val+d

private theorem lift_mod (x : U d) : oddLift x % d=x.val.val := by
  unfold oddLift
  split <;> simp [Nat.mod_eq_of_lt x.val.val_lt]

private theorem lift_bound (x : U d) : oddLift x < d*2 := by
  have size := x.val.val_lt
  unfold oddLift
  split <;> omega

theorem oddLift_eq {n : ℕ} (od : Odd d) (odd : Odd n) (unit : n.Coprime d) :
    oddLift (ZMod.unitOfCoprime n unit)=n%(d*2) := by
  let x := ZMod.unitOfCoprime n unit
  have rd : oddLift x ≡ n [MOD d] := by
    change oddLift x % d=n%d
    rw [lift_mod]
    simp [x]
  have lo : oddLift x%2=1 := by
    have := Nat.odd_iff.mp od
    unfold oddLift
    split <;> omega
  have agree := (Nat.modEq_and_modEq_iff_modEq_mul od.coprime_two_right).mp
    ⟨rd,lo.trans (Nat.odd_iff.mp odd).symm⟩
  exact (Nat.mod_eq_of_lt (lift_bound x)).symm.trans agree

/-- In a block of 2d consecutive trial integers there is one position for
each surviving odd ending, whatever the starting phase of the block. -/
theorem positions_per_block (S : Finset (U d)) (start : ℕ) :
    ((Ico start (start+d*2)).filter fun n => n%(d*2) ∈ S.image oddLift).card=S.card := by
  classical
  let T:=S.image oddLift
  have inside {i : ℕ} (h : i∈T) : i<d*2 := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact lift_bound x
  have range_eq : (range (d*2)).filter (fun n => n%(d*2)∈T)=T := by
    ext i
    simp only [mem_filter,mem_range]
    constructor
    · rintro ⟨lo,hit⟩
      rwa [Nat.mod_eq_of_lt lo] at hit
    · intro hi
      exact ⟨inside hi,by simpa only [Nat.mod_eq_of_lt (inside hi)] using hi⟩
  rw [Nat.filter_Ico_card_eq_of_periodic start (d*2) (fun n => n%(d*2)∈T) (by intro n; simp),
    Nat.count_eq_card_filter_range,range_eq]
  apply card_image_of_injective
  intro x y heq
  exact Units.ext (ZMod.val_injective _ (by simpa only [lift_mod] using congrArg (·%d) heq))

end PrimeFactors.OddGridFactorClasses
