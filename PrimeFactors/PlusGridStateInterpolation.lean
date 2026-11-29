import PrimeFactors.PlusGridOrbitCapacity
import PrimeFactors.PlusGridAffineCoordinates
import PrimeFactors.AffineWordInterpolation

/-! # Affine checks on the actual admissible residue states

Every unrestricted odd input with a specified product residue has the
coordinate word of an actual oriented unordered modular state. The full
word is supplied to the affine parities; their existence is finite linear
algebra and does not evaluate any input observation. -/

namespace PrimeFactors.PlusGridStateInterpolation

open Finset FactorOrbitGuessRanks PlusGridOrbitCapacity PlusGridAffineSpan
open PlusGridAffineCoordinates AffineWordInterpolation
open private PrimeFactors.PlusGridParityKernel.orientation from PrimeFactors.PlusGridParityKernel
open private PrimeFactors.PlusGridOrbitCapacity.state_label from PrimeFactors.PlusGridOrbitCapacity
open private PrimeFactors.PlusGridOrbitCapacity.partners_mod from PrimeFactors.PlusGridOrbitCapacity
open scoped Classical

abbrev Unit (d : ℕ) := (ZMod (2^(d+3)))ˣ
abbrev State (d : ℕ) (u : Unit d) := (states (divides d) u : Type)

private noncomputable def first {d : ℕ} {u : Unit d} (s : State d u) : Unit d :=
  Classical.choose s.val.property

private theorem first_label {d : ℕ} {u : Unit d} (s : State d u) : label u (first s)=s.val :=
  Subtype.ext (Classical.choose_spec s.val.property)

/-- Choose either representative of the unordered state and take its word. -/
noncomputable def stateWord (d : ℕ) (u : Unit d) (s : State d u) : Word (2^d) :=
  word d (first s).val.val (u/(first s)).val.val

private theorem swap_word (d p q : ℕ) : word d p q=word d q p := by
  funext i
  simp only [word,PlusGridAffineLifts.raw,DyadicParityLaneCollapse.threeFloors,Nat.mul_comm p q]
  congr 1
  omega

private theorem label_word {d : ℕ} (u x : Unit d) (mem : label u x∈states (divides d) u) :
    stateWord d u ⟨label u x,mem⟩=word d x.val.val (u/x).val.val := by
  let s : State d u:=⟨label u x,mem⟩
  have eq : label u (first s)=label u x := first_label s
  change word d (first s).val.val (u/first s).val.val=_
  rcases (hit_iff u _ _).mp eq with eq|eq
  · rw [eq]
  · rw [eq,div_div_self']; exact swap_word ..

private theorem width_eq (d : ℕ) : width d=2^(d+3) := by
  rw [pow_add]
  dsimp only [width]
  ring

/-- Every enumerated state word is realized by an eligible ordered pair. -/
theorem attained (d : ℕ) (u : Unit d) (s : State d u) :
    ∃ p q : ℕ, Odd p ∧ Odd q ∧ p*q ≡ u.val.val [MOD width d] ∧ word d p q=stateWord d u s := by
  have odd (a : Unit d) : Odd a.val.val := Nat.coprime_two_right.mp
    ((ZMod.val_coe_unit_coprime a).of_dvd_right (dvd_pow_self 2 (by omega : d+3≠0)))
  refine ⟨(first s).val.val,(u/first s).val.val,odd _,odd _,?_,rfl⟩
  rw [width_eq]
  exact PrimeFactors.PlusGridOrbitCapacity.partners_mod u (first s)

/-- Every eligible odd input has the complete binary word of an oriented
unordered state, with arbitrary lifts of both input residues allowed. -/
theorem covers (d : ℕ) (u : Unit d) (one : u.val.val%8=1) {p q : ℕ}
    (po : Odd p) (qo : Odd q) (prod : p*q ≡ u.val.val [MOD width d]) :
    ∃ s : State d u, stateWord d u s=word d p q := by
  let L:=2^(d+3)
  have eqL : width d=L := width_eq d
  have pos : 0<L := by dsimp [L]; positivity
  have eight : 8∣L := ⟨2^d,eqL.symm⟩
  have two : 2∣L := (by decide : 2∣8).trans eight
  let a:=p%L
  let b:=q%L
  let x:=PlusGridParityKernel.orient L a
  let y:=PlusGridParityKernel.orient L b
  have al : a<L := Nat.mod_lt _ pos
  have bl : b<L := Nat.mod_lt _ pos
  rw [eqL] at prod
  have rq : a*b ≡ u.val.val [MOD L] := ((Nat.mod_modEq p L).mul (Nat.mod_modEq q L)).trans prod
  have rs : (a*b)%8=1 := Eq.trans (rq.of_dvd eight) one
  obtain ⟨xl,yl,x4,y4,xprod,data⟩:=PrimeFactors.PlusGridParityKernel.orientation
    (divides d) al bl rs
  change x%4=1 at x4
  change y%4=1 at y4
  have xcop : x.Coprime L := (Nat.odd_iff.mpr (show x%2=1 by omega)).coprime_two_right.pow_right _
  have ycop : y.Coprime L := (Nat.odd_iff.mpr (show y%2=1 by omega)).coprime_two_right.pow_right _
  let X : Unit d:=ZMod.unitOfCoprime x xcop
  let Y : Unit d:=ZMod.unitOfCoprime y ycop
  have xval : X.val.val=x := by
    dsimp only [X]
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt xl]
  have yval : Y.val.val=y := by
    dsimp only [Y]
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.mod_eq_of_lt yl]
  have xy : X*Y=u := by
    apply Units.ext
    change (x:ZMod L)*(y:ZMod L)=u.val
    rw [←Nat.cast_mul,←ZMod.natCast_zmod_val u.val]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr ((xprod.of_dvd (dvd_mul_left ..)).trans rq)
  have mate : u/X=Y := ((eq_div_iff_mul_eq'').mpr xy).symm
  have yes : label u X∈states (divides d) u := (PrimeFactors.PlusGridOrbitCapacity.state_label u X one).mpr
    (by rw [xval]; exact x4)
  refine ⟨⟨label u X,yes⟩,?_⟩
  rw [label_word,mate,xval,yval]
  funext i
  have posi:=site_mem d i
  have oddi:=Nat.odd_iff.mpr (show site d i%2=1 by rcases posi.2 with h|h <;> omega)
  have h:= (data (site d i) oddi).trans
    (DyadicParityLaneCollapse.reduce_factors pos two po qo (site d i)).symm
  change (DyadicParityLaneCollapse.threeFloors (width d) x y (site d i):ZMod 2)=
    (DyadicParityLaneCollapse.threeFloors (width d) p q (site d i):ZMod 2)
  rw [eqL]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr h

theorem noConstant (d : ℕ) (u : Unit d) (one : u.val.val%8=1) :
    NoConstant (stateWord d u) := by
  intro w c all
  apply ((constant_iff one w c).mp _).1
  intro p q po qo prod
  obtain ⟨s,hs⟩:=covers d u one po qo prod
  rw [←hs]
  exact all s

/-- The least number of fixed affine parities on the supplied complete word
is the fixed-length information minimum for these attainable states. -/
theorem length_iff (d b : ℕ) (u : Unit d) (one : u.val.val%8=1) :
    (∃ checks : Fin b → Check (2^d),
      Function.Injective (fun (s : State d u) j => readCheck (checks j) (stateWord d u s))) ↔ d<b :=
  AffineWordInterpolation.length_iff _ ((Fintype.card_coe _).trans (capacity d u one)) (noConstant d u one)

/-- Exactly d+1 affine parity checks suffice on a supplied complete word to
label every attainable state at this fixed product residue. -/
theorem distinguishing (d : ℕ) (u : Unit d) (one : u.val.val%8=1) :
    ∃ checks : Fin (d+1) → Check (2^d),
      Function.Injective (fun (s : State d u) j => readCheck (checks j) (stateWord d u s)) :=
  (length_iff d (d+1) u one).mpr (Nat.lt_succ_self d)

/-- All D+1 words of the state enumeration are distinct. -/
theorem word_count (d : ℕ) (u : Unit d) (one : u.val.val%8=1) :
    ((univ : Finset (State d u)).image (stateWord d u)).card=2^d+1 := by
  obtain ⟨checks,h⟩:=distinguishing d u one
  have inj : Function.Injective (stateWord d u) := by
    intro a b eq
    exact h (congrArg (fun v : Word (2^d) => fun j => readCheck (checks j) v) eq)
  rw [card_image_of_injective _ inj,card_univ]
  exact (Fintype.card_coe _).trans (capacity d u one)

end PrimeFactors.PlusGridStateInterpolation
