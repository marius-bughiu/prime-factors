import PrimeFactors.SignedBandQuadratic
import PrimeFactors.SumResidueGainPopulation
import PrimeFactors.ShiftedResidues

/-! # Exact counts on the full square-discriminant residue grid

Both coordinates range over all residues independently. A coloring of
the signed digits of one fixed input may visit only a subset of this
grid, with unequal multiplicities. -/
namespace PrimeFactors.SignedBandResidueGrid

open Finset
open scoped Classical
open private PrimeFactors.squareIndicator PrimeFactors.twice_sum_squareIndicator from PrimeFactors.ShiftedResidues
open private PrimeFactors.SumResidueGainPopulation.crt from PrimeFactors.SumResidueGainPopulation

def disc {R : Type*} [CommRing R] (n s t : R) : R := (n-s-t)^2-4*s*t

theorem form {R : Type*} [CommRing R] (n s t : R) :
    disc n s t = (s-t)^2+n^2-2*n*(s+t) := by unfold disc; ring

/-- An integer square passes the residue test in every modulus. -/
theorem necessary {n s t w : ℤ} (sq : SignedBandQuadratic.discriminant n s t=w^2) (m : ℕ) :
    IsSquare (disc (n:ZMod m) s t) := by
  refine ⟨(w:ZMod m),?_⟩
  have move := congrArg (fun x : ℤ => (x:ZMod m)) sq
  simpa only [SignedBandQuadratic.discriminant,disc,Int.cast_sub,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,pow_two] using move

noncomputable def count (m n : ℕ) := Nat.card {z : ZMod m × ZMod m // IsSquare (disc (n:ZMod m) z.1 z.2)}

private noncomputable def coordinates {F : Type*} [Field F] (n : F) (unit : n≠0) (two : (2:F)≠0) :
    F×F ≃ F×F where
  toFun z := (z.1-z.2,disc n z.1 z.2)
  invFun z := (((n+z.1)^2-z.2)/(2*2*n),((n-z.1)^2-z.2)/(2*2*n))
  left_inv := by
    rintro ⟨s,t⟩
    apply Prod.ext <;> dsimp only [disc] <;> field_simp [unit,two] <;> ring
  right_inv := by
    rintro ⟨u,h⟩
    let s := ((n+u)^2-h)/(2*2*n)
    let t := ((n-u)^2-h)/(2*2*n)
    have diff : s-t=u := by dsimp [s,t]; field_simp [unit,two]; ring
    have total : 2*n*(s+t)=u^2+n^2-h := by dsimp [s,t]; field_simp [unit,two]; ring
    apply Prod.ext diff
    change disc n s t=h
    rw [form,diff,total]; ring

private theorem residue_squares {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ≠2) :
    2*Nat.card {z : ZMod ℓ // IsSquare z}=ℓ+1 := by
  classical
  have charOdd : ringChar (ZMod ℓ)≠2 := by rwa [ZMod.ringChar_zmod_n]
  have sum := PrimeFactors.twice_sum_squareIndicator charOdd
  rw [ZMod.card] at sum
  simp only [PrimeFactors.squareIndicator,Finset.sum_boole] at sum
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact_mod_cast sum

/-- With invertible 2N the pair (S−T,D) runs through the full grid.
Each possible discriminant therefore occurs at exactly ℓ ordered pairs. -/
theorem unit_count {ℓ n : ℕ} [Fact ℓ.Prime] (odd : ℓ≠2) (unit : ¬ℓ∣n) :
    count ℓ n=ℓ*((ℓ+1)/2) := by
  have nz : (n:ZMod ℓ)≠0 := fun h => unit ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have two : (2:ZMod ℓ)≠0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  let e := coordinates (n:ZMod ℓ) nz two
  let split : {z : ZMod ℓ×ZMod ℓ // IsSquare z.2} ≃ ZMod ℓ × {h : ZMod ℓ // IsSquare h} :=
    { toFun := fun z => (z.val.1,⟨z.val.2,z.property⟩)
      invFun := fun z => ⟨(z.1,z.2.val),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have eq := Nat.card_congr ((e.subtypeEquiv (p:=fun z => IsSquare (disc (n:ZMod ℓ) z.1 z.2))
    (q:=fun u => IsSquare u.2) (fun _=>Iff.rfl)).trans split)
  have squares := residue_squares odd
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=ZMod ℓ),ZMod.card] at eq
  exact eq.trans (congrArg (ℓ*·) (by omega))

/-- If the modulus divides N then D=(S−T)^2 on every pair. -/
theorem divides_count {ℓ n : ℕ} [NeZero ℓ] (divides : ℓ∣n) : count ℓ n=ℓ^2 := by
  have nz : (n:ZMod ℓ)=0 := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr divides
  have all (z : ZMod ℓ×ZMod ℓ) : IsSquare (disc (n:ZMod ℓ) z.1 z.2) := by
    simp [nz,form,IsSquare.sq]
  rw [count,Nat.card_congr (Equiv.subtypeUnivEquiv all),Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,sq]

theorem at_two (n : ℕ) : count 2 n=4 := by
  have all (z : ZMod 2×ZMod 2) : IsSquare (disc (n:ZMod 2) z.1 z.2) := by
    simp only [disc,show (4:ZMod 2)=0 by decide,zero_mul,sub_zero]
    exact IsSquare.sq _
  rw [count,Nat.card_congr (Equiv.subtypeUnivEquiv all),Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card]

/-- Passing modulo a squarefree product is equivalent to passing at every
prime coordinate, for every ordered residue pair of the full product grid. -/
theorem wheel {m : ℕ} (sf : Squarefree m) (n : ℕ) :
    count m n = ∏ i : SumResidueGainPopulation.Places m, count i.val n := by
  classical
  let e := PrimeFactors.SumResidueGainPopulation.crt sf
  let E : ZMod m×ZMod m ≃ (∀ i : SumResidueGainPopulation.Places m, ZMod i.val × ZMod i.val) :=
    { toFun := fun z i => (e z.1 i,e z.2 i)
      invFun := fun y => (e.symm (fun i => (y i).1),e.symm (fun i => (y i).2))
      left_inv := fun z => by simp
      right_inv := fun y => by funext i; simp }
  let A (i : SumResidueGainPopulation.Places m) (z : ZMod i.val×ZMod i.val) :=
    IsSquare (disc (n:ZMod i.val) z.1 z.2)
  have changeOfBase (z : ZMod m × ZMod m) :
      IsSquare (disc (n:ZMod m) z.1 z.2) ↔ ∀ i, A i (E z i) := by
    have eval (i : SumResidueGainPopulation.Places m) :
        e (disc (n:ZMod m) z.1 z.2) i = disc (n:ZMod i.val) (e z.1 i) (e z.2 i) := by
      let proj := (Pi.evalRingHom (fun j : SumResidueGainPopulation.Places m => ZMod j.val) i).comp e.toRingHom
      change proj (disc (n:ZMod m) z.1 z.2)=disc (n:ZMod i.val) (proj z.1) (proj z.2)
      simp only [disc,map_sub,map_mul,map_ofNat,map_pow,map_natCast]
    constructor
    · rintro ⟨w,eq⟩ i
      refine ⟨e w i,?_⟩
      change disc (n:ZMod i.val) (e z.1 i) (e z.2 i)=_
      rw [←eval,eq,map_mul,Pi.mul_apply]
    · intro valid
      choose w hw using valid
      refine ⟨e.symm w,e.injective ?_⟩
      rw [map_mul,e.apply_symm_apply]
      exact funext fun i => (eval i).trans (hw i)
  have total := Nat.card_congr ((E.subtypeEquiv (p:=fun z => IsSquare (disc (n:ZMod m) z.1 z.2))
    (q:=fun y => ∀ i, A i (y i)) changeOfBase).trans (Equiv.subtypePiEquivPi (p:=A)))
  exact total.trans Nat.card_pi

/-- An odd prime away from N keeps (ℓ+1)/(2ℓ) of a full grid.
A prime dividing 2N rejects no pairs. -/
theorem full_grid {m : ℕ} (sf : Squarefree m) (n : ℕ) :
    count m n=∏ i : SumResidueGainPopulation.Places m,
      if i.val=2 ∨ i.val∣n then i.val^2 else i.val*((i.val+1)/2) := by
  rw [wheel sf]
  apply Finset.prod_congr rfl
  intro i _
  haveI : Fact i.val.Prime := ⟨(Nat.mem_primeFactors.mp i.property).1⟩
  split_ifs with h
  · rcases h with two|dvd
    · rw [two]; exact at_two n
    · exact divides_count dvd
  · push_neg at h
    exact unit_count h.1 h.2

end PrimeFactors.SignedBandResidueGrid
