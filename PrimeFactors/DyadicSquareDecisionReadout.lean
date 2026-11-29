import PrimeFactors.SingleSquareSumModSixteen
import PrimeFactors.EightResidueSumImage

/-! # Reading a factor class and its sharp sum precision from square decisions

The inputs to the finite readout are the product and the answers to the
specified composite quadratic-residuosity questions. In the 1 modulo 8
branch the second answer concerns +2. The other branches ignore it. -/

namespace PrimeFactors.DyadicSquareDecisionReadout
open SingleSquareSumModSixteen EightResidueSumPrecision
open private PrimeFactors.SingleSquareSumModSixteen.square_local
  PrimeFactors.SingleSquareSumModSixteen.localBit PrimeFactors.SingleSquareSumModSixteen.crt
  from PrimeFactors.SingleSquareSumModSixteen

/-- Required answers. Only products congruent to one modulo eight need
both the −1 and +2 decisions. -/
def Answers (N : ℕ) (first second : Bool) : Prop :=
  (first=true ↔ SquareAnswer N) ∧ (N%8=1 → (second=true ↔ IsSquare (2:ZMod N)))

/-- One member of the unordered pair of factor residues modulo eight. -/
def representative (N : ℕ) (first second : Bool) : ℕ :=
  if N%8=1 then
    if first then (if second then 1 else 5) else (if second then 7 else 3)
  else if first then 1 else if N%8=3 then 5 else 3

/-- Every odd class modulo eight is its own inverse. -/
def companion (N a : ℕ) : ℕ := (N%8*a)%8

private theorem two_local {p : ℕ} (pr : p.Prime) (odd : p≠2) :
    IsSquare (2:ZMod p) ↔ p%8=1 ∨ p%8=7 := by
  letI : Fact p.Prime := ⟨pr⟩
  exact ZMod.exists_sq_eq_two_iff odd

private theorem two_product {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) :
    IsSquare (2:ZMod (p*q)) ↔ (p%8=1 ∨ p%8=7) ∧ (q%8=1 ∨ q%8=7) := by
  have h := PrimeFactors.SingleSquareSumModSixteen.crt 2 ((Nat.coprime_primes pp qp).mpr ne)
  simpa only [Int.cast_ofNat,two_local pp po,two_local qp qo] using h

private theorem small_table : ∀ x y : Fin 8, x.val%2=1 → y.val%2=1 → ∀ f s : Bool,
    f=PrimeFactors.SingleSquareSumModSixteen.localBit (x.val*y.val) x.val →
    ((x.val*y.val)%8=1 → (s=true ↔ (x.val=1 ∨ x.val=7) ∧ (y.val=1 ∨ y.val=7))) →
    let N := x.val*y.val
    let a := representative N f s
    let b := companion N a
    (a=x.val ∧ b=y.val) ∨ (a=y.val ∧ b=x.val) := by decide +kernel

/-- The two selected classes are exactly the true factor classes, in one
of the two possible orders. This conclusion uses primality and CRT. -/
theorem selected_classes {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    {first second : Bool} (measured : Answers (p*q) first second) :
    let a := representative (p*q) first second
    let b := companion (p*q) a
    (a=p%8 ∧ b=q%8) ∨ (a=q%8 ∧ b=p%8) := by
  let x : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩
  let y : Fin 8 := ⟨q%8,Nat.mod_lt _ (by decide)⟩
  have modP : x.val ≡ p [MOD 8] := Nat.mod_modEq ..
  have modQ : y.val ≡ q [MOD 8] := Nat.mod_modEq ..
  have prod := modP.mul modQ
  have eight : (x.val*y.val)%8=(p*q)%8 := prod
  have four : (x.val*y.val)%4=(p*q)%4 := prod.of_dvd (by decide)
  have localEq : PrimeFactors.SingleSquareSumModSixteen.localBit (x.val*y.val) x.val =
      PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) p := by
    simp only [PrimeFactors.SingleSquareSumModSixteen.localBit,eight,four,
      show x.val%4=p%4 from modP.of_dvd (by decide),show x.val%8=p%8 from modP]
  have select := measured.1.trans (PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo)
  rw [←localEq] at select
  have bit : first=PrimeFactors.SingleSquareSumModSixteen.localBit (x.val*y.val) x.val :=
    Bool.eq_iff_iff.mpr select
  have both (one : (x.val*y.val)%8=1) :
      second=true ↔ (x.val=1 ∨ x.val=7) ∧ (y.val=1 ∨ y.val=7) :=
    (measured.2 (eight.symm.trans one)).trans (two_product pp qp ne po qo)
  have tab := small_table x y ((show x.val%2=p%2 from modP.of_dvd (by decide)).trans
    (Nat.odd_iff.mp (pp.odd_of_ne_two po))) ((show y.val%2=q%2 from modQ.of_dvd (by decide)).trans
    (Nat.odd_iff.mp (qp.odd_of_ne_two qo))) first second bit both
  simpa only [representative,companion,eight] using tab

/-- Product-selected precision and the scaled linear sum relation. -/
theorem selected_readout {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    {first second : Bool} (measured : Answers (p*q) first second) :
    let a := representative (p*q) first second
    let k := observedBits (p*q) a
    k=bits p q ∧ ((a:ZMod (2^k))*((p:ZMod (2^k))+q) = (a:ZMod (2^k))^2+(p*q:ℕ)) := by
  have pOdd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  have qOdd := Nat.odd_iff.mp (qp.odd_of_ne_two qo)
  have symm : bits q p=bits p q := by unfold bits; split_ifs <;> omega
  rcases selected_classes pp qp ne po qo measured with h | h
  · dsimp only
    rw [h.1]
    exact ⟨(classification pOdd qOdd).1,readout pOdd qOdd⟩
  · dsimp only
    rw [h.1]
    have val := (classification qOdd pOdd).1
    have sum := readout qOdd pOdd
    dsimp only at sum
    rw [Nat.mul_comm q p] at val sum
    rw [add_comm (q:ZMod (2^observedBits (p*q) (q%8))) (p:ZMod (2^observedBits (p*q) (q%8)))] at sum
    exact ⟨val.trans symm,sum⟩

/-- An inverse for each selected class works modulo 128 and hence at every
output precision. These four constants avoid a separate inversion call. -/
def inverse128 (a : ℕ) : ℕ :=
  if a=1 then 1 else if a=3 then 43 else if a=5 then 77 else 55

private theorem inverse (N : ℕ) (first second : Bool) :
    let a := representative N first second
    a*inverse128 a ≡ 1 [MOD 128] := by
  unfold representative
  split_ifs <;> decide +kernel

/-- Ordinary sum remainder obtained directly from the observed answers. -/
def remainder (N : ℕ) (first second : Bool) : ℕ :=
  let a := representative N first second
  (a+N*inverse128 a) % (2^observedBits N a)

theorem actual_remainder {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    {first second : Bool} (measured : Answers (p*q) first second) :
    let a := representative (p*q) first second
    (p+q)%(2^observedBits (p*q) a) = remainder (p*q) first second := by
  let a := representative (p*q) first second
  let k := observedBits (p*q) a
  have top : k≤7 := by dsimp [k,observedBits]; split_ifs <;> decide
  obtain ⟨_,scaled⟩ := selected_readout pp qp ne po qo measured
  have unit := (inverse (p*q) first second).of_dvd (Nat.pow_dvd_pow 2 top)
  have cast := (ZMod.natCast_eq_natCast_iff ..).mpr unit
  change (((a*inverse128 a:ℕ):ZMod (2^k))) = ((1:ℕ):ZMod (2^k)) at cast
  push_cast at cast
  change (a:ZMod (2^k))*((p:ZMod (2^k))+q) = (a:ZMod (2^k))^2+(p*q:ℕ) at scaled
  apply (ZMod.natCast_eq_natCast_iff (p+q) (a+(p*q)*inverse128 a) (2^k)).mp
  push_cast at scaled ⊢
  linear_combination (inverse128 a:ZMod (2^k))*scaled - (((p:ZMod (2^k))+q)-a)*cast

/-- Exact optimality in the modular factor-class model after using the true
square decisions to select the input suffix. -/
theorem optimal {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    {first second : Bool} (measured : Answers (p*q) first second) (j : ℕ) :
    let a := representative (p*q) first second
    FactorClueSumPrecision.Pinned (2^j) (p*q) a 8 ↔ j≤observedBits (p*q) a := by
  have pOdd := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  have qOdd := Nat.odd_iff.mp (qp.odd_of_ne_two qo)
  rcases selected_classes pp qp ne po qo measured with h | h
  · dsimp only
    rw [h.1,(classification pOdd qOdd).1,pinned_iff pOdd qOdd]
  · dsimp only
    rw [h.1,Nat.mul_comm p q,(classification qOdd pOdd).1,pinned_iff qOdd pOdd]


/-- In the six-bit branch the observed representative, its companion, the
computed remainder and the public discriminant decide every proposed sum.
This is a modular feasibility statement about the selected classes. -/
theorem square_readout {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2)
    {first second : Bool} (measured : Answers (p*q) first second)
    (six : observedBits (p*q) (representative (p*q) first second)=6) (j : ℕ) (s : ℤ) :
    let N := p*q
    let a := representative N first second
    let b := companion N a
    EightResidueSumImage.Attainable (j+6) N a b s ↔
      s≡(remainder N first second:ℤ) [ZMOD 64] ∧
      IsSquare (((s^2-4*N)/256:ℤ):ZMod (2^j)) := by
  let N := p*q
  let a := representative N first second
  let b := companion N a
  have hp := Nat.odd_iff.mp (pp.odd_of_ne_two po)
  have hq := Nat.odd_iff.mp (qp.odd_of_ne_two qo)
  have br : bits p q=6 := (selected_readout pp qp ne po qo measured).1.symm.trans six
  have residue := actual_remainder pp qp ne po qo measured
  dsimp only at residue
  rw [six] at residue
  have rem : ((p:ℤ)+q) ≡ (remainder N first second:ℤ) [ZMOD 64] := by
    have nat : (p+q) ≡ remainder N first second [MOD 64] := by
      change (p+q)%64=(remainder N first second)%64
      rw [←show (p+q)%64=remainder N first second from residue,Nat.mod_mod]
    simpa only [Nat.cast_add,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr nat
  have truePair : EightResidueSumImage.Attainable (j+6) (N:ℤ) a b s ↔
      s≡(p:ℤ)+q [ZMOD 64] ∧ IsSquare (((s^2-4*N)/256:ℤ):ZMod (2^j)) := by
    rcases selected_classes pp qp ne po qo measured with h | h
    · change a=p%8 ∧ b=q%8 at h
      rw [h.1,h.2]
      simpa only [N,Nat.cast_mul] using EightResidueSumImage.discriminant_iff hp hq br j s
    · change a=q%8 ∧ b=p%8 at h
      rw [h.1,h.2]
      have swap : bits q p=bits p q := by unfold bits; split_ifs <;> omega
      have disc := EightResidueSumImage.discriminant_iff hq hp (swap.trans br) j s
      dsimp only at disc
      rw [mul_comm (q:ℤ) (p:ℤ),add_comm (q:ℤ) (p:ℤ)] at disc
      simpa only [N,Nat.cast_mul] using disc
  apply truePair.trans
  apply and_congr_left
  intro _
  exact ⟨fun h => h.trans rem,fun h => h.trans rem.symm⟩

private theorem model_answers {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : p≠2) (qo : q≠2) :
    Answers (p*q) (PrimeFactors.SingleSquareSumModSixteen.localBit (p*q) p)
      (decide ((p%8=1 ∨ p%8=7) ∧ (q%8=1 ∨ q%8=7))) := by
  exact ⟨(PrimeFactors.SingleSquareSumModSixteen.square_local pp qp ne po qo).symm,fun _ =>
    (decide_eq_true_iff ..).trans (two_product pp qp ne po qo).symm⟩

/-- The true composite decisions distinguish the equal classes 1 and 5 for
two products that agree modulo sixteen. They give different sharp precisions. -/
theorem controls :
    Answers 1649 true true ∧ representative 1649 true true=1 ∧
      observedBits 1649 1=6 ∧ remainder 1649 true true=50 ∧
    Answers 65 true false ∧ representative 65 true false=5 ∧
      observedBits 65 5=7 ∧ remainder 65 true false=18 := by
  refine ⟨?_,by decide,by decide,by decide,?_,by decide,by decide,by decide⟩
  · exact model_answers (p:=17) (q:=97) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  · exact model_answers (p:=5) (q:=13) (by norm_num) (by norm_num) (by decide) (by decide) (by decide)

end PrimeFactors.DyadicSquareDecisionReadout
