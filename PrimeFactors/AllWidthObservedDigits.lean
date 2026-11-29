import PrimeFactors.AllWidthNativeClassification

/-! # Selected grid digits from integer representatives of the readings

The bit extracted from a finite list of integer measurements has a
second description using modular residue pairs. At every width the
actual pair is consistent with those observed digits, and every
consistent pair has the same oriented unordered residues. -/

namespace PrimeFactors.AllWidthObservedDigits

open Finset HalfIndicatorKernel PlusGridParityKernel PlusGridNewtonInversion
open PeriodicMomentCongruence QuadraticMomentPolynomial NegativeEightTamePair
open EvenMomentFactorialBounds HigherGridParityResidues DyadicParityLaneCollapse
open private PrimeFactors.AllWidthNativeClassification.order_le
  PrimeFactors.AllWidthNativeClassification.ns from PrimeFactors.AllWidthNativeClassification
open private PrimeFactors.PairedGridEncoding.row_near from PrimeFactors.PairedGridEncoding

/-- The degree-r integer combination uses observations of orders 0 through −2r. -/
noncomputable def numerator (samples : ℕ → ℤ) (r : ℕ) : ℤ :=
  let P := grid 1 16 r
  ∑ i∈P.support, P.coeff i * samples i

/-- Project the integer combination to its leading binary coordinate. -/
noncomputable def digit (samples : ℕ → ℤ) (r : ℕ) : ZMod 2 :=
  ((numerator samples r / (2:ℤ)^(bits 4 r+2) : ℤ) : ZMod 2)

/-- Each supplied measurement is an integer representative correct to
the single stated precision. The modular expression on the right uses
only the low residues of the two factors. -/
theorem measured {d p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (op : Odd p) (oq : Odd q) (one : p*q%8=1) (samples : ℕ → ℤ)
    (accurate : ∀ t<2^d, values 4 (p*q) c4 t+values 8 (p*q) c8 t-(samples t:ℚ)
      ∈ multiples (bits 4 (2^d-1)+3)) {r : ℕ} (hr : r<2^d) :
    let L:=H (d+1)
    digit samples r = transformed d ((p%L)*(q%L))
      (fun b => (threeFloors L (p%L) (q%L) b:Bit)) r := by
  let X:=values 4 (p*q) c4 + values 8 (p*q) c8
  let L:=8*2^d
  let e:=bits 4 r
  let A:=∑ b∈range (L/2), gate 1 r (p*q) b*threeFloors L p q b
  have hL : H (d+1)=L := by dsimp [H,L]; rw [pow_succ]; ring
  have native:=AllWidthGridScale.native pp qp ne op oq one
    (PrimeFactors.AllWidthNativeClassification.ns pp qp ne) d r hr
  have near:=PrimeFactors.PairedGridEncoding.row_near (X:=X) (Y:=fun t => (samples t:ℚ))
    1 (fun t (ht : t≤r) => lower (Nat.add_le_add_right
      (PrimeFactors.AllWidthNativeClassification.order_le (show r≤2^d-1 by omega)) 3)
      (accurate t (ht.trans_lt hr)))
  have castRow : PairedGridEncoding.row 1 (fun t => (samples t:ℚ)) r=(numerator samples r:ℚ) := by
    simp only [PairedGridEncoding.row,shifted,numerator,Int.cast_sum,Int.cast_mul,Nat.zero_add]
  rw [castRow] at near
  have m:=(multiples (e+3)).sub_mem native near
  have hz : (((numerator samples r-(2:ℤ)^(e+2)*A:ℤ):ℚ))∈multiples (e+3) := by
    convert m using 1
    dsimp only [PairedGridEncoding.row,X,A,L,e]
    push_cast
    ring
  have dv: (2:ℤ)^(e+3)∣numerator samples r-(2:ℤ)^(e+2)*A := by
    have h:=(NegativeEightSquareReading.delta_int
      (a:=numerator samples r-(2:ℤ)^(e+2)*A) (b:=0)).mp (by simpa [multiples] using hz)
    simpa using h
  obtain ⟨z,hz⟩:=dv
  have n : numerator samples r=(2:ℤ)^(e+2)*((A:ℤ)+2*z) := by
    rw [show (2:ℤ)^(e+3)=2^(e+2)*2 from pow_succ 2 (e+2)] at hz
    linear_combination hz
  have bit : digit samples r=(A:Bit) := by
    change ((numerator samples r / (2:ℤ)^(e+2) : ℤ) : ZMod 2)=(A:Bit)
    rw [n,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^(e+2)≠0)]
    push_cast
    simp only [show (2:ZMod 2)=0 by decide,zero_mul,add_zero]
  dsimp only
  rw [←transformed_reduce d one,transformed_eq_gate_sum d one hr,hL,bit]
  simp [A]

/-- Any modular candidate that reproduces the supplied coordinates lies
in the same unordered simultaneous-sign class as the genuine factors. -/
theorem compatible {d p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (op : Odd p) (oq : Odd q) (one : p*q%8=1)
    (prod : p*q≡a*b [MOD H (d+1)]) (samples : ℕ → ℤ)
    (accurate : ∀ t<2^d, values 4 (p*q) c4 t+values 8 (p*q) c8 t-(samples t:ℚ)
      ∈ multiples (bits 4 (2^d-1)+3))
    (agree : ∀ r<2^d, digit samples r=transformed d (a*b)
      (fun i => (threeFloors (H (d+1)) a b i:Bit)) r) :
    let L:=H (d+1)
    (orient L (p%L)=orient L (a%L) ∧ orient L (q%L)=orient L (b%L)) ∨
    (orient L (p%L)=orient L (b%L) ∧ orient L (q%L)=orient L (a%L)) := by
  apply classify_residues one prod
  intro r hr
  exact ((transformed_reduce d one r).trans
    (measured pp qp ne op oq one samples accurate hr).symm).trans (agree r hr)

end PrimeFactors.AllWidthObservedDigits
