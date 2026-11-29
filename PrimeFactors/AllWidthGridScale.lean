import PrimeFactors.PrimeProductGridDigits
import PrimeFactors.HigherGridParityResidues

/-! # Leading plus-grid digits on an arbitrary measurement period

The degree chooses the divisibility of the reading. A separately chosen
power of two sets the width of the unknown prime residues to inspect. -/

namespace PrimeFactors.AllWidthGridScale

open Finset HigherGridParityResidues DyadicParityLaneCollapse EvenMomentFactorialBounds
open NegativeEightTamePair PeriodicMomentCongruence QuadraticMomentPolynomial
open private PrimeFactors.HigherGridParityResidues.choose_period
  PrimeFactors.HigherGridParityResidues.sum_odd from PrimeFactors.HigherGridParityResidues

private theorem lift_square {L x y : ℤ} (even : Even L) (h : x≡y [ZMOD L]) :
    x^2≡y^2 [ZMOD 2*L] := by
  obtain ⟨w,hw⟩ := h.dvd
  obtain ⟨v,hv⟩ := even
  rw [Int.modEq_iff_dvd]
  refine ⟨w*(x+v*w),?_⟩
  rw [show y=x+L*w by omega,hv]
  ring

private theorem gate_eq {r d N i j : ℕ} (hr : r<2^d)
    (sq : (N*i)^2≡(N*j)^2 [MOD 16*2^d]) :
    gate 1 r N i=gate 1 r N j := by
  have low := sq.of_dvd (dvd_mul_right 16 (2^d))
  change (N*i)^2%16=(N*j)^2%16 at low
  unfold gate
  by_cases hit : (N*i)^2%16=1
  · have hit' := low.symm.trans hit
    have reduced := congrArg (·/16) (show (N*i)^2%(16*2^d)=(N*j)^2%(16*2^d) from sq)
    dsimp only at reduced
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at reduced
    have c := (PrimeFactors.HigherGridParityResidues.choose_period d ((N*i)^2/16) r hr).trans
      ((congrArg (fun x : ℕ => x.choose r % 2) reduced).trans
        (PrimeFactors.HigherGridParityResidues.choose_period d ((N*j)^2/16) r hr).symm)
    simp only [hit,hit',true_and,show ((N*i)^2-1)/16=(N*i)^2/16 by omega,
      show ((N*j)^2-1)/16=(N*j)^2/16 by omega,Nat.odd_iff]
    change ((N*i)^2/16).choose r % 2=((N*j)^2/16).choose r % 2 at c
    rw [c]
  · simp [hit,show (N*j)^2%16≠1 from low ▸ hit]

private theorem parity_lanes (d r N : ℕ) (hr : r<2^d) :
    let l:=4*2^d
    let g:=gate 1 r N
    (∀ i, Even i → g i=0) ∧ (∀ b j,g (b+2*l*j)=g b) ∧
      (∀ b≤2*l,g (2*l-b)=g b) := by
  let l:=4*2^d
  let L:=2*l
  have even : Even (L:ℤ) := ⟨(l:ℤ),by simp [L,two_mul]⟩
  have modSq : 2*(L:ℤ)=((16*2^d:ℕ):ℤ) := by dsimp [L,l]; push_cast; ring
  constructor
  · intro i hi
    have evenx : Even ((N*i)^2) := by rw [pow_two]; exact (hi.mul_left N).mul_right _
    have h2 := Nat.even_iff.mp evenx
    have h16 := Nat.mod_mod_of_dvd ((N*i)^2) (by decide : 2∣16)
    have miss : (N*i)^2%16≠1 := by omega
    simp [gate,miss]
  constructor
  · intro b j
    apply gate_eq hr
    apply Int.natCast_modEq_iff.mp
    rw [←modSq,Nat.cast_pow,Nat.cast_pow]
    apply lift_square even
    rw [Int.modEq_iff_dvd]
    exact ⟨-(N:ℤ)*j,by dsimp [L,l]; push_cast; ring⟩
  · intro b hb
    apply gate_eq hr
    apply Int.natCast_modEq_iff.mp
    rw [←modSq,Nat.cast_pow,Nat.cast_pow]
    have h : ((N*(2*l-b):ℕ):ℤ) ≡ -((N*b:ℕ):ℤ) [ZMOD (L:ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨-(N:ℤ),?_⟩
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show b≤2*l from hb)]
      dsimp [L,l]
      push_cast
      ring
    simpa only [neg_sq] using lift_square even h

/-- The sum of all long-period parity terms equals a sum on the requested
short period, at every degree below the number of plus-grid sites. -/
theorem lanes {p q : ℕ} (po : Odd p) (qo : Odd q) (d r j : ℕ) (hr : r<2^d) :
    let L:=8*2^d
    let U:=2*(L*2^j)
    floorSum 1 r U p q ≡
      ∑ b∈range (L/2),gate 1 r (p*q) b * threeFloors L p q b [MOD 2] := by
  let l:=4*2^d
  have hL : 8*2^d=2*l := by dsimp [l]; ring
  obtain ⟨zero,period,mirror⟩ := parity_lanes d r (p*q) hr
  have cp := (Nat.coprime_two_right.mpr po).pow_right j
  have cq := (Nat.coprime_two_right.mpr qo).pow_right j
  have all := weighted_three (show 0<l by dsimp [l]; positivity) (show 0<2^j by positivity)
    (show Even l from ⟨2*2^d,by dsimp [l]; ring⟩) po qo cp.symm cq.symm
    (gate 1 r (p*q)) zero period mirror
  dsimp only
  rw [hL,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have shape : (2*l)*2^j=2*(l*2^j) := by ring
  have evsum := PrimeFactors.HigherGridParityResidues.sum_odd
    (fun i => gate 1 r (p*q) i * threeFloors (2*((2*l)*2^j)) p q i)
    (fun i hi => by dsimp only; rw [zero i hi,zero_mul]) (l*2^j)
  rw [←shape] at evsum
  rw [evsum] at all
  have length : 2*((2*l)*2^j)/4=l*2^j := by rw [shape]; omega
  simpa only [floorSum,length,threeFloors] using all

/-- The plus-grid polynomial reading at any allowed degree is determined to
its first surviving bit by floor quotients on the same small modulus.
A larger power of two is used internally when the degree is very small. -/
theorem native {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (one : p*q%8=1) (ns : ¬IsSquare (p*q))
    (d r : ℕ) (hr : r<2^d) :
    let L:=8*2^d
    let N:=p*q
    let X:=values 4 N c4+values 8 N c8
    let e:=bits 4 r
    shifted (grid 1 16 r) X 0 - (2:ℚ)^(e+2)*
      ((∑ b∈range (L/2),gate 1 r N b*threeFloors L p q b:ℕ):ℚ)∈multiples (e+3) := by
  let e:=bits 4 r
  let j:=e+3
  let k:=d+4+j
  let L:=8*2^d
  have le : e+3≤k := by dsimp [k,j]; omega
  have eq : 2^k=2*(L*2^j) := by dsimp [k,L]; rw [pow_add,pow_add]; ring
  have measurement := PrimeProductGridDigits.native_row_digit_at pp qp ne one ns r k le true
  simp only [ite_true] at measurement
  have pair := lanes po qo d r j hr
  dsimp only at pair
  let short:=∑ b∈range (L/2),gate 1 r (p*q) b*threeFloors L p q b
  let long:=floorSum 1 r (2^k) p q
  have same : long≡short [MOD 2] := by dsimp [long,short,L]; rw [eq]; exact pair
  obtain ⟨z,hz⟩ := (Int.natCast_modEq_iff.mpr same.symm).dvd
  have scaled : (2:ℤ)^(e+3)∣2^(e+2)*((long:ℤ)-short) := by
    refine ⟨z,?_⟩
    rw [hz,show e+3=(e+2)+1 by rfl,pow_succ]
    ring
  have member := (multiples (e+3)).add_mem measurement (of_dvd scaled)
  push_cast at member
  dsimp only
  change shifted _ _ 0-(2:ℚ)^(e+2)*(short:ℚ)∈multiples (e+3)
  change shifted _ _ 0-(2:ℚ)^(e+2)*(long:ℚ)+(2:ℚ)^(e+2)*((long:ℚ)-short)∈multiples (e+3) at member
  convert member using 1
  ring

end PrimeFactors.AllWidthGridScale
