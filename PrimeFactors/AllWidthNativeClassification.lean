import PrimeFactors.AllWidthGridScale
import PrimeFactors.PlusGridNewtonInversion

/-! # Recovering arbitrary dyadic factor endings from signed quadratic readings

At width L=8D there are D plus-grid interval parities. The D signed
Bernoulli readings give these parities by a triangular transformation.
For a fixed public product remainder they distinguish the unordered
factor endings up to simultaneous negation. The sample count and the
required bit precision both grow exponentially in the requested width. -/

namespace PrimeFactors.AllWidthNativeClassification

open Finset HalfIndicatorKernel PlusGridParityKernel PlusGridNewtonInversion
open PeriodicMomentCongruence QuadraticMomentPolynomial NegativeEightTamePair
open EvenMomentFactorialBounds HigherGridParityResidues DyadicParityLaneCollapse
open private PrimeFactors.PairedGridEncoding.row_near from PrimeFactors.PairedGridEncoding

private theorem order_le {r m : ℕ} (le : r≤m) : bits 4 r≤bits 4 m := by
  apply Nat.add_le_add (Nat.mul_le_mul_left 4 le)
  exact (padicValNat_dvd_iff_le (p:=2) (Nat.factorial_ne_zero m)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial le))

private theorem leading_eq {e : ℕ} {A B : ℕ} {x y : ℚ}
    (hx : x-(2:ℚ)^(e+2)*A∈multiples (e+3))
    (hy : y-(2:ℚ)^(e+2)*B∈multiples (e+3))
    (same : x-y∈multiples (e+3)) : (A:ZMod 2)=(B:ZMod 2) := by
  have eq := (multiples (e+3)).sub_mem same ((multiples (e+3)).sub_mem hx hy)
  have mem : (((2:ℤ)^(e+2)*((A:ℤ)-B):ℤ):ℚ)∈multiples (e+3) := by
    convert eq using 1
    push_cast
    ring
  have div : (2:ℤ)^(e+3)∣(2:ℤ)^(e+2)*((A:ℤ)-B) := by
    have h := (NegativeEightSquareReading.delta_int (a:=(2:ℤ)^(e+2)*((A:ℤ)-B)) (b:=0)).mp
      (by simpa [multiples] using mem)
    simpa using h
  obtain ⟨z,hz⟩ := div
  rw [show (2:ℤ)^(e+3)=2^(e+2)*2 from pow_succ 2 (e+2),mul_assoc] at hz
  have eq' := mul_left_cancel₀ (by positivity : (2:ℤ)^(e+2)≠0) hz
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  apply Int.natCast_modEq_iff.mp
  apply Int.ModEq.symm
  exact Int.modEq_iff_dvd.mpr ⟨z,eq'⟩

private theorem ns {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) : ¬IsSquare (p*q) := by
  rintro ⟨x,hx⟩
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have unit := Nat.isUnit_iff.mp (sf x (hx ▸ dvd_refl _))
  rw [unit] at hx
  have bound := Nat.le_mul_of_pos_right p qp.pos
  have := pp.one_lt
  omega

/-- If the observable and public product residue agree for two prime pairs,
the factor residues either agree or undergo a common sign change, up to order. -/
theorem determines {d p q c z : ℕ} (pp : p.Prime) (qp : q.Prime) (cp : c.Prime) (zp : z.Prime)
    (pq : p≠q) (cz : c≠z) (op : Odd p) (oq : Odd q) (oc : Odd c) (oz : Odd z)
    (one : p*q%8=1) (other : c*z%8=1) (prod : p*q≡c*z [MOD H (d+1)])
    (samples : ∀ t<2^d,
      (values 4 (p*q) c4 t+values 8 (p*q) c8 t) -
      (values 4 (c*z) c4 t+values 8 (c*z) c8 t) ∈ multiples (bits 4 (2^d-1)+3)) :
    let L:=H (d+1)
    (orient L (p%L)=orient L (c%L) ∧ orient L (q%L)=orient L (z%L)) ∨
    (orient L (p%L)=orient L (z%L) ∧ orient L (q%L)=orient L (c%L)) := by
  apply classify_residues one prod
  intro r hr
  let L:=8*2^d
  let X:=values 4 (p*q) c4+values 8 (p*q) c8
  let Y:=values 4 (c*z) c4+values 8 (c*z) c8
  have hL : H (d+1)=L := by dsimp [H,L]; rw [pow_succ]; ring
  have Xc := AllWidthGridScale.native pp qp pq op oq one (ns pp qp pq) d r hr
  have Yc := AllWidthGridScale.native cp zp cz oc oz other (ns cp zp cz) d r hr
  have XY := PrimeFactors.PairedGridEncoding.row_near (X:=X) (Y:=Y) 1 (fun t (ht : t≤r) =>
    lower (Nat.add_le_add_right (order_le (show r≤2^d-1 by omega)) 3) (samples t (ht.trans_lt hr)))
  have same := leading_eq Xc Yc XY
  rw [transformed_eq_gate_sum d one hr,transformed_eq_gate_sum d other hr,hL]
  push_cast at same
  exact same

end PrimeFactors.AllWidthNativeClassification
