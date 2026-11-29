import PrimeFactors.FactorSumLiftSupport
import PrimeFactors.RamifiedSumResidue

/-! Exact local support using the product and an observed sum residue.
The two local factor residues can vary freely, including switching branches. -/

namespace PrimeFactors.ObservableLiftSupport
open RamifiedSumResidue

/-- If *any* pair realizes the requested sum and product modulo m², the
square of the observable gain divides the corresponding discriminant. -/
theorem necessary {m N : ℕ} {s X x y : ℤ} (sf : Squarefree m)
    (observed : X ≡ s [ZMOD (m:ℤ)])
    (product : x*y ≡ (N:ℤ) [ZMOD (m:ℤ)^2])
    (total : x+y ≡ X [ZMOD (m:ℤ)^2]) :
    (gain N m s:ℤ)^2 ∣ disc N X := by
  let g : ℤ := gain N m s
  have gm : g ∣ (m:ℤ) := Int.natCast_dvd_natCast.mpr (gain_dvd_modulus ..)
  have gs : Squarefree g := Int.squarefree_natCast.mpr (sf.squarefree_of_dvd (gain_dvd_modulus ..))
  have dsc : (x-y)^2 ≡ disc N X [ZMOD (m:ℤ)^2] := by
    have eq := (total.pow 2).sub (product.mul_left 4)
    unfold disc
    convert eq using 1; ring
  have dg : disc N X ≡ disc N s [ZMOD g] :=
    ((observed.pow 2).sub_right _).of_dvd gm
  have gsq : g^2 ∣ (m:ℤ)^2 := pow_dvd_pow_of_dvd gm 2
  have gg : g∣x-y := (gs.dvd_pow_iff_dvd (n:=2) (by decide)).mp
    (Int.modEq_zero_iff_dvd.mp ((dsc.of_dvd (gm.trans (dvd_pow_self (m:ℤ) (by decide : 2≠0)))).trans
      (dg.trans (gain_dvd_disc ..).modEq_zero_int)))
  exact Int.modEq_zero_iff_dvd.mp ((dsc.of_dvd gsq).symm.trans
    (pow_dvd_pow_of_dvd gg 2).modEq_zero_int)

/-- Every sum in the decoded progression is attained by local factor classes;
conversely allowing arbitrary switches of the two classes adds no new sums.
The witnesses are integers with the right product modulo m². -/
theorem exact {m p q : ℕ} {s X : ℤ} (mp : 0<m) (sf : Squarefree m) (odd : m.Coprime 2)
    (co : m.Coprime (p*q)) (read : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    (X ≡ s [ZMOD (m:ℤ)] ∧ ∃ x y : ℤ,
      x*y ≡ (p*q:ℕ) [ZMOD (m:ℤ)^2] ∧ x+y=X) ↔
    X ≡ decode (p*q) m s [ZMOD (m:ℤ)*gain (p*q) m s] := by
  constructor
  · rintro ⟨obs,x,y,pr,sum⟩
    exact (candidate_iff mp sf odd co s X).mp ⟨obs,necessary sf obs pr (sum ▸ Int.ModEq.refl _)⟩
  · intro code
    have actual := factor_sum mp sf odd co read
    have step := code.trans actual.symm
    have same := gain_eq_gap_gcd sf read
    have key : gain (p*q) m s = Int.gcd (m:ℤ) ((q:ℤ)-p) := by
      rw [same,Int.gcd,Int.natAbs_natCast,←neg_sub (p:ℤ) q,Int.natAbs_neg]
    rw [key] at step
    have cp : Nat.Coprime p m := Nat.Coprime.of_dvd_left (dvd_mul_right ..) co.symm
    have unit : IsCoprime (p:ℤ) (m:ℤ) := cp.isCoprime
    obtain ⟨x,y,_,_,prod,sum⟩ := (FactorSumLiftSupport.exact_sum (by exact_mod_cast mp) unit).mpr step
    exact ⟨(candidate_iff mp sf odd co s X).mpr code |>.1,x,y,by exact_mod_cast prod,sum⟩

end PrimeFactors.ObservableLiftSupport
