import PrimeFactors.ProjectedSlopeNonresidues
import PrimeFactors.QuadraticCollisionRows

/-! A finite modulus choice can protect every bounded row on every lane.
Here the same certificate applies to any product with negative Jacobi sign
at 241 that is coprime to seven. -/
namespace PrimeFactors.SieveDirectionChoice

private theorem small_sign {z : ℤ} (lo : -5≤z) (hi : z≤5) (nz : z≠0) :
    jacobiSym z 241=1 := by
  interval_cases z <;> first | contradiction | norm_num

/-- At modulus 1687, both short weights would lose a factor seven.
Every possible pair of quotients then has positive sign at 241. -/
theorem all_lanes {N : ℤ} (sign : jacobiSym N 241= -1) (unit : IsCoprime (7:ℤ) N)
    {j a b c t : ℤ} (ap : 0<a) (ac : a≤41) (nz : t≠0) (tc : |t|≤41)
    (enc : QuadraticCollisionRows.Encodes N 1687 j a b c t) : ¬7∣a := by
  rintro ⟨d,rfl⟩
  have row : (7:ℤ)*241∣(7*d)*j^2-t*N := ⟨j*b-1687*c,by
    unfold QuadraticCollisionRows.Encodes at enc
    linear_combination enc⟩
  have td : (7:ℤ)∣t := by
    obtain ⟨w,hw⟩ := row
    exact unit.dvd_of_dvd_mul_right ⟨d*j^2-241*w,by linear_combination -hw⟩
  obtain ⟨e,rfl⟩ := td
  have square := ProjectedSlopeNonresidues.square_of_direction (ℓ:=241) (by decide : (7:ℤ)≠0)
    (dvd_refl 241) row
  refine ZMod.nonsquare_of_jacobiSym_eq_neg_one (a:=N*d*e) (b:=241) ?_ square
  rw [jacobiSym.mul_left,jacobiSym.mul_left,sign,small_sign (z:=d) (by omega) (by omega) (by omega)]
  obtain ⟨l,h⟩ := abs_le.mp tc
  rw [small_sign (z:=e) (by omega) (by omega) (by omega)]
  decide

/-- Two concrete products pass the public certificate with the same modulus. -/
theorem controls : (jacobiSym 903042877286993 241= -1 ∧ IsCoprime (7:ℤ) 903042877286993) ∧
    (jacobiSym 902701260090041 241= -1 ∧ IsCoprime (7:ℤ) 902701260090041) := by
  norm_num [Int.isCoprime_iff_gcd_eq_one]

end PrimeFactors.SieveDirectionChoice
