import PrimeFactors.ReciprocalPrefixBlocks
import PrimeFactors.ReciprocalFloorMoments
import PrimeFactors.ModularDivisorPrefix
import PrimeFactors.DivisorGridCutoff

/-! Exact weighted summation on complete runs of the flattened hyperbola.
The mass being computed is the integer prefix of proper divisor sums. -/

namespace PrimeFactors.GroupedDivisorPrefix

open Finset DivisorGridCutoff ModularDivisorPrefix ReciprocalFloorMoments

/-- No congruence restriction or small-coordinate removal remains for this choice. -/
private theorem full (D : ℕ) : bulk D 1 1 0 D = prefixValue D := by
  have complex := (unit_root D).trans (DivisorFourierSupport.grid_support D 1 1)
  simp only [one_mul,one_pow,mul_one,←Nat.cast_sum] at complex
  have val : prefixValue D = ∑ x ∈ DivisorFourierSupport.support D, x.1 := by exact_mod_cast complex
  have setEq : small D 1 1 0 D = DivisorFourierSupport.support D := by
    unfold small DivisorGridControls.keptPairs
    ext x
    simp only [mem_filter,one_mul,one_dvd,and_true]
    constructor
    · exact And.left
    · intro hx
      obtain ⟨_,b,t⟩ := DivisorFourierSupport.mem_support.mp hx
      exact ⟨hx,(min_le_left ..).trans ((Nat.le_mul_of_pos_right x.1 (by omega)).trans t)⟩
  rw [bulk,setEq,val]

/-- Value of one row with both off-diagonal orientations and one diagonal. -/
theorem row_formula {D x : ℕ} (xp : 0<x) (inside : x≤D.sqrt) :
    2*(row D 1 0 x : ℤ) = twiceRow x (D/x : ℕ) := by
  have xy : x≤D/x := (Nat.le_div_iff_mul_le xp).mpr (Nat.le_sqrt.mp inside)
  let n := D/x-x
  have diff : ((n:ℕ):ℤ) = (D/x:ℕ)-(x:ℤ) := by dsimp [n]; exact Nat.cast_sub xy
  have triangle : 2*(∑ t ∈ range n, (t:ℤ)) = (n:ℤ)*((n:ℤ)-1) := by
    by_cases z : n=0
    · simp [z]
    · have eq := sum_range_id_mul_two n
      have le : 1≤n := by omega
      have eq' := congrArg (fun u : ℕ => (u:ℤ)) eq
      push_cast [Nat.cast_sub le] at eq'
      linarith
  unfold row twiceRow
  simp only [one_dvd,if_true,Nat.cast_add,Nat.cast_sum,Nat.cast_one]
  change 2*((x:ℤ)+∑ t ∈ range n,(x+(x+1+(t:ℤ)))) = _
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  rw [←diff]
  linarith only [triangle]

/-- Summing the doubled row masses gives twice the exact ordinary prefix. -/
theorem prefix_rows (D : ℕ) : 2*(prefixValue D : ℤ) =
    ∑ x ∈ Icc 2 D.sqrt, twiceRow x (D/x : ℕ) := by
  have sum := bulk_rows D 1 1 0 D
  rw [full] at sum
  simp only [one_mul,rows,min_eq_left (Nat.sqrt_le_self _)] at sum
  rw [sum,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  obtain ⟨xp,cap⟩ := mem_Icc.mp hx
  exact row_formula (by omega) cap

/-- Exact correspondence between the rational shear and its integer row label. -/
theorem label (D p q x : ℕ) :
    ⌊ReciprocalPrefixBlocks.shear D p q x⌋ = (p*x+(q*D)/x : ℕ) := by
  unfold ReciprocalPrefixBlocks.shear
  rw [←Nat.cast_mul, ←Nat.cast_mul]
  change ⌊((p*x:ℕ):ℚ)+(↑(q*D):ℚ)/↑x⌋=_
  rw [show ((p*x:ℕ):ℚ) = (((p*x:ℕ):ℤ):ℚ) by simp,Int.floor_intCast_add,
    Rat.floor_natCast_div_natCast, Nat.cast_add, Int.natCast_ediv]

/-- On a run, evaluating the three moments once supplies every folded row.
There is no divisor or factor witness among the arguments. -/
theorem run {D p q K left n : ℕ} (qp : 0<q)
    (level : ∀ j<n, K=p*(left+j)+(q*D)/(left+j)) :
    blockMass left n (evaluate n (-(p:ℤ)) ((K:ℤ)-p*left) q) =
      ∑ j ∈ range n, twiceRow ((left:ℤ)+j) (D/(left+j) : ℕ) := by
  rw [folded_evaluation]
  apply sum_congr rfl
  intro j hj
  have kval := level j (mem_range.mp hj)
  have qeq := ReciprocalPrefixBlocks.quotient qp kval
  have delta : p*(left+j) ≤ K := kval ▸ Nat.le_add_right ..
  have cast := congrArg (fun u : ℕ => (u:ℤ)) qeq
  simp only [Int.natCast_ediv,Nat.cast_sub delta,Nat.cast_mul,Nat.cast_add] at cast
  apply congrArg (twiceRow _)
  rw [show -(p:ℤ)*j+((K:ℤ)-p*left)=(K:ℤ)-p*(left+j) by ring]
  exact cast.symm

end PrimeFactors.GroupedDivisorPrefix
