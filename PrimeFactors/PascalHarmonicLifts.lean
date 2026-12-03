import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! The first lift of signed binomial coefficients across intervals of units. -/
namespace PrimeFactors.PascalHarmonicLifts

open Finset

def signed (N k : ℕ) : ℤ := (-1)^k * ((N-1).choose k : ℤ)

/-- The denominator of summand i is i+1, so the first denominator is u+1. -/
noncomputable def harmonic (N u v : ℕ) : ZMod N := ∑ i∈Ico u v, ((i+1 : ℕ) : ZMod N)⁻¹

theorem recurrence {N : ℕ} (pos : 0<N) (k : ℕ) :
    ((k+1 : ℕ):ℤ)*(signed N (k+1)-signed N k)=-(N:ℤ)*signed N k := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  have identity := Nat.succ_mul_choose_eq n k
  rw [Nat.choose_succ_succ] at identity
  have asInt := congrArg (fun x:ℕ=>(x:ℤ)) identity
  push_cast at asInt
  simp only [signed,Nat.succ_sub_one,pow_succ,Nat.cast_succ]
  linear_combination ((-1:ℤ)^k)*asInt

private theorem step {N : ℕ} (pos : 0<N) (k : ℕ) (co : (k+1).Coprime N) :
    ∃ z:ℤ, signed N (k+1)-signed N k=(N:ℤ)*z ∧
      (z:ZMod N)=-(signed N k:ZMod N)*((k+1:ℕ):ZMod N)⁻¹ := by
  have identity := recurrence pos k
  have unit := (ZMod.isUnit_iff_coprime (k+1) N).mpr co
  have reduced := congrArg (Int.castRingHom (ZMod N)) identity
  simp only [map_mul,map_neg,map_sub,map_intCast,Int.coe_castRingHom,Int.cast_natCast,
    ZMod.natCast_self,neg_zero,zero_mul] at reduced
  have van : ((signed N (k+1)-signed N k:ℤ):ZMod N)=0 := by
    rw [Int.cast_sub]
    exact unit.mul_right_eq_zero.mp reduced
  obtain ⟨z,hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp van
  refine ⟨z,hz,?_⟩
  rw [hz] at identity
  have scalar : ((k+1:ℕ):ℤ)*z= -signed N k := by
    apply mul_left_cancel₀ (show (N:ℤ)≠0 by exact_mod_cast pos.ne')
    linear_combination identity
  have field := congrArg (Int.castRingHom (ZMod N)) scalar
  simp only [map_mul,map_neg,Int.coe_castRingHom,Int.cast_natCast] at field
  calc
    (z:ZMod N) = (((k+1:ℕ):ZMod N)*((k+1:ℕ):ZMod N)⁻¹)*z := by rw [ZMod.mul_inv_of_unit _ unit,one_mul]
    _ = _ := by linear_combination ((k+1:ℕ):ZMod N)⁻¹*field

/-- Only the denominators inside the specified interval have to be units.
The starting residue is retained if earlier denominators included nonunits. -/
theorem interval_witness {N u v : ℕ} (pos : 0<N) (order : u≤v)
    (units : ∀ i : ℕ, u ≤ i → i < v → (i+1).Coprime N) :
    ∃ z:ℤ, signed N v-signed N u=(N:ℤ)*z ∧
      (z:ZMod N)=-(signed N u:ZMod N)*harmonic N u v := by
  induction v,order using Nat.le_induction with
  | base => exact ⟨0,by simp,by simp [harmonic]⟩
  | succ v h ih =>
    obtain ⟨a,ha,la⟩:=ih (fun i lo hi=>units i lo (by omega))
    obtain ⟨b,hb,lb⟩:=step pos v (units v h (by omega))
    have shift : (signed N v:ZMod N)=(signed N u:ZMod N) := by
      have eq := congrArg (Int.castRingHom (ZMod N)) ha
      simpa only [map_sub,map_mul,Int.coe_castRingHom,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,sub_eq_zero] using eq
    refine ⟨a+b,by linear_combination ha+hb,?_⟩
    rw [Int.cast_add,la,lb,shift]
    unfold harmonic
    rw [sum_Ico_succ_top h,mul_add]

/-- An explicitly supplied first lift, including the divisibility ensuring
that the integer quotient is exact. -/
theorem interval {N u v : ℕ} (pos : 0<N) (order : u≤v)
    (units : ∀ i : ℕ, u ≤ i → i < v → (i+1).Coprime N) :
    (N:ℤ) ∣ signed N v-signed N u ∧
      (((signed N v-signed N u)/(N:ℤ):ℤ):ZMod N)=-(signed N u:ZMod N)*harmonic N u v := by
  obtain ⟨z,hz,eq⟩:=interval_witness pos order units
  exact ⟨⟨z,hz⟩,by rw [hz,Int.mul_ediv_cancel_left _ (show (N:ℤ)≠0 by exact_mod_cast pos.ne')];exact eq⟩

/-- Before the first nonunit the starting signed binomial is one modulo N. -/
theorem before_nonunit {N u v : ℕ} (pos : 0<N) (order : u≤v)
    (units : ∀ i<v, (i+1).Coprime N) :
    (N:ℤ) ∣ signed N v-signed N u ∧
      (((signed N v-signed N u)/(N:ℤ):ℤ):ZMod N) = -harmonic N u v := by
  obtain ⟨prior,_⟩:=interval pos (Nat.zero_le u) (fun i _ hi=>units i (lt_of_lt_of_le hi order))
  have base := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr prior
  simp only [signed,Nat.choose_zero_right,Nat.cast_one,pow_zero,one_mul,Int.cast_sub,Int.cast_one,sub_eq_zero] at base
  obtain ⟨div,eq⟩:=interval pos order (fun i _ hi=>units i hi)
  exact ⟨div,by simpa only [show (signed N u:ZMod N)=1 from base,neg_mul,one_mul] using eq⟩

theorem semiprime {p q u v : ℕ} (pp:p.Prime) (qp:q.Prime) (sorted:p≤q) (order:u≤v) (small:v<p) :
    ((p*q:ℕ):ℤ) ∣ signed (p*q) v-signed (p*q) u ∧
      (((signed (p*q) v-signed (p*q) u)/((p*q:ℕ):ℤ):ℤ):ZMod (p*q)) = -harmonic (p*q) u v := by
  apply before_nonunit (Nat.mul_pos pp.pos qp.pos) order
  intro i hi
  exact Nat.coprime_mul_iff_right.mpr ⟨(pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm,
    (qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm⟩

/-- The factor from the starting index changes the answer after passing five. -/
theorem selected :
    (signed 35 4 - signed 35 2) / 35 = 1309 ∧
    signed 35 5 % 35 = 29 ∧ (signed 35 6 - signed 35 5) / 35 = 46376 := by
  decide +kernel

end PrimeFactors.PascalHarmonicLifts
