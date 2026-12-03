import PrimeFactors.CubicPowerImageFibers
import PrimeFactors.CubicPowerPermutationCriterion
import PrimeFactors.CubicDiscriminantGate

/-! Exact population of initially regular coefficient rows with repeated
roots after powering, including composite exponents on the cubic torus. -/
namespace PrimeFactors.CubicPowerRamification

open Finset CubicIrreducibleFamily CubicIrreducibleFamilyCount CubicRegularCoefficientCount
open CubicFixedSpectra CubicPowerPermutation CubicPowerImage CubicPowerImageTorus
open scoped Classical
open private base_root from PrimeFactors.CubicPermutationTypeCoverage
open private inverse_exponent restore from PrimeFactors.CubicPowerImage
open private collapsed from PrimeFactors.CubicPowerImageFibers
open private bdiv bpos from PrimeFactors.CubicIrreducibleFamilyCount

variable {p k : ℕ} [Fact p.Prime]

noncomputable def lost (p k : ℕ) [Fact p.Prime] :=
  (regular p).filter (fun r => powerRow k r∉regular p)

private theorem reg {r : Row p} : r∈regular p ↔ (roots r).card=3 := by simp [regular]

private theorem original {r : Row p} (h : powerRow k r∈regular p) : r∈regular p := by
  have cap : (roots r).card≤3:=by
    obtain ⟨a,b,c,h,_,_,_⟩:=CubicFixedSpectra.triple r
    change (spectrum r).toFinset.card≤3
    rw [h];apply (Multiset.toFinset_card_le ..).trans
    simp [CubicRootPermutation.roots]
  rw [reg,roots_power] at h
  have low := card_image_le (s:=roots r) (f:=fun x=>x^k)
  exact reg.mpr (by omega)

/-- A coefficient permutation preserves regularity in both directions. -/
theorem regular_permutation (bij : Function.Bijective (powerRow (p:=p) k)) (r : Row p) :
    powerRow k r∈regular p ↔ r∈regular p := by
  refine ⟨original,?_⟩
  have cop:=(criterion k).mp bij
  have big : 1<CubicRootOrderSharpness.envelope p:=by
    have low:=Nat.pow_le_pow_left (Fact.out : p.Prime).two_le 2
    have pos:=Nat.lcm_pos (by omega : 0<p^2-1) (by omega : 0<p^2+p+1)
    have le:=Nat.le_of_dvd pos (Nat.dvd_lcm_left (p^2-1) (p^2+p+1))
    unfold CubicRootOrderSharpness.envelope;omega
  obtain ⟨v,hv⟩:=Nat.exists_mul_emod_eq_one_of_coprime cop big
  have inv : powerRow v (powerRow k r)=r:=by
    rw [power_comp,congruent r (hv.trans (Nat.mod_eq_of_lt big).symm),power_one]
  intro h;exact original (inv.symm ▸ h)

private theorem triple_singular {r : Row p} (tr : CubicPowerImageFibers.Triple r) : r∉regular p := by
  obtain ⟨x,h⟩:=tr
  intro reg'
  have three:=reg.mp reg'
  change (spectrum r).toFinset.card=3 at three
  simp [h,CubicRootPermutation.roots] at three

/-- An irreducible row collapses precisely when a powered Frobenius
orbit becomes a single scalar cube root. -/
theorem irreducible_loss {r : Row p} (ir : r∈family p) :
    powerRow k r∉regular p ↔ ∃ x∈roots r, x^(k*baseSize p)=1 := by
  constructor
  · intro singular
    have red : powerRow k r∉family p:=fun hr=>singular (reg.mpr (three hr))
    obtain ⟨u,hu,fix⟩:=base_root red
    rw [roots_power] at hu
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hu
    have m : (x^k)^(M p)=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul,(parameters ir hx).2.2,one_pow]
    exact ⟨x,hx,by rw [pow_mul];exact divides_scalar m fix⟩
  · rintro ⟨x,hx,small⟩
    have m : (x^k)^(M p)=1:=by rw [←pow_mul,Nat.mul_comm,pow_mul,(parameters ir hx).2.2,one_pow]
    have fix:=fixes_scalar m (show (x^k)^(baseSize p)=1 by rwa [←pow_mul])
    exact triple_singular ⟨x^k,collapsed ir hx rfl fix⟩

/-- The order bound identifies every newly singular row, assuming only
that the exponent acts invertibly on quadratic and linear roots. -/
theorem local_set (co : k.Coprime (p^2-1)) :
    lost p k=subsetRows p ((M p).gcd (k*baseSize p)) := by
  ext r
  simp only [lost,mem_filter,subsetRows]
  constructor
  · rintro ⟨good,loss⟩
    have ir : r∈family p:=by
      by_contra red
      obtain ⟨v,inv⟩:=inverse_exponent co
      exact loss (original ((restore red inv).symm ▸ good))
    obtain ⟨x,hx,pow⟩:=(irreducible_loss ir).mp loss
    exact ⟨ir,x,hx,orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (parameters ir hx).2.2)
        (orderOf_dvd_iff_pow_eq_one.mpr pow))⟩
  · rintro ⟨ir,x,hx,pow⟩
    exact ⟨reg.mpr (three ir),(irreducible_loss ir).mpr
      ⟨x,hx,orderOf_dvd_iff_pow_eq_one.mp
        ((orderOf_dvd_iff_pow_eq_one.mpr pow).trans (Nat.gcd_dvd_right ..))⟩⟩

/-- Valid for every natural exponent satisfying the coprimality condition. -/
theorem local_count (co : k.Coprime (p^2-1)) :
    3*(lost p k).card=(M p).gcd (k*baseSize p)-baseSize p := by
  rw [local_set co]
  apply subset_count (Nat.gcd_pos_of_pos_left _ (by unfold M;omega)) (Nat.gcd_dvd_left ..)
  exact Nat.dvd_gcd (bdiv p (Fact.out : p.Prime).pos) (dvd_mul_left ..)

/-- At an exceptional prime partner the numerator has g copies of the
(q-1)/3 irreducible inputs collapsing onto each scalar target. -/
theorem exceptional_count (qp : k.Prime) (large : 3<k) (qm : k∣M p) (co : k.Coprime (p^2-1)) :
    3*(lost p k).card=baseSize p*(k-1) := by
  have div:=base_div_quotient qp large qm
  have kd : k*baseSize p∣M p:=by
    rw [←Nat.mul_div_cancel' qm];exact Nat.mul_dvd_mul_left _ div
  rw [local_count co,Nat.gcd_eq_right kd,Nat.mul_sub_left_distrib,mul_one,Nat.mul_comm]

end PrimeFactors.CubicPowerRamification
