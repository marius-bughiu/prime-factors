import PrimeFactors.SparseComplementPopulation
import Mathlib.NumberTheory.Fermat

/-! # A Fermat divisor forced by a three-bit complement

If the bit width itself is a power of two, two nonzero bit positions in
addition to the units bit force a common Fermat divisor. This excludes
all gaps of weight three for primes of that width, starting at four bits. -/
namespace PrimeFactors.ThreeBitComplementObstruction

open Finset MixedPrefixSample SparseComplementPopulation BinaryCarryLocalization
open private PrimeFactors.SparseProductPositions.zero_mem PrimeFactors.SparseProductPositions.within_width
  from PrimeFactors.SparseProductPositions
open private PrimeFactors.SingleBasePopulation.eligible_props PrimeFactors.SingleBasePopulation.half_square
  from PrimeFactors.SingleBasePopulation
open private PrimeFactors.SparseComplementPopulation.pair_cap from PrimeFactors.SparseComplementPopulation
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The odd part of j−i determines which Fermat number divides the
candidate. The Fermat number need not be prime. -/
theorem forced_divisor {m i j n : ℕ} (ij : i<j) (jm : j<2^m)
    (word : n+1+2^i+2^j=2^(2^m)) :
    ∃ t<m, Odd ((j-i)/2^t) ∧ Nat.fermatNumber t∣n := by
  obtain ⟨t,u,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j-i≠0)
  have low : 2^t≤j-i := Nat.le_of_dvd (by omega) ⟨u,form⟩
  have tm := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^t<2^m by omega)
  have into := dvd_prod_of_mem Nat.fermatNumber (mem_range.mpr tm)
  rw [Nat.prod_fermatNumber] at into
  have divideM : Nat.fermatNumber t∣2^(2^m)-1 := by
    simpa only [Nat.fermatNumber,show ∀ x:ℕ, x+1-2=x-1 by omega] using into
  have sumD : Nat.fermatNumber t ∣ 2^i+2^j := by
    have div : Nat.fermatNumber t ∣ 1+2^(2^t*u) := by
      simpa only [Nat.fermatNumber,pow_mul,one_pow,Nat.add_comm 1] using
        odd.nat_add_dvd_pow_add_pow (2^(2^t)) 1
    have ju : j=i+2^t*u := by omega
    simpa only [ju,pow_add,Nat.mul_add,Nat.mul_one] using dvd_mul_of_dvd_right div (2^i)
  refine ⟨t,tm,?_,(Nat.dvd_add_left sumD).mp ?_⟩
  · rwa [form,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  · have eq : n+(2^i+2^j)=2^(2^m)-1 := Nat.eq_sub_of_add_eq
      ((by ac_rfl : n+(2^i+2^j)+1=n+1+2^i+2^j).trans word)
    exact eq ▸ divideM

/-- A genuine h-bit number with h=2^m≥4 exceeds the forced divisor. -/
theorem not_prime {m i j n : ℕ} (wide : 2≤m) (ij : i<j) (jm : j<2^m)
    (full : 2^(2^m-1)≤n) (word : n+1+2^i+2^j=2^(2^m)) : ¬n.Prime := by
  obtain ⟨t,tm,_,dv⟩ := forced_divisor ij jm word
  have four : 4≤2^m := Nat.pow_le_pow_right (by decide : 0<2) wide
  have double : 2^t*2≤2^m := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) tm
  have atLeast : 1≤2^t := Nat.one_le_two_pow
  have more : 2^1≤2^(2^t) := Nat.pow_le_pow_right (by decide) atLeast
  have small : Nat.fermatNumber t < 2^(2^m-1) := calc
    Nat.fermatNumber t < 2^(2^t+1) := by rw [Nat.fermatNumber,pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  intro hp
  rcases hp.eq_one_or_self_of_dvd _ dv with one|self
  · exact Nat.fermatNumber_ne_one t one
  · exact (small.trans_le full).ne self

/-- The sole remaining extra set bit lies between positions 1 and 1022. -/
theorem full_width_shape {p : ℕ} (member : p∈primes) (small : weight p≤3) :
    ∃ i∈Icc 1 1022, gap p=1+2^i := by
  obtain ⟨_,cap,odd⟩ := gap_range member
  obtain ⟨range,hp⟩ := mem_filter.mp member
  obtain ⟨lo,upper⟩ := mem_Ico.mp range
  have whole : p+gap p=2^1024 := by unfold gap; have hu : p≤2^1024 := upper.le.trans_eq (by decide +kernel); omega
  let S := (bits (gap p)).erase 0
  have zero := PrimeFactors.SparseProductPositions.zero_mem odd
  have size : S.card+1=weight p := card_erase_add_one zero
  have place {i : ℕ} (h : i∈S) : i∈Icc 1 1022 := by
    obtain ⟨ne,inside⟩ := mem_erase.mp h
    have bound := mem_range.mp (PrimeFactors.SparseProductPositions.within_width (h:=1022) cap inside)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have sum : (∑ i∈insert 0 S, (2:ℕ)^i)=gap p := by
    rw [show insert 0 S=bits (gap p) from insert_erase zero]
    exact twoPowSum_toFinset_bitIndices _
  have bound : S.card≤2 := by omega
  interval_cases count : S.card
  · rw [card_eq_zero.mp count] at sum
    have one : gap p=1 := by simpa using sum.symm
    have e : p=2^1024-1 := by omega
    have exp := (Nat.prime_of_pow_sub_one_prime (by decide : 1024≠1) (e ▸ hp)).2
    exact False.elim ((by decide : ¬Nat.Prime 1024) exp)
  · obtain ⟨i,eq⟩ := card_eq_one.mp count
    have hi := place (eq ▸ mem_singleton_self i)
    have ne : 0≠i := by have := (mem_Icc.mp hi).1; omega
    exact ⟨i,hi,by simpa [eq,ne] using sum.symm⟩
  · obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp count
    have hi := mem_Icc.mp (place (eq ▸ (by simp : i∈({i,j}:Finset ℕ))))
    have hj := mem_Icc.mp (place (eq ▸ (by simp : j∈({i,j}:Finset ℕ))))
    have i0 : 0≠i := by omega
    have j0 : 0≠j := by omega
    have value : gap p=1+2^i+2^j := by simpa [eq,ne,i0,j0,Nat.add_assoc] using sum.symm
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact False.elim (not_prime (m:=10) (by decide) lt (by omega) lo (by omega) hp)
    · exact False.elim (not_prime (m:=10) (by decide) lt (by omega) lo (by omega) hp)

theorem classification {p : ℕ} (member : p∈primes) : weight p≤3 ↔
    ∃ i∈Icc 1 1022, gap p=1+2^i := by
  refine ⟨full_width_shape member,?_⟩
  rintro ⟨i,hi,eq⟩
  have neq : 0≠i := by have := (mem_Icc.mp hi).1; omega
  have sum : (∑ j∈({0,i}:Finset ℕ), (2:ℕ)^j) = gap p := by simp [eq,neq]
  have support : bits (gap p)=({0,i}:Finset ℕ) := by
    rw [←sum,bits,toFinset_bitIndices_twoPowSum]
  simp [weight,support,neq]

/-- At most one eligible prime per possible exponent. -/
theorem single : (selected 3).card≤1022 := by
  have sub : selected 3 ⊆ (Icc 1 1022).image (fun i : ℕ => 2^1024-(1+2^i)) := by
    intro p mem
    obtain ⟨pm,small⟩ := mem_filter.mp mem
    obtain ⟨i,hi,eq⟩ := full_width_shape pm small
    obtain ⟨_,lt⟩ := mem_Ico.mp (mem_filter.mp pm).1
    have upper : p≤2^1024 := lt.le.trans_eq (by decide +kernel)
    refine mem_image.mpr ⟨i,hi,?_⟩
    unfold gap at eq
    omega
  exact (card_le_card sub).trans (card_image_le.trans_eq (Nat.card_Icc ..))

attribute [local irreducible] anyPartner both eligible primes selected pairs

private theorem any_one : 2^997*(anyPartner 3).card<eligible.card := by
  have sub : anyPartner 3 ⊆ pairs (selected 3) primes := by
    intro z mem
    rw [anyPartner,mem_filter] at mem
    obtain ⟨p,q,_⟩ := PrimeFactors.SingleBasePopulation.eligible_props mem.1
    rw [pairs,mem_filter]
    have sel {v : ℕ} (h : v∈primes) (s : weight v≤3) : v∈selected 3 := by
      rw [selected,mem_filter]; exact ⟨h,s⟩
    exact ⟨mem.1,mem.2.imp (fun a => ⟨sel p a,q⟩) (fun b => ⟨sel q b,p⟩)⟩
  have cap := (card_le_card sub).trans ((PrimeFactors.SparseComplementPopulation.pair_cap ..).trans
    (Nat.mul_le_mul_right _ single))
  apply Nat.lt_of_mul_lt_mul_left (a:=41056)
  calc 41056*(2^997*(anyPartner 3).card) ≤ 41056*(2^997*(1022*primes.card)) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)
       _ = (41056*(2^997*1022))*primes.card := by ac_rfl
       _ ≤ X*primes.card := Nat.mul_le_mul_right _ (by decide +kernel)
       _ < 41056*eligible.card := SquareRootPhasePopulation.marginal

private theorem equal_cap (w k : ℕ) (cap : (selected w).card≤k) : 2*(both w w).card≤k^2 := by
  have bound := PrimeFactors.SingleBasePopulation.half_square (selected w) (both w w) (fun _ => 1)
    (by intro z h; rw [both,pairs,mem_filter] at h
        have lt := (PrimeFactors.SingleBasePopulation.eligible_props h.1).2.2
        rcases h.2 with ⟨p,q⟩|⟨q,p⟩ <;> exact ⟨p,q,lt⟩)
  exact (by simpa using bound : 2*(both w w).card≤(selected w).card^2).trans (Nat.pow_le_pow_left cap _)

private theorem mix_cap : (both 3 4).card≤1022*177911294 := by
  rw [both]
  exact (PrimeFactors.SparseComplementPopulation.pair_cap ..).trans
    (Nat.mul_le_mul single ((SparseComplementPopulation.single 4).trans_eq slot_counts.2))

private theorem norm_bound {e n k : ℕ} (cap : n≤k) (arith : 21000000*(2^e*k)≤2^2046) :
    2^e*n<eligible.card :=
  Nat.lt_of_mul_lt_mul_left (((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans arith).trans_lt
    ChebyshevPrimeSample.eligible_count)

private theorem double_bound {e n k : ℕ} (cap : 2*n≤k) (arith : 21000000*(2^e*k)≤2^2046) :
    2^(e+1)*n<eligible.card := by
  rw [pow_succ,Nat.mul_assoc]
  exact norm_bound cap arith

private theorem both_three : 2^2002*(both 3 3).card<eligible.card := by
  have h := double_bound (e:=2001) (equal_cap 3 1022 single) (by decide +kernel)
  simpa only [show 2001+1=2002 by decide] using h

private theorem mixed : 2^1984*(both 3 4).card<eligible.card := norm_bound mix_cap (by decide +kernel)

/-- Sharper frequencies after excluding the impossible three-bit gaps. -/
theorem frequencies : 2^997*(anyPartner 3).card<eligible.card ∧
    2^2002*(both 3 3).card<eligible.card ∧ 2^1984*(both 3 4).card<eligible.card :=
  ⟨any_one,both_three,mixed⟩

end PrimeFactors.ThreeBitComplementObstruction
