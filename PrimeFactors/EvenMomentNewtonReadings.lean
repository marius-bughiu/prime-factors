import PrimeFactors.PeriodicMomentCongruence
import Mathlib.Algebra.Group.ForwardDiff

/-! # Finite Newton readings of a sequence with dyadically divisible differences

The extrapolation is purely combinatorial. Divisibility hypotheses apply
to the forward differences at zero, including the original value at order zero.
-/

namespace PrimeFactors.EvenMomentNewtonReadings

open Finset PeriodicMomentCongruence
open scoped fwdDiff

noncomputable section

/-- The Newton coefficient at order r. -/
noncomputable def coefficient (F : ℕ → ℚ) (r : ℕ) : ℚ := (fwdDiff (1:ℕ))^[r] F 0

/-- Exactly the first r+1 samples occur, with integer weights. -/
theorem coefficient_samples (F : ℕ → ℚ) (r : ℕ) :
    coefficient F r = ∑ j∈range (r+1),((-1:ℤ)^(r-j)*(r.choose j:ℤ)) • F j := by
  simpa [coefficient] using fwdDiff_iter_eq_sum_shift (1:ℕ) F r 0

/-- The rational and integer forward-difference conventions agree. -/
theorem coefficient_cast (f : ℕ → ℤ) (r : ℕ) :
    coefficient (fun t => (f t:ℚ)) r = (((fwdDiff (1:ℕ))^[r] f 0:ℤ):ℚ) := by
  rw [coefficient_samples,fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul]

theorem coefficient_add (F G : ℕ → ℚ) (r : ℕ) :
    coefficient (F+G) r = coefficient F r+coefficient G r := by
  simp [coefficient,Pi.add_apply]

/-- Truncation in the binomial basis uses R initial Newton coefficients. -/
noncomputable def initial (F : ℕ → ℚ) (R t : ℕ) : ℚ :=
  ∑ r∈range R,t.choose r • coefficient F r

private theorem cutoff {k R M : ℕ} {a : ℕ → ℚ}
    (tail : ∀ r, R≤r → a r∈multiples k) (zero : ∀ r, M≤r → a r=0) :
    (∑ r∈range M,a r) - (∑ r∈range R,a r) ∈ multiples k := by
  rcases le_total R M with le|le
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [sum_range_add,add_sub_cancel_left]
    exact (multiples k).sum_mem fun i _ => tail _ (by omega)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [sum_range_add,show (∑ i∈range j,a (M+i))=0 from sum_eq_zero (fun i _ => zero _ (by omega))]
    simpa using (multiples k).zero_mem

/-- All higher differences vanish modulo 2^k, so the previous R coefficients
determine the residue at *every* nonnegative index. -/
theorem truncate {F : ℕ → ℚ} {k R : ℕ} (tail : ∀ r, R≤r → coefficient F r∈multiples k)
    (t : ℕ) : F t-initial F R t ∈ multiples k := by
  have expand : F t=∑ r∈range (t+1),t.choose r • coefficient F r := by
    simpa [coefficient] using shift_eq_sum_fwdDiff_iter (1:ℕ) F t 0
  rw [expand,initial]
  apply cutoff
  · exact fun r le => (multiples k).nsmul_mem (tail r le) _
  · intro r lt
    rw [Nat.choose_eq_zero_of_lt (by omega : t<r),zero_smul]

theorem coefficient_congr {F G : ℕ → ℚ} {k r : ℕ}
    (samples : ∀ j≤r,F j-G j∈multiples k) : coefficient F r-coefficient G r∈multiples k := by
  rw [coefficient_samples,coefficient_samples,←sum_sub_distrib]
  apply (multiples k).sum_mem
  intro j hj
  rw [←smul_sub]
  exact (multiples k).zsmul_mem (samples j (Nat.lt_succ_iff.mp (mem_range.mp hj))) _

/-- The input samples themselves may be supplied only modulo 2^k. No values
of G beyond the first R enter the prediction. -/
theorem from_samples {F G : ℕ → ℚ} {k R : ℕ}
    (tail : ∀ r, R≤r → coefficient F r∈multiples k)
    (samples : ∀ j<R,F j-G j∈multiples k) (t : ℕ) : F t-initial G R t ∈ multiples k := by
  have dif : initial F R t-initial G R t∈multiples k := by
    rw [initial,initial,←sum_sub_distrib]
    apply (multiples k).sum_mem
    intro r hr
    rw [←smul_sub]
    exact (multiples k).nsmul_mem (coefficient_congr (fun j le => samples j (le.trans_lt (mem_range.mp hr)))) _
  simpa only [sub_add_sub_cancel] using (multiples k).add_mem (truncate tail t) dif

/-- A residue of a multiple of 2^e uses at most k-e bits, also when the
original value has an odd denominator. -/
theorem scaled_digit {x : ℚ} {e k : ℕ} (h : x∈multiples e) :
    ∃ v : Fin (2^(k-e)), x-(2:ℚ)^e*(v.val:ℚ)∈multiples k := by
  by_cases enough : k≤e
  · refine ⟨⟨0,by positivity⟩,?_⟩
    simpa using lower enough h
  have le : e≤k := by omega
  let l := k-e
  let M := (2:ℤ)^l
  have mp : 0<M := by dsimp [M]; positivity
  obtain ⟨z,w,ow,eq⟩ := h
  simp only [sub_zero] at eq
  have cop : IsCoprime (2:ℤ) w := by
    obtain ⟨u,hu⟩ := ow
    exact ⟨-u,1,by linarith only [hu]⟩
  obtain ⟨a,b,bez⟩ := cop.pow_left (m:=l)
  let v := ((b*z)%M).toNat
  have val : (v:ℤ)=(b*z)%M := Int.toNat_of_nonneg (Int.emod_nonneg _ mp.ne')
  have small : v<2^l := by
    exact_mod_cast (show (v:ℤ)<(2:ℤ)^l by rw [val]; exact Int.emod_lt_of_pos _ mp)
  refine ⟨⟨v,small⟩,?_⟩
  let q := b*z/M
  have div : (v:ℤ)+M*q=b*z := by rw [val]; exact Int.emod_add_ediv ..
  have id : z-w*v=M*(a*z+w*q) := by
    change a*M+b*w=1 at bez
    linear_combination -z*bez-w*div
  refine ⟨a*z+w*q,w,ow,?_⟩
  have rational : (z:ℚ)-w*v=(2:ℚ)^l*((a*z+w*q:ℤ):ℚ) := by
    exact_mod_cast (show z-w*v=((2^l:ℕ):ℤ)*(a*z+w*q) by push_cast; exact id)
  change (w:ℚ)*(x-(2:ℚ)^e*(v:ℚ)-0)=(2:ℚ)^k*((a*z+w*q:ℤ):ℚ)
  rw [show k=e+l by dsimp [l]; omega,pow_add]
  linear_combination eq+(2:ℚ)^e*rational

/-- One bounded unsigned integer for each scaled difference. -/
abbrev Code (k R : ℕ) (e : ℕ → ℕ) := (i : Fin R) → Fin (2^(k-e i))

/-- Evaluate the encoded polynomial in the binomial basis. -/
noncomputable def decode {k R : ℕ} {e : ℕ → ℕ} (word : Code k R e) (t : ℕ) : ℚ :=
  ∑ i : Fin R,t.choose i • ((2:ℚ)^(e i)*(word i).val)

/-- There exists a single bounded tuple that reproduces all residues of F. -/
theorem encoding {F : ℕ → ℚ} {e : ℕ → ℕ} {k R : ℕ}
    (support : ∀ r,coefficient F r∈multiples (e r)) (cut : ∀ r, R≤r → k≤e r) :
    ∃ word : Code k R e, ∀ t,F t-decode word t∈multiples k := by
  classical
  choose u hu using fun i : Fin R => scaled_digit (k:=k) (support i)
  refine ⟨u,fun t => ?_⟩
  have each : initial F R t-decode u t∈multiples k := by
    rw [initial,←Fin.sum_univ_eq_sum_range,decode,←sum_sub_distrib]
    apply (multiples k).sum_mem
    intro i _
    rw [←smul_sub]
    exact (multiples k).nsmul_mem (hu i) _
  have tail r hr := lower (cut r hr) (support r)
  simpa only [sub_add_sub_cancel] using (multiples k).add_mem (truncate tail t) each

theorem code_card (k R : ℕ) (e : ℕ → ℕ) :
    Fintype.card (Code k R e) = 2^(∑ r∈range R,(k-e r)) := by
  classical
  simp only [Code,Fintype.card_pi,Fintype.card_fin,prod_pow_eq_pow_sum]
  exact congrArg (fun n : ℕ => 2^n) (Fin.sum_univ_eq_sum_range (fun i => k-e i) R)

/-- At 32 bits, 11 samples of one branch and 8 samples of the pair sum
suffice. This tuple also recovers the other branch by subtraction. -/
theorem paired_32 (F G : ℕ → ℚ)
    (single : ∀ r,coefficient F r∈multiples (3*r+1))
    (paired : ∀ r,coefficient (F+G) r∈multiples (4*r+2)) :
    ∃ a : Code 32 11 (fun r => 3*r+1), ∃ b : Code 32 8 (fun r => 4*r+2), ∀ t,
      F t-decode a t∈multiples 32 ∧ G t-(decode b t-decode a t)∈multiples 32 := by
  obtain ⟨a,ha⟩ := encoding single (show ∀ r, 11≤r → 32≤3*r+1 by omega)
  obtain ⟨b,hb⟩ := encoding paired (show ∀ r, 8≤r → 32≤4*r+2 by omega)
  refine ⟨a,b,fun t => ⟨ha t,?_⟩⟩
  have dif := (multiples 32).sub_mem (hb t) (ha t)
  change F t+G t-decode b t-(F t-decode a t)∈multiples 32 at dif
  convert dif using 1
  ring

/-- The two independent word ranges have exactly the indicated sizes. This
bounds storage for the encoding; extra constraints on particular sequences
can restrict which words occur. -/
theorem bits_32 :
    Fintype.card (Code 32 11 (fun r => 3*r+1))=2^176 ∧
    Fintype.card (Code 32 8 (fun r => 4*r+2))=2^128 ∧
    Fintype.card (Code 32 11 (fun r => 3*r+1) × Code 32 8 (fun r => 4*r+2))=2^304 := by
  rw [Fintype.card_prod,code_card,code_card]
  decide +kernel

/-- A single scaled binomial coefficient is zero on all earlier indices
but can change the first subsequent reading. -/
noncomputable def basis (m s t : ℕ) : ℚ := (2:ℚ)^s*(t.choose m:ℚ)

theorem coefficient_basis (m s r : ℕ) :
    coefficient (basis m s) r = if r=m then (2:ℚ)^s else 0 := by
  let f (t : ℕ) : ℤ := t.choose m
  have form : basis m s=(2:ℚ)^s • (fun t => (f t:ℚ)) := by ext t; rfl
  rw [form,coefficient,fwdDiff_iter_const_smul]
  change (2:ℚ)^s*coefficient (fun t => (f t:ℚ)) r=_
  rw [coefficient_cast]
  change (2:ℚ)^s*((((fwdDiff (1:ℕ))^[r] (fun t : ℕ => (t.choose m:ℤ)) 0):ℤ):ℚ)=_
  rw [fwdDiff_iter_choose_zero]
  split <;> simp_all

/-- For the difference hypotheses alone, the last required input index
cannot be omitted. The comparison sequence is identically zero. -/
theorem last_sample {k m : ℕ} (e : ℕ → ℕ) (below : e m<k) :
    (∀ r,coefficient (basis m (e m)) r∈multiples (e r)) ∧
    (∀ t<m,basis m (e m) t=0) ∧ basis m (e m) m∉multiples k := by
  constructor
  · intro r
    rw [coefficient_basis]
    split
    · rename_i same
      subst r
      exact ⟨1,1,by decide,by simp⟩
    · exact (multiples _).zero_mem
  constructor
  · intro t small; simp [basis,Nat.choose_eq_zero_of_lt small]
  · simp only [basis,Nat.choose_self,Nat.cast_one,mul_one]
    intro h
    have hq : NegativeEightMoments.Delta k (((2:ℤ)^(e m):ℤ):ℚ) ((0:ℤ):ℚ) := by simpa using h
    have div := NegativeEightSquareReading.delta_int.mp hq
    rw [sub_zero] at div
    have nd : (2:ℕ)^k ∣ (2:ℕ)^(e m) := by exact_mod_cast div
    have big := Nat.le_of_dvd (show 0<2^(e m) by positivity) nd
    exact (not_le.mpr (Nat.pow_lt_pow_right (by decide : 1<2) below)) big

end

end PrimeFactors.EvenMomentNewtonReadings
