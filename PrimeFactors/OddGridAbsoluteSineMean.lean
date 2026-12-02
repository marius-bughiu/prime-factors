import PrimeFactors.OddGridDegreeTwentyFive
import PrimeFactors.OddGridRankOneSpectrum
import PrimeFactors.OddGridHalfSineMoment
import PrimeFactors.CyclicReciprocalChordMass

/-! A rational lower bound on the finite absolute mean of the degree-25
odd polynomial, using the exact positive sine coefficients and half-grid sums. -/
namespace PrimeFactors.OddGridAbsoluteSineMean

open Finset OddPrefixSineWave OddGridPolynomialCertificate OddGridRankOneSpectrum
open private sine_neg from PrimeFactors.OddPrefixSineSites

/-- The real sine expansion, with positive coefficients. -/
theorem real_spectrum {d : ℕ} [NeZero d] (x : ZMod d) :
    (scale:ℝ)*poly (sine x)=∑ i : Fin 13,(amplitude i:ℝ)*sine (((2*i.val+1:ℕ):ZMod d)*x) := by
  have h := fourier x
  rw [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib] at h
  have pair (i : Fin 13) : (signed (true,i):ℂ)*ZMod.stdAddChar ((index (true,i):ZMod d)*x)+
      (signed (false,i):ℂ)*ZMod.stdAddChar ((index (false,i):ZMod d)*x)=
      2*Complex.I*((amplitude i:ℂ)*(sine (((2*i.val+1:ℕ):ZMod d)*x):ℂ)) := by
    simp only [signed,index,if_true,Bool.not_eq_true,Bool.false_eq_true,if_false,Int.cast_natCast,Int.cast_neg,neg_mul]
    have rs := difference (((2*i.val+1:ℕ):ZMod d)*x)
    linear_combination (amplitude i:ℂ)*rs
  simp only [pair,←mul_sum] at h
  apply Complex.ofReal_injective
  push_cast
  rw [mul_assoc (2*Complex.I)] at h
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
    mul_left_cancel₀ (by simp : (2:ℂ)*Complex.I≠0) h

private theorem half_grid {d : ℕ} [NeZero d] (od : Odd d) (f : ZMod d→ℝ) (zero : f 0=0)
    (even : ∀j,f (-j)=f j) : ∑ t : ZMod d,f t = 2*∑j∈range (d/2), f ((j:ZMod d)+1) := by
  let H := d/2
  have size : H+1+H=d := by dsimp [H]; have := Nat.odd_iff.mp od; omega
  let g (j : ℕ) := f (j:ZMod d)
  have all' := CyclicReciprocalChordMass.sum_val (N:=d) g
  simp only [g,ZMod.natCast_zmod_val] at all'
  calc _ = ∑ j∈range (H+1+H),g j := by rw [size]; exact all'
       _ = (∑j∈range H,g (j+1))+(∑j∈range H,g (H+1+j)) := by
         rw [sum_range_add,sum_range_succ' _ H,show g 0=0 by simpa [g] using zero,add_zero]
       _ = 2*∑j∈range H,f ((j:ZMod d)+1) := by
         have reflection : (∑j∈range H,g (H+1+j))=∑j∈range H,g (j+1) := by
           rw [←sum_range_reflect (fun j=>g (j+1)) H]
           apply sum_congr rfl; intro j hj
           have lt := mem_range.mp hj
           have stop : H+1+j+(H-1-j+1)=d := by omega
           have sum0 : ((H+1+j:ℕ):ZMod d)+((H-1-j+1:ℕ):ZMod d)=0 := by
             rw [←Nat.cast_add,stop,ZMod.natCast_self]
           dsimp only [g]; rw [eq_neg_of_add_eq_zero_left sum0,even]
         rw [reflection,←two_mul]; simp [g]

private theorem numeric : (377:ℚ)/400*scale ≤ ∑i : Fin 13,(amplitude i:ℚ)*
    ((7/11:ℚ)/(2*i.val+1)-(11/14:ℚ)*(2*i.val+1)/51^2) := by decide +kernel

/-- At every width above fifty, the complete absolute mean exceeds 0.9425. -/
theorem absolute_mean {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (u : (ZMod d)ˣ) :
    (d:ℝ)*(377/400:ℝ) ≤ ∑ t : ZMod d, |poly (sine (t*u.val))| := by
  let f (t : ZMod d) := |poly (sine t)|
  have per := Equiv.sum_comp u.mulRight f
  change (∑t : ZMod d, f (t*u.val))=∑t : ZMod d,f t at per
  change _ ≤ ∑t : ZMod d, f (t*u.val)
  rw [per,half_grid od f (by simp [f,sine,zero]) (fun x=>by simp [f,sine_neg,neg])]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (d/2)) (fun (j : ℕ) _=>le_abs_self (poly (sine ((j:ZMod d)+1))))) (by norm_num : (0:ℝ)≤2))
  have sc : (0:ℝ)<scale := by norm_num [scale]
  apply le_of_mul_le_mul_left (a:=(scale:ℝ)) _ sc
  have calc' := Rat.cast_le (K:=ℝ) |>.mpr numeric
  push_cast at calc'
  calc (scale:ℝ)*((d:ℝ)*(377/400:ℝ)) = d*(377/400*scale) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left calc' (show (0:ℝ)≤d by positivity)
       _ ≤ ∑i : Fin 13, (amplitude i:ℝ)*(2*∑j∈range (d/2),sine (((2*i.val+1:ℕ):ZMod d)*((j:ZMod d)+1))) := by
         rw [mul_sum]; apply sum_le_sum; intro i _
         have h := OddGridHalfSineMoment.lower od wide (show Odd (2*i.val+1) from ⟨i.val,rfl⟩) (by omega : 2*i.val+1≤25)
         push_cast at h
         simpa only [mul_left_comm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (amplitude i): (0:ℝ)≤_)
       _ = _ := by
         conv_rhs => rw [mul_left_comm,mul_sum]
         simp only [mul_sum,real_spectrum]
         rw [sum_comm]
         apply sum_congr rfl; intro j _
         apply sum_congr rfl; intro i _; ring

/-- The unconditional error for any four unit frequencies. -/
theorem finite_error {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ) :
    |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)-
        ∑t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
          poly (sine (t*c.val))*poly (sine (t*e.val))| ≤ 4*((d:ℝ)-1-d*(377/400:ℝ)) :=
  OddGridDegreeTwentyFive.of_absolute_mean od a b c e _ (absolute_mean od wide)

/-- The positive sine coefficients further localize a discrepancy whenever
no four odd modes through 25 cancel. -/
theorem prefix_count {d J : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : OddGridHarmonics.NoRelation 25 a.val b.val c.val e.val) (half : J≤d/2) :
    400*J < 123*d+400*(OddGridDegreeTwentyFive.sites a b c e J).card := by
  have corr := (le_abs_self _).trans (finite_error od wide a b c e)
  rw [OddGridDegreeTwentyFive.zero_mean free,sub_zero] at corr
  have rd : 77*(d:ℝ)<400*(OddGridNearHalf.distance a b c e:ℝ) := by linarith only [corr]
  have cap := OddGridDegreeTwentyFive.suffix_cap (J:=J) a b c e
  have nd : 77*d<400*OddGridNearHalf.distance a b c e := by exact_mod_cast rd
  omega

theorem many_third {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : OddGridHarmonics.NoRelation 25 a.val b.val c.val e.val) :
    31*d<1200*(OddGridDegreeTwentyFive.sites a b c e ((d+2)/3)).card := by
  have h := prefix_count (J:=(d+2)/3) od wide a b c e free (by omega)
  omega

end PrimeFactors.OddGridAbsoluteSineMean
