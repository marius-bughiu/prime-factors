import PrimeFactors.TiltedHexagon
import PrimeFactors.TiltedOrientation
import Mathlib.Tactic

/-! When a polygon narrows from left to right, the number of admissible
integer abscissae need only be bounded up to each vertical cut. -/
namespace PrimeFactors.TiltedSliceMass
open Finset

/-- Subtract the last height. Summation by parts leaves one nonnegative
drop at each cut, multiplied by a prefix count. -/
private theorem correction (f g w : ℕ → ℤ) (n : ℕ)
    (partialBound : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, g i)
    (fall : ∀ i < n, w (i+1) ≤ w i) :
    (∑ i ∈ range n, f i*w i) - (∑ i ∈ range n, f i)*w n ≤
      (∑ i ∈ range n, g i*w i) - (∑ i ∈ range n, g i)*w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => partialBound i (by omega)) (fun i hi => fall i (by omega))
    have step := mul_le_mul_of_nonneg_right (partialBound (n+1) le_rfl)
      (sub_nonneg.mpr (fall n (by omega)))
    simp only [sum_range_succ] at step ⊢
    linarith

theorem weighted (f g w : ℕ → ℤ) (n : ℕ)
    (partialBound : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, g i)
    (fall : ∀ i < n, w (i+1) ≤ w i) (last : 0 ≤ w n) :
    ∑ i ∈ range n, f i*w i ≤ ∑ i ∈ range n, g i*w i := by
  have work := correction f g w n partialBound fall
  have endcap := mul_le_mul_of_nonneg_right (partialBound n le_rfl) last
  linarith

/-- For X_i abscissae per slice, let D be the integer spacing between
allowed first coefficients. Use bD times each prefix count ≤ kK. -/
theorem slices (X w : ℕ → ℤ) (b : ℕ) (D K : ℤ)
    (partialBound : ∀ k ≤ b, b*D*(∑ i ∈ range k, X i) ≤ k*K)
    (fall : ∀ i < b, w (i+1) ≤ w i) (last : 0 ≤ w b) :
    b*D*(∑ i ∈ range b, X i*w i) ≤ K*(∑ i ∈ range b, w i) := by
  have p : ∀ k ≤ b, ∑ i ∈ range k, b*D*X i ≤ ∑ _i ∈ range k, K := by
    intro k hk
    simpa [←mul_sum] using partialBound k hk
  have h := weighted (fun i => b*D*X i) (fun _ => K) w b p fall last
  simpa only [mul_assoc, ←mul_sum] using h

/-- Slice widths with a common scaling of 63b/R. The extra endpoint
at i=b is used only in the summation-by-parts argument. -/
noncomputable def span (b i : ℕ) : ℤ :=
  1512 + min (252*(b:ℤ)) (336*(b-i-1)) + min (252*(b:ℤ)) (432*(b-i))

theorem width (R : ℤ) (b i : ℕ) :
    TiltedHexagon.upper R b i - TiltedHexagon.lower R b i = R * span b i := by
  unfold TiltedHexagon.upper TiltedHexagon.lower span
  ring

theorem sloping (X : ℕ → ℤ) (b : ℕ) (D K : ℤ)
    (prefixBound : ∀ k ≤ b, b*D*(∑ i ∈ range k, X i) ≤ k*K) :
    b*D*(∑ i ∈ range b, X i*span b i) ≤ K*(∑ i ∈ range b, span b i) := by
  apply slices X (span b) b D K prefixBound
  · intro i _
    unfold span
    omega
  · unfold span
    omega

open TiltedPrefix
set_option exponentiation.threshold 4096

abbrev radius : ℕ := 4428037042907607702136863095419390363738054292104660687593354
abbrev height : ℕ := 3123995150637000002478888515005047618809582687375397086851353910623243398333325559849578777869484798356933422038417717415348
abbrev duration : ℕ := 5083610

theorem parameters :
    let m := TiltedNested.modulus
    16*(radius-1)^2 < 3*m ∧ 3*m ≤ 16*radius^2 ∧
    6*m < radius*(32*radius+2) ∧ 4*radius < 12*m ∧
    103*radius*2^1024 < 50*(24*m^2)*(2*height-1) ∧
    (2*height+2*period-3)/period = duration ∧
    period*duration < TiltedUnordered.limit ∧
    1000*(2*height-1) < 809*(2*TiltedUnordered.height-1) ∧
    65*(6*m)^2 < 2^822 ∧
    ((List.range 28).map (span 28)).sum = 305712 := by
  decide +kernel

/-- Each row gives the last failure count, the cell and record bounds
rounded up in units of 2^360, and the number of blocks to use. -/
noncomputable def plan : List Block :=
  -- BEGIN GROUPS
  [(4, 296065, 6488092489237, 1),
   (5, 811568, 229621768149, 4),
   (6, 2304994, 19125567599, 26),
   (7, 5501295, 1358655909, 148),
   (8, 11258774, 86245182, 840),
   (9, 20063505, 4619274, 4837),
   (10, 31507830, 236637, 27186),
   (11, 44024493, 20768, 145246),
   (12, 55161142, 10331, 363115),
   (14, 126396293, 8244, 423635),
   (16, 111163569, 4650, 462147),
   (18, 69489704, 2016, 508361),
   (20, 31550627, 668, 564846),
   (22, 10571706, 169, 635452),
   (25, 3000433, 33, 726230),
   (28, 212649, 2, 847269),
   (31, 8137, 1, 1016722),
   (36, 170, 1, 1270903),
   (42, 1, 1, 1694537),
   (52, 1, 1, 2541805),
   (56, 1, 1, 5083610)]
  -- END GROUPS

/-- Arithmetic on the supplied 21 groups. The bounds fed into each
group come from a separate calculation with integer polynomials. -/
theorem price :
    validAt duration 0 0 plan = true ∧
    chargeAt duration 0 plan * 2^360 = 26138914562206615135348629667696348736356838678628903735116185660004997168441957514075967632109653145166197681847982358528 ∧
    108*(chargeAt duration 0 plan * 2^360) < 10*previous ∧
    1000*chargeAt duration 0 plan < 951*chargeAt TiltedOrientation.duration 0 TiltedOrientation.plan := by
  decide +kernel

theorem control :
    50500001*51600517 = 2605826160100517 ∧
    TiltedOrbits.digits [11,7,5] 51600517 < TiltedOrbits.digits [11,7,5] 50500001 ∧
    51600517 % 385 = 122 ∧
    89*51600517+83*50500001 = 7947957096+24*385^2*235 := by
  decide +kernel

end PrimeFactors.TiltedSliceMass
