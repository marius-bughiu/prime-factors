import PrimeFactors.NinthPrefixStopping
import PrimeFactors.AdaptivePrefixModulus
import PrimeFactors.Fermat

/-! # Comparing literal prefix terms to the entire balanced midpoint search

These are operation counts for two specified calculations. No estimate of
wall-clock time or lower bound on faster evaluators enters the comparison. -/

namespace PrimeFactors.DirectPrefixMidpointCost

open NinthPrefixStopping

/-- Inclusive number of consecutive midpoint tests up to the true midpoint. -/
def tests (p q : ℕ) := (p+q)/2-ceilSqrt (p*q)+1

theorem true_midpoint {p q : ℕ} (po : Odd p) (qo : Odd q) (order : p≤q) :
    let m:=(p+q)/2
    let d:=(q-p)/2
    ceilSqrt (p*q)≤m ∧ m^2=p*q+d^2 := by
  obtain ⟨a,ha⟩:=po
  obtain ⟨b,hb⟩:=qo
  dsimp only
  have p' : (p+q)/2=a+b+1 := by omega
  have q' : (q-p)/2=b-a := by omega
  have ab : a≤b := by omega
  obtain ⟨c,hc⟩:=Nat.exists_eq_add_of_le ab
  rw [p',q',hc,Nat.add_sub_cancel_left,ha,hb,hc]
  constructor
  · apply ceilSqrt_le_iff.mpr; nlinarith [Nat.zero_le (c^2)]
  · ring

/-- If L=8u is the common lower endpoint and the factors are below 2L,
at most u consecutive midpoint tests reach their actual midpoint. -/
theorem balanced_tests {u p q : ℕ} (large : 8≤u) (bottom : 8*u≤p) (order : p≤q) (top : q<2*(8*u)) :
    tests p q≤u := by
  have width:=AdaptivePrefixModulus.window bottom order top
  have lower : (p*q).sqrt ≤ ceilSqrt (p*q) := by
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt (ceilSqrt_le_iff.mp (le_refl (ceilSqrt (p*q))))
  dsimp [tests]; omega

/-- Necessary denominator size if a literal prefix fits even the number of
midpoint tests. The minimized numerator is allowed to depend on the input. -/
theorem denominator_needed {u p q j H : ℕ} (large : 8≤u) (bottom : 8*u≤p) (order : p≤q)
    (top : q<2*(8*u)) (wide : 2*(8*u)^2≤p*q) (hp : 0<H) (fits : j*(p*q)/H≤tests p q) :
    128*j*u^2 < H*(u+1) := by
  have cap:=balanced_tests large bottom order top
  have bound:= (Nat.div_lt_iff_lt_mul hp).mp (show j*(p*q)/H < u+1 by omega)
  nlinarith only [Nat.mul_le_mul_left j wide,bound]

private def asks : Plan → Bool
  | .stop _ _ => false
  | .ask _ _ => true

private def asksTwice : Plan → Bool
  | .stop _ _ => false
  | .ask e o => asks e && asks o

private theorem starts : ∀ i : Fin 16, asksTwice (policy (8*i.val+1))=true := by decide +kernel

private theorem minimum (t : Plan) (f : ℕ → Bool) (j : ℕ) : j-1≤(t.run f j).2 := by
  induction t generalizing j with
  | stop _ _ => rfl
  | ask e o ie io => simp only [Plan.run]; split <;> first | exact le_trans (by omega) (io (j+1)) | exact le_trans (by omega) (ie (j+1))

/-- No width-128 decision can stop before numerator two. -/
theorem first_two {N : ℕ} (one : N%8=1) (f : ℕ → Bool) : 2≤((policy N).run f 1).2 := by
  let i : Fin 16:=⟨N%128/8,by have:=Nat.mod_lt N (by decide : 0<128); omega⟩
  have eq : 8*i.val+1=N%128 := by dsimp [i]; omega
  have h:=starts i
  rw [eq] at h
  have same : policy (N%128)=policy N := by simp [policy]
  rw [same] at h
  cases ht : policy N with
  | stop => simp [ht,asksTwice] at h
  | ask e o =>
    rw [ht] at h
    cases e <;> cases o <;> try contradiction
    simp only [Plan.run]
    split <;> split <;> exact minimum _ f 3

set_option exponentiation.threshold 4096 in
/-- On every eligible balanced 2048-bit input, even the first possible
successful stop costs at least 2^1021 direct terms per midpoint test. -/
theorem full_width {p q : ℕ} (bottom : 2^1023≤p) (order : p≤q) (top : q<2^1024)
    (wide : 2^2047≤p*q) (one : (p*q)%8=1) :
    let j:=((policy (p*q)).run (observation (p*q)) 1).2
    2^1021*tests p q≤j*(p*q)/128 := by
  have a:=balanced_tests (by decide : 8≤2^1020)
    (show 8*2^1020≤p by simpa using bottom) order (show q<2*(8*2^1020) by simpa using top)
  have b:=first_two one (observation (p*q))
  dsimp only
  apply (Nat.le_div_iff_mul_le (by decide : 0<128)).mpr
  have cost:=Nat.mul_le_mul_right 128 (Nat.mul_le_mul_left (2^1021) a)
  have terms:=Nat.mul_le_mul b wide
  exact le_trans cost (le_trans (by decide) terms)

/-- Integer arithmetic locating the first and successful midpoint in the
20-bit control, with the exact inclusive counts for both calculations. -/
theorem example_532937 : 730^2<532937 ∧ 532937≤731^2 ∧ (523+1019)/2=771 ∧
    771^2=532937+248^2 ∧ 771-731+1=41 ∧ 3*532937/128=12490 := by decide +kernel

end PrimeFactors.DirectPrefixMidpointCost
