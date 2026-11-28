import PrimeFactors.DivisorFourierBlocks

/-!
# Fourier bins with certified off-target coefficients

A public phase selects the degrees congruent to the target modulo the grid
size. Subtracting the exact sum at the other selected degrees preserves the
per-reading error bound. The toy controls below check both the corrections and
the smallest accepted period under two specified off-target tests.

The exact mean also equals an integer sum over allowed factor pairs. In each
folded row it suffices to evaluate one arithmetic progression, if it exists.
The proofs concern this particular finite polynomial and its stated inputs.
-/

namespace PrimeFactors.DivisorGridControls
open Finset DivisorAliasInterval

/-- All degrees in the selected bin, including the target if its phase matches. -/
noncomputable def bin (N m M s : ℕ) := (Icc 2 (m*N)).filter (fun n => M∣n+s)

/-- Exact contribution from degrees other than N. -/
noncomputable def correction (N m M s : ℕ) : ℤ := ∑ n∈(bin N m M s).erase N, coeff n

/-- The exact complex Fourier mean independently of any factorization of N. -/
theorem exact_bin {N m M s : ℕ} (mp : 0<M) {ω : ℂ} (root : IsPrimitiveRoot ω M) :
    (∑ j∈range M,(ω^j)^s*gridPolynomial N m (ω^j))/M =
      ∑ n∈bin N m M s,(coeff n:ℂ) := by
  apply (div_eq_iff (by exact_mod_cast mp.ne' : (M:ℂ)≠0)).mpr
  have g := CircularCoefficientFilter.finite_filter root (Icc 2 (m*N)) (fun n => (coeff n:ℂ)) 1 s
  simpa only [one_mul,one_pow,mul_one,gridPolynomial,bin,mul_comm (M:ℂ)] using g

/-- Removing the certified off-target sum gives the target to the original accuracy. -/
theorem corrected_bin {N m M s : ℕ} (size : 2≤N) (multiple : 0<m) (mp : 0<M)
    (phase : M∣N+s) {ω : ℂ} (root : IsPrimitiveRoot ω M) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range (M/2+1), |Y j-((ω^j)^s*gridPolynomial N m (ω^j)).re|≤ε) :
    |(∑ j∈range M,Y (min j (M-j)))/M-correction N m M s-(coeff N:ℝ)|≤ε := by
  have mem : N∈bin N m M s :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨size,by simpa using Nat.mul_le_mul_right N multiple⟩,phase⟩
  have rest := (bin N m M s).sum_erase_add coeff mem
  have total : (∑ n∈bin N m M s,(coeff n:ℂ)) = (correction N m M s:ℂ)+coeff N := by
    exact_mod_cast rest.symm
  have g := (div_eq_iff (by exact_mod_cast mp.ne' : (M:ℂ)≠0)).mp (exact_bin (N:=N) (m:=m) (s:=s) mp root)
  rw [total,mul_comm] at g
  have re := congrArg Complex.re g
  have approx := mirrored_mean mp (fun j jm => phased_conjugate root mp jm) (by
    simpa [Complex.re_sum] using re) Y enc
  rw [sub_sub]
  exact approx

/-- The ordered proper pairs left by the selected Fourier bin. -/
noncomputable def keptPairs (N m M s : ℕ) :=
  (DivisorFourierSupport.support (m*N)).filter fun x => M∣x.1*x.2+s

/-- The exact mean can be computed by adding first coordinates at the matching
pairs, without evaluating complex roots. -/
theorem exact_pairs {N m M s : ℕ} (mp : 0<M) {ω : ℂ} (root : IsPrimitiveRoot ω M) :
    (∑ j∈range M,(ω^j)^s*gridPolynomial N m (ω^j))/M =
    ∑ x∈keptPairs N m M s,(x.1:ℂ) := by
  have span : keptPairs N m M s = (bin N m M s).biUnion DivisorFourierSupport.pairs := by
    ext x
    constructor
    · intro h
      obtain ⟨sup,congr⟩ := mem_filter.mp h
      obtain ⟨a,b,hi⟩ := DivisorFourierSupport.mem_support.mp sup
      have low : 2≤x.1*x.2 := a.trans (Nat.le_mul_of_pos_right _ (by omega))
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mem_Icc.mpr ⟨low,hi⟩,congr⟩,
        (DivisorFourierSupport.mem_pairs low).mpr ⟨a,b,rfl⟩⟩
    · intro h
      obtain ⟨v,vm,xm⟩ := mem_biUnion.mp h
      obtain ⟨⟨lo,hi⟩,congr⟩ := (by simpa only [bin,mem_filter,mem_Icc] using vm :
        (2≤v ∧ v≤m*N) ∧ M∣v+s)
      obtain ⟨a,b,prod⟩ := (DivisorFourierSupport.mem_pairs lo).mp xm
      exact mem_filter.mpr ⟨DivisorFourierSupport.mem_support.mpr ⟨a,b,prod ▸ hi⟩,prod ▸ congr⟩
  rw [exact_bin mp root,span,sum_biUnion]
  · apply sum_congr rfl
    intro n nm
    exact_mod_cast DivisorFourierSupport.coeff_pairs (mem_Icc.mp (mem_filter.mp nm).1).1
  · intro i im j jm ne
    apply disjoint_left.mpr
    intro x ix jx
    have degree {d : ℕ} (dm : d∈bin N m M s) (xm : x∈DivisorFourierSupport.pairs d) :=
      ((DivisorFourierSupport.mem_pairs (mem_Icc.mp (mem_filter.mp dm).1).1).mp xm).2.2
    exact ne ((degree im ix).symm.trans (degree jm jx))

/-- Pair the two orientations in the exact mean. The upper triangle is precisely
the domain described by `DivisorFourierBlocks.upper_domain`, restricted to the bin. -/
theorem exact_folded {N m M s : ℕ} (mp : 0<M) {ω : ℂ} (root : IsPrimitiveRoot ω M) :
    (∑ j∈range M,(ω^j)^s*gridPolynomial N m (ω^j))/M =
      (∑ x∈(keptPairs N m M s).filter (fun x => x.1=x.2),(x.1:ℂ)) +
        ∑ x∈(keptPairs N m M s).filter (fun x => x.1<x.2),((x.1:ℂ)+x.2) := by
  rw [exact_pairs mp root]
  have sym (x : ℕ×ℕ) (h : x∈keptPairs N m M s) : x.swap∈keptPairs N m M s := by
    obtain ⟨sup,hmod⟩ := mem_filter.mp h
    obtain ⟨a,b,hi⟩ := DivisorFourierSupport.mem_support.mp sup
    have changeProd : x.swap.1*x.swap.2=x.1*x.2 := Nat.mul_comm ..
    exact mem_filter.mpr ⟨DivisorFourierSupport.mem_support.mpr ⟨b,a,changeProd ▸ hi⟩,changeProd ▸ hmod⟩
  simpa only [mul_one] using DivisorFourierBlocks.fold (keptPairs N m M s) sym (fun _ => (1:ℂ))

/-- Evaluate the contribution of a folded row to the exact mean. The finite
sum on the right has at most one term even for composite grid size M. -/
theorem projected_row (a b n M s : ℕ) (mp : 0<M) :
    let r := M/a.gcd M
    let starts := (range (min r n)).filter (fun u => M∣a*(b+u)+s)
    (∑ t∈range n, if M∣a*(b+t)+s then ((a+b+t:ℕ):ℝ) else 0) =
      (∑ u∈starts, ((DivisorFourierBlocks.count n r u*(a+b+u)+
        r*(DivisorFourierBlocks.count n r u*(DivisorFourierBlocks.count n r u-1)/2):ℕ):ℝ)) ∧
    starts.card≤1 := by
  dsimp only
  let r := M/a.gcd M
  have rp : 0<r := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_right a M)) (Nat.gcd_pos_of_pos_right _ mp)
  constructor
  · rw [sum_filter]
    have g := DivisorFourierBlocks.row_sum a b n M r s rp (DivisorFourierBlocks.period_dvd a M)
      (fun j => if j=0 then 1 else 0)
    simpa only [Nat.dvd_iff_mod_eq_zero,mul_ite,mul_one,mul_zero,r] using g
  · apply card_le_one.mpr
    intro u um v vm
    obtain ⟨ul,ud⟩ := mem_filter.mp um
    obtain ⟨vl,vd⟩ := mem_filter.mp vm
    have z : b+u ≡ b+v [MOD r] := DivisorFourierBlocks.same_class mp
      (Nat.dvd_iff_mod_eq_zero.mp ud) (Nat.dvd_iff_mod_eq_zero.mp vd)
    have rem : u%r=v%r := z.add_left_cancel' b
    exact (Nat.mod_eq_of_lt (lt_min_iff.mp (mem_range.mp ul)).1).symm.trans
      (rem.trans (Nat.mod_eq_of_lt (lt_min_iff.mp (mem_range.mp vl)).1))

/-- Every divisor left after excluding factors 2 and 3 is one or prime.
The next theorem identifies this test with testing the fully stripped cofactor. -/
def wheel23 (n : ℕ) : Prop := ∀ d∈n.divisors, d.Coprime 6 → d=1 ∨ d.Prime

private noncomputable instance wheelDecidable (n : ℕ) : Decidable (wheel23 n) := by
  unfold wheel23
  infer_instance

theorem wheel23_iff_residual (a b : ℕ) {t : ℕ} (pos : 0<t) (cop : t.Coprime 6) :
    wheel23 (2^a*3^b*t) ↔ t=1 ∨ t.Prime := by
  constructor
  · intro h
    exact h t (Nat.mem_divisors.mpr ⟨dvd_mul_left ..,by positivity⟩) cop
  · intro pass d dm dc
    have c2 := dc.coprime_dvd_right (by decide : 2∣6)
    have c3 := dc.coprime_dvd_right (by decide : 3∣6)
    have c : d.Coprime (2^a*3^b) := (c2.pow_right a).mul_right (c3.pow_right b)
    have dt : d∣t := c.dvd_of_dvd_mul_left (Nat.mem_divisors.mp dm).1
    rcases pass with rfl | prime
    · exact Or.inl (Nat.dvd_one.mp dt)
    · rcases prime.eq_one_or_self_of_dvd d dt with one | rfl
      · exact Or.inl one
      · exact Or.inr prime

/-- All selected degrees other than N satisfy the specified acceptance rule. -/
def accepts (rule : ℕ→Prop) (N M : ℕ) : Prop :=
  ∀ v∈Icc 2 (4*N), v≠N → v%M=N%M → rule v

/-- The least positive period whose off-target degrees all satisfy the rule. -/
def minimum (rule : ℕ→Prop) (N M : ℕ) : Prop :=
  0<M ∧ accepts rule N M ∧ ∀ k∈Ico 1 M, ¬accepts rule N k

private noncomputable instance acceptsDecidable (rule : ℕ→Prop) [DecidablePred rule] (N M : ℕ) :
    Decidable (accepts rule N M) := by
  unfold accepts
  infer_instance

private noncomputable instance minimumDecidable (rule : ℕ→Prop) [DecidablePred rule] (N M : ℕ) :
    Decidable (minimum rule N M) := by
  unfold minimum
  infer_instance

/-- Exact minimum grid sizes for the prime-only rule on three fixed inputs. -/
theorem prime_minima : minimum Nat.Prime 35 24 ∧ minimum Nat.Prime 77 60 ∧
    minimum Nat.Prime 91 60 := by
  decide +kernel

/-- Exact minimum grid sizes when all 2- and 3-factors may be removed. -/
theorem corrected_minima : minimum wheel23 35 11 ∧ minimum wheel23 77 25 ∧
    minimum wheel23 91 40 := by
  decide +kernel

/-- Only the off-target degrees enter these correction sums. -/
theorem corrections : correction 35 4 11 9=530 ∧ correction 77 4 25 23=1110 ∧
    correction 91 4 40 29=208 := by decide +kernel

/-- Six independent phase-weighted readings suffice on the corrected 11-point grid. -/
theorem short35 {ω : ℂ} (root : IsPrimitiveRoot ω 11) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 6, |Y j-((ω^j)^9*polynomialValue 35 (ω^j)).re|≤ε) :
    |(∑ j∈range 11,Y (min j (11-j)))/11-530-(12:ℝ)|≤ε := by
  have bd := corrected_bin (N:=35) (m:=4) (M:=11) (s:=9) (by decide) (by decide)
    (by decide) (by decide) root Y enc
  rw [corrections.1,show coeff 35=12 by decide +kernel] at bd
  exact_mod_cast bd

/-- Thirteen independent readings suffice on the corrected 25-point grid. -/
theorem short77 {ω : ℂ} (root : IsPrimitiveRoot ω 25) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 13, |Y j-((ω^j)^23*polynomialValue 77 (ω^j)).re|≤ε) :
    |(∑ j∈range 25,Y (min j (25-j)))/25-1110-(18:ℝ)|≤ε := by
  have bd := corrected_bin (N:=77) (m:=4) (M:=25) (s:=23) (by decide) (by decide)
    (by decide) (by decide) root Y enc
  rw [corrections.2.1,show coeff 77=18 by decide +kernel] at bd
  exact_mod_cast bd

/-- Twenty-one independent readings suffice on the corrected 40-point grid. -/
theorem short91 {ω : ℂ} (root : IsPrimitiveRoot ω 40) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 21, |Y j-((ω^j)^29*polynomialValue 91 (ω^j)).re|≤ε) :
    |(∑ j∈range 40,Y (min j (40-j)))/40-208-(20:ℝ)|≤ε := by
  have bd := corrected_bin (N:=91) (m:=4) (M:=40) (s:=29) (by decide) (by decide)
    (by decide) (by decide) root Y enc
  rw [corrections.2.2,show coeff 91=20 by decide +kernel] at bd
  exact_mod_cast bd

/-- The prime-only period for the third control selects five other degrees, all prime. -/
theorem prime91 {ω : ℂ} (root : IsPrimitiveRoot ω 60) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 31, |Y j-((ω^j)^29*polynomialValue 91 (ω^j)).re|≤ε) :
    |(∑ j∈range 60,Y (min j (60-j)))/60-(20:ℝ)|≤ε := by
  have bd := isolated_bin (N:=91) (m:=4) (M:=60) (s:=29) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) root Y enc
  rw [show coeff 91=20 by decide +kernel] at bd
  exact_mod_cast bd

end PrimeFactors.DivisorGridControls
