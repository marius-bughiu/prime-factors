import PrimeFactors.GroupedDivisorPrefix

/-! # Certifying a constant run by two quadratic intervals

For positive x, a strict sublevel of floor(p*x+q*D/x) is one closed integer
interval, possibly empty. A run with label K lies inside the sublevel for K+1
and misses the sublevel for K. The two interval tests use at most two integer
square roots, independently of the number of rows.
-/

namespace PrimeFactors.GroupedPrefixCertificate

/-- Inclusive endpoints of the strict sublevel at c among positive coordinates.
An inverted pair represents an empty interval. -/
def band (D p q c : ℕ) : ℤ × ℤ :=
  let Δ := (c:ℤ)^2-4*(p:ℤ)*q*D
  if 0<Δ then
    let s : ℤ := (Δ-1).toNat.sqrt
    (-((s-c)/(2*p)), (c+s)/(2*p))
  else (1,0)

/-- The endpoints use strict comparisons before rounding. This handles both
integer roots and an empty band with a positive discriminant. -/
theorem band_iff (D q c : ℕ) {p x : ℕ} (pp : 0<p) (xp : 0<x) :
    p*x+(q*D)/x < c ↔
      (band D p q c).1 ≤ x ∧ (x:ℤ) ≤ (band D p q c).2 := by
  have cast : p*x+(q*D)/x<c ↔ (p:ℤ)*x+((q:ℤ)*D)/x<c := by exact_mod_cast Iff.rfl
  rw [cast,ReciprocalSlopeApproximation.floor_below (by exact_mod_cast xp),
    ReciprocalSlopeApproximation.integer_band (by exact_mod_cast pp) (by exact_mod_cast xp)]
  unfold band
  dsimp only
  split <;> rename_i disc
  · exact ⟨fun h => h.2, fun h => ⟨disc,h⟩⟩
  · exact ⟨fun h => (disc h.1).elim, fun h => by dsimp only at h; omega⟩

private theorem interval_iff {u v i j l r : ℤ} (lr : l≤r) :
    (u≤l ∧ r≤v ∧ (j < i ∨ r < i ∨ j < l)) ↔
      ∀ x : ℤ, l≤x → x≤r → (u≤x ∧ x≤v) ∧ ¬(i≤x ∧ x≤j) := by
  constructor
  · intro conditions x lx xr
    omega
  · intro all
    have atLeft := all l le_rfl lr
    have atRight := all r lr le_rfl
    refine ⟨atLeft.1.1,atRight.1.2,?_⟩
    by_contra! overlap
    have atOverlap := all (max l i) (le_max_left ..) (max_le lr (by omega))
    exact atOverlap.2 ⟨le_max_right ..,max_le (by omega) (by omega)⟩

/-- Check an inclusive run starting at left, of length n, against both
sublevels. The lower sublevel may be empty or lie on either side of the run. -/
def checkRun (D p q K left n : ℕ) : Bool :=
  if 0<p ∧ 0<left ∧ 0<n then
    let upper := band D p q (K+1)
    let lower := band D p q K
    let last := left+n-1
    decide (upper.1 ≤ left ∧ (last:ℤ) ≤ upper.2 ∧
      (lower.2 < lower.1 ∨ (last:ℤ) < lower.1 ∨ lower.2 < left))
  else false

/-- For nonempty positive-coordinate intervals and positive p, the checker
accepts exactly the constant runs, including runs ending at an exact crossing. -/
theorem checkRun_iff {D p q K left n : ℕ} (pp : 0<p) (lp : 0<left) (np : 0<n) :
    checkRun D p q K left n = true ↔
      ∀ j<n, K=p*(left+j)+(q*D)/(left+j) := by
  let U := band D p q (K+1)
  let L := band D p q K
  let last := left+n-1
  have inside (x : ℕ) (xp : 0<x) :
      K=p*x+(q*D)/x ↔ (U.1≤x ∧ (x:ℤ)≤U.2) ∧ ¬(L.1≤x ∧ (x:ℤ)≤L.2) := by
    rw [show U=band D p q (K+1) from rfl,show L=band D p q K from rfl,
      ←band_iff D q _ pp xp,←band_iff D q _ pp xp]
    omega
  have ends : (left:ℤ)≤last := by exact_mod_cast (show left≤left+n-1 by omega)
  rw [checkRun, if_pos ⟨pp,lp,np⟩]
  change decide (U.1≤left ∧ (last:ℤ)≤U.2 ∧
    (L.2<L.1 ∨ (last:ℤ)<L.1 ∨ L.2<left)) = true ↔ _
  rw [decide_eq_true_eq,interval_iff ends]
  constructor
  · intro all j jn
    apply (inside (left+j) (by omega)).mpr
    exact all (left+j:ℕ) (by exact_mod_cast Nat.le_add_right left j)
      (by exact_mod_cast (show left+j≤left+n-1 by omega))
  · intro all x lx xr
    let j := x.toNat-left
    have jn : j<n := by dsimp [j,last] at *; omega
    have eq : (↑(left+j):ℤ)=x := by dsimp [j]; omega
    have valid := (inside (left+j) (by omega)).mp (all j jn)
    rwa [eq] at valid

/-- A successful interval check and a single evaluation give the exact
doubled mass, with no row-by-row premise on the caller. -/
theorem certified_mass {D p q K left n : ℕ} (qp : 0<q)
    (pass : checkRun D p q K left n = true) :
    ReciprocalFloorMoments.blockMass left n
        (ReciprocalFloorMoments.evaluate n (-(p:ℤ)) ((K:ℤ)-p*left) q) =
      ∑ j ∈ Finset.range n, ReciprocalFloorMoments.twiceRow ((left:ℤ)+j) (D/(left+j):ℕ) :=
  by
    have pos : 0<p ∧ 0<left ∧ 0<n := by
      by_contra bad
      simp [checkRun,bad] at pass
    exact GroupedDivisorPrefix.run qp ((checkRun_iff pos.1 pos.2.1 pos.2.2).mp pass)

/-- One maximal run consists of 171 positive rows wholly below sqrt(D).
Its two neighbours have the next label. -/
theorem example_run :
    checkRun 9663676423 9 4 1179648 65451 171 = true ∧
    9*65450+4*9663676423/65450 = 1179649 ∧
    9*65622+4*9663676423/65622 = 1179649 ∧
    65621^2 ≤ (9663676423:ℕ) := by
  have root : (2358288:ℤ).toNat.sqrt = 1535 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  norm_num [checkRun, band, root]

/-- The exact doubled mass of the 171 rows, verified from the certificate and
the three Euclidean moments without expanding the sum of original rows. -/
theorem example_mass :
    (∑ j ∈ Finset.range 171, ReciprocalFloorMoments.twiceRow (↑(65451:ℕ)+(j:ℤ))
      (9663676423/(65451+j):ℕ)) = 4819766755530 := by
  rw [←certified_mass (by decide) example_run.1]
  norm_num only [Nat.cast_ofNat]
  iterate 3
    rw [ReciprocalFloorMoments.evaluate_step _ _ _ (by decide)]
    norm_num [ReciprocalFloorMoments.height, ReciprocalFloorMoments.intercept, Int.toNat]
  decide +kernel

/-- Equal endpoint labels alone can miss an interior dip. -/
theorem example_dip :
    16*3070+9*16777211/3070=98304 ∧ 16*3074+9*16777211/3074=98304 ∧
    16*3072+9*16777211/3072=98303 ∧ checkRun 16777211 16 9 98304 3070 5=false := by
  have r₁ : (2879:ℤ).toNat.sqrt = 53 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  have r₂ : (199488:ℤ).toNat.sqrt = 446 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  norm_num [checkRun, band, r₁, r₂]

end PrimeFactors.GroupedPrefixCertificate
