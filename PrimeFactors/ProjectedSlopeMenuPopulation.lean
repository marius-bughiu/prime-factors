import PrimeFactors.StationarySlopeBudget
import PrimeFactors.FrobeniusFixedCounts

/-! Count the distinct stationary slopes `j²/N` when all unit residue lanes `j`
are visited, taking `c=N⁻¹` in `AffineSlopeClasses.slopes c`. One bounded row
`(a,t)` can serve several slopes only if multiplication by `a` identifies them.
The results bound the size of complete menus of these rows, not factoring algorithms. -/
namespace PrimeFactors.ProjectedSlopeMenuPopulation
open Finset AffineSlopeClasses StationaryRadixLimit
set_option exponentiation.threshold 2048

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The primorial through 311 exceeds the whole interval for `2m`. -/
theorem primorial_control : (quotientBudgetPrimes 311).card=64 ∧ 2^411<quotientBudgetWheel 311 := by
  change ((range 312).filter Nat.Prime).card=64 ∧ 2^411 < ∏ p ∈ (range 312).filter Nat.Prime, p
  decide +kernel

/-- At most 62 distinct primes divide an odd modulus of at most 410 bits. -/
theorem prime_budget {m : ℕ} (mp : 0<m) (odd : Odd m) (hi : m<2^410) :
    m.primeFactors.card≤62 := by
  have doubled : 2*m<2^411 := by omega
  obtain ⟨count,primorial⟩ := primorial_control
  have h := quotientBudget_primeFactors_below (by omega : 0<2*m) (by decide : 1≤311)
    (doubled.trans primorial)
  have two : 2∉m.primeFactors := fun h => (by obtain ⟨z,hz⟩ := odd; omega : ¬2∣m) (Nat.dvd_of_mem_primeFactors h)
  have ins : {2} ∪ m.primeFactors = insert 2 m.primeFactors := by ext n; simp
  rw [odd.coprime_two_left.primeFactors_mul,Nat.prime_two.primeFactors,
    ins,card_insert_of_not_mem two,count] at h
  omega

/-- An odd modulus below `2^410` has at most `2^62` square roots of one. -/
theorem torsion_budget {m : ℕ} (mp : 0<m) (odd : Odd m) (hi : m<2^410) :
    Nat.card (Roots m)≤2^62 := by
  have two : 2∉m.primeFactors := fun h => (by obtain ⟨z,hz⟩ := odd; omega : ¬2∣m) (Nat.dvd_of_mem_primeFactors h)
  calc
    _ ≤ _ := roots_factor_bound mp
    _ = ∏ _p ∈ m.primeFactors, 2 := prod_congr rfl fun p hp => if_neg (by rintro rfl; exact two hp)
    _ = 2^m.primeFactors.card := by simp
    _ ≤ 2^62 := Nat.pow_le_pow_right (by decide) (prime_budget mp odd hi)

/-- Multiplication by the inverse product translates the subgroup of squares,
so this bound holds for every invertible product and every odd 410-bit modulus. -/
theorem slopes_full_width {m : ℕ} [NeZero m] (c : (ZMod m)ˣ) (odd : Odd m)
    (lo : 2^409≤m) (hi : m<2^410) : 2^344<(slopes c).card := by
  have mp := NeZero.pos m
  have ratio := quotientBudget_wheel_ratio (by omega : 0<2*m) (by omega : 2*m≤2^1366)
  rw [Nat.totient_mul odd.coprime_two_left] at ratio
  norm_num at ratio
  have torsion := torsion_budget mp odd hi
  have sizes : m.totient=(slopes c).card*Nat.card (Roots m) := by
    rw [← ZMod.card_units_eq_totient m, slope_count c]
    simp [Roots,Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_contra! h
  have upper := Nat.mul_le_mul h torsion
  rw [←sizes] at upper
  omega

/-- Slopes compatible with a single coefficient and signed remainder. -/
noncomputable def compatible {m : ℕ} [NeZero m] (c : (ZMod m)ˣ) (r : ℕ × ℤ) :=
  (slopes c).filter fun s : (ZMod m)ˣ => (r.1:ZMod m)*(s:ZMod m)=(r.2:ZMod m)

/-- There are at most `gcd(m,a)` compatible slopes, including at a composite modulus. -/
theorem fiber {m : ℕ} [NeZero m] (c : (ZMod m)ˣ) (r : ℕ × ℤ) :
    (compatible c r).card≤m.gcd r.1 := by
  classical
  let g := m.gcd r.1
  let d := m/g
  let val (s : (ZMod m)ˣ) := (s:ZMod m).val
  have mp := NeZero.pos m
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have dg : d*g=m := Nat.div_mul_cancel (Nat.gcd_dvd_left m r.1)
  have dp : 0<d := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_left ..)) gp
  have val_lt (s : (ZMod m)ˣ) : val s<m := ZMod.val_lt _
  have cap := card_le_card_of_injOn (s:=compatible c r) (t:=range g) (fun s => val s / d)
    (fun s _ => mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm g,dg]; exact val_lt s)))
  change (compatible c r).card≤g
  rw [←card_range g]
  apply cap
  intro x hx y hy quo
  obtain ⟨_,xv⟩ := mem_filter.mp hx
  obtain ⟨_,yv⟩ := mem_filter.mp hy
  have same : r.1*val x ≡ r.1*val y [MOD m] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [val] using xv.trans yv.symm
  have rem : val x % d=val y % d := same.cancel_left_div_gcd mp
  have left := Nat.div_add_mod (val x) d
  have right := Nat.div_add_mod (val y) d
  have ev : val x=val y := by simpa only [quo,rem] using left.symm.trans (by simpa only [quo,rem] using right)
  apply Units.ext
  simpa only [val,ZMod.natCast_zmod_val] using congrArg (fun z : ℕ => (z:ZMod m)) ev

/-- A menu must cover every slope; each positive coefficient is capped at `K`. -/
def Covers {m : ℕ} [NeZero m] (c : (ZMod m)ˣ) (K : ℕ) (rows : Finset (ℕ × ℤ)) : Prop :=
  (∀ r∈rows, 0<r.1 ∧ r.1≤K) ∧ (∀ s∈slopes c, ∃ r∈rows, (r.1:ZMod m)*(s:ZMod m)=(r.2:ZMod m))

/-- A complete menu can save at most a factor `K` by reusing pairs. -/
theorem cover {m K : ℕ} [NeZero m] {c : (ZMod m)ˣ} {rows : Finset (ℕ × ℤ)}
    (hit : Covers c K rows) : (slopes c).card≤rows.card*K := by
  classical
  have incl : slopes c⊆rows.biUnion (compatible c) := by
    intro s hs
    obtain ⟨r,hr,eq⟩ := hit.2 s hs
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hs,eq⟩⟩
  apply (card_le_card incl).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro r hr
  exact (fiber c r).trans ((Nat.le_of_dvd (hit.1 r hr).1 (Nat.gcd_dvd_right ..)).trans (hit.1 r hr).2)

/-- In particular, even a complete menu at the square-root denominator cutoff
contains more than `2^139` different integer pairs. -/
theorem pairs_full_width {m : ℕ} [NeZero m] {c : (ZMod m)ˣ} {rows : Finset (ℕ × ℤ)}
    (odd : Odd m) (lo : 2^409≤m) (hi : m<2^410) (hit : Covers c m.sqrt rows) :
    2^139<rows.card := by
  have k : m.sqrt<2^205 := Nat.sqrt_lt'.mpr (by simpa only [←pow_mul] using hi)
  have lower := slopes_full_width c odd lo hi
  by_contra! small
  have upper := (cover hit).trans (Nat.mul_le_mul small k.le)
  omega

/-- Every odd prime modulus gives exactly `(m−1)/2` square classes. -/
theorem prime_slopes {m : ℕ} [Fact m.Prime] (odd : Odd m) (c : (ZMod m)ˣ) :
    (slopes c).card=(m-1)/2 := by
  have h := slope_count c
  have card : Fintype.card (ZMod m)ˣ=m-1 := (Nat.prime_iff_card_units _).mp Fact.out
  rw [FrobeniusFixedCounts.cyclic_count,card,Nat.gcd_eq_left (by obtain ⟨z,hz⟩ := odd; exact ⟨z,by omega⟩ : 2∣m-1)] at h
  omega

/-- For prime modulus and `K<m`, selecting one admissible row per slope gives
an injective selection; its image has exactly the size of the full slope set. -/
theorem prime_selection {m K : ℕ} [Fact m.Prime] (odd : Odd m) (small : K<m)
    (c : (ZMod m)ˣ) (pick : (ZMod m)ˣ → ℕ × ℤ)
    (valid : ∀ s∈slopes c, 0<(pick s).1 ∧ (pick s).1≤K ∧
      ((pick s).1:ZMod m)*(s:ZMod m)=((pick s).2:ZMod m)) :
    ((slopes c).image pick).card=(m-1)/2 := by
  rw [←prime_slopes odd c]
  apply card_image_of_injOn
  intro x hx y hy same
  obtain ⟨xp,xc,xe⟩ := valid x hx
  obtain ⟨_,_,ye⟩ := valid y hy
  have nz : ((pick x).1:ZMod m)≠0 := by
    rw [Ne, ZMod.natCast_zmod_eq_zero_iff_dvd]
    exact Nat.not_dvd_of_pos_of_lt xp (xc.trans_lt small)
  apply Units.ext
  apply mul_left_cancel₀ nz
  rw [xe,show pick x=pick y from same,ye]

end PrimeFactors.ProjectedSlopeMenuPopulation
