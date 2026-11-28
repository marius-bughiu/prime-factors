import PrimeFactors.QuotientStripPeakWheel
import PrimeFactors.ResidueCount

/-!
# Full-period retention for one prime per trace bin

For a unit product modulo a prime and weights that do not both vanish,
at least half the nonzero residues' count is available as weighted sums.
Each complete period of consecutive live labels attains every allowed sum.
The final incomplete period accounts for the additive modulus in the bound.
-/

namespace PrimeFactors.QuotientStripPrimeWheel
open Finset QuotientStripPeakWheel QuotientStripTraceWitnesses QuotientStripTraceWidth
open scoped Classical

/-- Residue sums realized by a product pair over the given ring. -/
noncomputable def menu (m N a b : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun s => ∃ x y : ZMod m, x*y=N ∧ a*x+b*y=s

/-- If one weight vanishes, every nonzero sum is possible. Otherwise scale
the factor coordinates by the two unit weights and count ordinary sums. -/
theorem menu_size {m N a b : ℕ} [Fact m.Prime] (unit : ¬m∣N)
    (usable : ¬m∣a ∨ ¬m∣b) : (m-1)/2≤(menu m N a b).card := by
  classical
  have n0 : (N:ZMod m)≠0 := fun h => unit ((ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have ok : (a:ZMod m)≠0 ∨ (b:ZMod m)≠0 := by
    simpa only [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd] using usable
  have all_nonzero (supply : ∀ t : ZMod m, t≠0 → ∃ x y : ZMod m, x*y=N ∧ a*x+b*y=t) :
      (m-1)/2≤(menu m N a b).card := by
    have sub : univ.erase (0:ZMod m)⊆menu m N a b := by
      intro t tm
      exact mem_filter.mpr ⟨mem_univ _,supply t (mem_erase.mp tm).1⟩
    have count := card_le_card sub
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at count
    omega
  by_cases az : (a:ZMod m)=0
  · have bp := ok.resolve_left (not_not.mpr az)
    apply all_nonzero
    intro t nz
    let y := t/(b:ZMod m)
    have yp : y≠0 := div_ne_zero nz bp
    exact ⟨N/y,y,div_mul_cancel₀ _ yp,by simp [az,y,mul_div_cancel₀ _ bp]⟩
  by_cases bz : (b:ZMod m)=0
  · apply all_nonzero
    intro t nz
    let x := t/(a:ZMod m)
    have xp : x≠0 := div_ne_zero nz az
    exact ⟨x,N/x,mul_div_cancel₀ _ xp,by simp [bz,x,mul_div_cancel₀ _ az]⟩
  let n := (a:ZMod m)*b*N
  have npos : n≠0 := mul_ne_zero (mul_ne_zero az bz) n0
  have inclusion : factorSumResidues m n⊆menu m N a b := by
    intro t tm
    obtain ⟨u,v,prod,add⟩ := (mem_factorSumResidues_iff m npos).mp tm
    apply mem_filter.mpr
    refine ⟨mem_univ _,u/a,v/b,?_,?_⟩
    · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero az bz),prod]
      dsimp [n]
      ring
    · simpa only [mul_div_cancel₀ _ az,mul_div_cancel₀ _ bz] using add
  have count := two_mul_card_factorSumResidues m n npos
  have sub := card_le_card inclusion
  omega

/-- Count a finite menu in any closed integer interval, including negative
endpoints. Each residue occurs at least once per complete modulus period. -/
theorem interval_menu {m : ℕ} [NeZero m] (lo hi : ℤ) (S : Finset (ZMod m)) :
    (Icc lo hi).card/m*S.card≤((Icc lo hi).filter fun z : ℤ => (z:ZMod m)∈S).card := by
  classical
  let k := (Icc lo hi).card/m
  let W := (Icc lo hi).filter fun z : ℤ => (z:ZMod m)∈S
  by_cases none : (Icc lo hi).card=0
  · simp [none]
  have mp := NeZero.pos m
  have nonneg : 0≤hi-lo+1 := by rw [Int.card_Icc] at none; omega
  have room : (m:ℤ)*k≤hi-lo+1 := by
    have h := Nat.div_mul_le_self (Icc lo hi).card m
    rw [Nat.mul_comm] at h
    change m*k≤(Icc lo hi).card at h
    rw [Int.card_Icc] at h
    have t : (m:ℤ)*(k:ℤ)≤((hi+1-lo).toNat:ℤ) := by exact_mod_cast h
    omega
  have fiber (r : ZMod m) (rm : r∈S) : k≤(W.filter fun z : ℤ => (z:ZMod m)=r).card := by
    apply (QuotientStripMeshResidues.lane_population (m:=(m:ℤ)) (r:=(r.val:ℤ))
      (lo:=lo) (hi:=hi) (by exact_mod_cast mp) k room).trans
    apply card_le_card
    intro z zm
    obtain ⟨bounds,residue⟩ := mem_filter.mp zm
    have same := (ZMod.intCast_eq_intCast_iff _ _ m).mpr residue
    rw [Int.cast_natCast,ZMod.natCast_zmod_val] at same
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨bounds,same ▸ rm⟩,same⟩
  have sum := card_eq_sum_card_fiberwise (s:=W) (t:=S) (f:=fun z : ℤ => (z:ZMod m))
    (fun z zm => (mem_filter.mp zm).2)
  change k*S.card≤W.card
  rw [sum]
  simpa [Nat.mul_comm] using (Finset.sum_le_sum fiber)

/-- Number of live labels passing the exact weighted factor-pair test over
one prime, with no restriction on the endpoints. -/
theorem full_periods {m N a b : ℕ} (prime : m.Prime) (unit : ¬m∣N)
    (usable : ¬m∣a ∨ ¬m∣b) (lo hi : ℝ) :
    (liveLabels (Real.sqrt N) lo hi a b).card/m*((m-1)/2)≤(retained m N lo hi a b).card := by
  letI : Fact m.Prime := ⟨prime⟩
  have count := menu_size unit usable
  by_cases domain : firstX (Real.sqrt N) hi≤lastX (Real.sqrt N) lo
  · let l := lowerTrace (Real.sqrt N) lo hi a b
    let h := upperTrace (Real.sqrt N) lo hi a b
    have period := interval_menu l h (menu m N a b)
    have equal : ((Icc l h).filter fun z : ℤ => (z:ZMod m)∈menu m N a b)=retained m N lo hi a b := by
      ext z
      simp only [retained,liveLabels,if_pos domain,QuotientStripAdaptiveTrace.enclosure,mem_filter,
        menu,mem_univ,true_and,QuotientStripWheelWindow.LocalPair,l,h]
    rw [equal] at period
    rw [liveLabels,if_pos domain]
    exact (Nat.mul_le_mul_left _ count).trans period
  · simp [liveLabels,domain]

/-- If one odd prime is used for this row, at most one incomplete period
contributes to the additive term. Either weight may be zero modulo the prime. -/
theorem prime_period {m N a b : ℕ} (prime : m.Prime) (odd : m≠2) (unit : ¬m∣N)
    (usable : ¬m∣a ∨ ¬m∣b) (lo hi : ℝ) :
    (liveLabels (Real.sqrt N) lo hi a b).card+1≤3*(retained m N lo hi a b).card+m := by
  let L := (liveLabels (Real.sqrt N) lo hi a b).card
  have n3 : 3≤m := by have h := prime.two_le; omega
  obtain ⟨s,hs⟩ := prime.odd_of_ne_two odd
  have ratio : m≤3*((m-1)/2) := by omega
  have full := full_periods prime unit usable lo hi
  change L/m*((m-1)/2)≤_ at full
  have parts := Nat.mod_add_div L m
  have rem := Nat.mod_lt L prime.pos
  have bound := (Nat.mul_le_mul_left (L/m) ratio).trans
    (show L/m*(3*((m-1)/2))≤3*(retained m N lo hi a b).card by
      nlinarith only [Nat.mul_le_mul_left 3 full])
  change L+1≤_
  nlinarith only [parts,rem,bound]

/-- Coprime weights meet the nonvanishing requirement at every prime. -/
theorem primitive_period {m N a b : ℕ} (prime : m.Prime) (odd : m≠2) (unit : ¬m∣N)
    (cop : a.Coprime b) (lo hi : ℝ) :
    (liveLabels (Real.sqrt N) lo hi a b).card+1≤3*(retained m N lo hi a b).card+m := by
  apply prime_period prime odd unit _ lo hi
  by_contra! both
  exact prime.not_dvd_one (cop ▸ Nat.dvd_gcd both.1 both.2)

end PrimeFactors.QuotientStripPrimeWheel
