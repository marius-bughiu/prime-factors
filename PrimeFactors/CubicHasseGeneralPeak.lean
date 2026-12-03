import PrimeFactors.CubicHasseDegreeMeasurement

/-! The finite difference order of an arbitrary translated cubic reading.
The zero word has order bottom, distinct from the order zero of a nonzero constant. -/
noncomputable section

namespace PrimeFactors.CubicHasseGeneralPeak

open Polynomial Finset Function CubicHasseCoefficient CubicHasseContent CubicHasseSeparation
open scoped Polynomial Classical
open private local_read from PrimeFactors.CubicHasseSeparation
open private combine value_dvd from PrimeFactors.CubicHasseContent
open private transport from PrimeFactors.CubicHasseDegreeDecoder

/-- Uses only the `cutoff N + 1` supplied integer translations starting at `s`. -/
noncomputable def measured (F : ℤ[X]) (N : ℕ) (s : ℤ) : WithBot ℕ :=
  ((range (cutoff N + 1)).filter fun r =>
    (((fwdDiff (1 : ℤ))^[r] (reading F N) s : ℤ) : ZMod N) ≠ 0).sup (fun r => (r : WithBot ℕ))

/-- Actual local value polynomial, after applying the own Hasse coefficient. -/
noncomputable def localPoly (F : ℤ[X]) (p q : ℕ) : (ZMod p)[X] :=
  C (((reduction F p) ^ ((p - 1) / 2)).coeff (p - 1)) * shift (reduction F p) ((q - 1) / 2)

/-- A vanishing own coefficient kills the entire branch. Otherwise the partner's
polynomial degree survives, including bottom if that polynomial itself is zero. -/
theorem local_degree (F : ℤ[X]) (p q : ℕ) [Fact p.Prime] :
    (localPoly F p q).degree = if ((reduction F p)^((p - 1) / 2)).coeff (p - 1) = 0
      then ⊥ else (shift (reduction F p) ((q - 1) / 2)).degree := by
  unfold localPoly
  split_ifs with h
  · simp [h]
  · rw [degree_mul, degree_C h, zero_add]

private noncomputable def orders {l : ℕ} (f : ℤ → ℤ) (s : ℤ) (J : ℕ) :=
  (range (J + 1)).filter fun r => (((fwdDiff (1 : ℤ))^[r] f s : ℤ) : ZMod l) ≠ 0

private theorem polynomial_peak {p : ℕ} [Fact p.Prime] (P : (ZMod p)[X]) (f : ℤ → ℤ)
    (rep : ∀ s : ℤ, (f s : ZMod p) = P.eval (s : ZMod p))
    (s : ℤ) (J : ℕ) (short : P.natDegree < p) (cap : P.natDegree ≤ J) :
    (orders (l := p) f s J).sup (fun r => (r : WithBot ℕ)) = P.degree := by
  have atTop (r : ℕ) (above : P.natDegree ≤ r) :
      (((fwdDiff (1 : ℤ))^[r] f s : ℤ) : ZMod p) = (r.factorial : ZMod p) * P.coeff r := by
    rw [transport _ (fun x : ZMod p => P.eval x) rep, IntegerLaneWindowWork.top_difference above, one_pow, mul_one]
  by_cases zero : P = 0
  · subst P
    have empty : orders (l := p) f s J = ∅ := by
      apply Finset.eq_empty_of_forall_not_mem
      intro r hr
      exact (mem_filter.mp hr).2 ((atTop r (by simp)).trans (by simp))
    simp [empty]
  rw [degree_eq_natDegree zero]
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    by_cases bounded : r ≤ P.natDegree
    · exact WithBot.coe_le_coe.mpr bounded
    · have beyond : P.natDegree < r := Nat.lt_of_not_ge bounded
      exact False.elim ((mem_filter.mp hr).2
        ((atTop r beyond.le).trans (by rw [coeff_eq_zero_of_natDegree_lt beyond, mul_zero])))
  · apply le_sup (f := fun r : ℕ => (r : WithBot ℕ)) (b := P.natDegree)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [atTop _ le_rfl, coeff_natDegree]
    apply mul_ne_zero _ (leadingCoeff_ne_zero.mpr zero)
    rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd, (Fact.out : p.Prime).dvd_factorial]
    omega

private theorem branch_data {p q h k : ℕ} [Fact p.Prime] (hp : p = 2*h+1) (hq : q = 2*k+1)
    (ne : p ≠ q) (close : q < 2*p) (F : ℤ[X]) (deg : F.natDegree ≤ 3) :
    (∀ t : ℤ, (reading F (p*q) t : ZMod p) = (localPoly F p q).eval (t : ZMod p)) ∧
      (localPoly F p q).natDegree < p ∧ (localPoly F p q).natDegree ≤ cutoff (p*q) := by
  have halves : p - 1 = 2*h ∧ (p-1)/2 = h ∧ (q-1)/2 = k := by omega
  have rep (t : ℤ) : (reading F (p*q) t : ZMod p) = (localPoly F p q).eval (t : ZMod p) := by
    rw [local_read hp hq deg, localPoly, eval_mul, eval_C, halves.2.1, halves.2.2, halves.1]
  have cap := cross_degree hq ne close (natDegree_map_le.trans deg : (reduction F p).natDegree ≤ 3)
  have bound : (localPoly F p q).natDegree ≤ (shift (reduction F p) k).natDegree := by
    unfold localPoly
    rw [halves.2.2]
    exact natDegree_C_mul_le ..
  exact ⟨rep, bound.trans_lt cap.2, bound.trans cap.1⟩

private theorem branch {p q h k : ℕ} [Fact p.Prime] (hp : p = 2*h+1) (hq : q = 2*k+1)
    (ne : p ≠ q) (close : q < 2*p) (F : ℤ[X]) (deg : F.natDegree ≤ 3) (s : ℤ) :
    (orders (l := p) (reading F (p*q)) s (cutoff (p*q))).sup (fun r => (r : WithBot ℕ)) =
      (localPoly F p q).degree := by
  obtain ⟨rep, short, cap⟩ := branch_data hp hq ne close F deg
  exact polynomial_peak _ _ rep s _ short cap

/-- The measured peak at every integer starting point is exactly the maximum
of the surviving local orders. Both the measurement and its cutoff use N alone. -/
theorem exact_peak {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p ≠ q) (pq : p < 2*q) (qp : q < 2*p) (F : ℤ[X]) (deg : F.natDegree ≤ 3) (s : ℤ) :
    measured F (p*q) s = max (localPoly F p q).degree (localPoly F q p).degree := by
  obtain ⟨h, hp⟩ := po
  obtain ⟨k, hq⟩ := qo
  let co := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  let e := ZMod.chineseRemainder co
  have atPrime (z : ℤ) : (z : ZMod (p*q)) = 0 ↔ (z : ZMod p) = 0 ∧ (z : ZMod q) = 0 := by
    rw [← e.injective.eq_iff, map_intCast, map_zero, Prod.ext_iff]
    rfl
  let f := reading F (p*q)
  let J := cutoff (p*q)
  have sets : orders (l := p*q) f s J = orders (l := p) f s J ∪ orders (l := q) f s J := by
    ext r
    simp only [orders, mem_filter, mem_range, mem_union]
    have eq := atPrime ((fwdDiff (1 : ℤ))^[r] f s)
    tauto
  change (orders (l := p*q) f s J).sup _ = _
  rw [sets, sup_union]
  have left := branch hp hq ne qp F deg s
  have right := branch hq hp ne.symm pq F deg s
  rw [Nat.mul_comm q p] at right
  exact congrArg₂ max left right

private theorem local_vanishing {p q h k r : ℕ} [Fact p.Prime] (hp : p = 2*h+1) (hq : q = 2*k+1)
    (ne : p ≠ q) (close : q < 2*p) (F : ℤ[X]) (deg : F.natDegree ≤ 3) (s : ℤ)
    (upper : (localPoly F p q).degree ≤ (r : WithBot ℕ)) :
    p ∣ ((fwdDiff (1 : ℤ))^[r] (reading F (p*q)) s).natAbs ↔ (localPoly F p q).degree < (r : WithBot ℕ) := by
  obtain ⟨rep, short, _⟩ := branch_data hp hq ne close F deg
  let P := localPoly F p q
  change P.natDegree < p at short
  change P.degree ≤ (r : WithBot ℕ) at upper
  change _ ↔ P.degree < (r : WithBot ℕ)
  rw [value_dvd, transport _ (fun x : ZMod p => P.eval x) rep,
    IntegerLaneWindowWork.top_difference (natDegree_le_iff_degree_le.mpr upper), one_pow, mul_one]
  change (r.factorial : ZMod p) * P.coeff r = 0 ↔ P.degree < (r : WithBot ℕ)
  by_cases lt : P.degree < (r : WithBot ℕ)
  · simp [lt, coeff_eq_zero_of_degree_lt lt]
  · have eq := le_antisymm upper (le_of_not_gt lt)
    have nonzero : P ≠ 0 := by intro z; simp [z] at eq
    have atTop := (degree_eq_iff_natDegree_eq nonzero).mp eq
    have unit : (r.factorial : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_zmod_eq_zero_iff_dvd, (Fact.out : p.Prime).dvd_factorial]
      omega
    have lead : P.coeff r ≠ 0 := by rw [← atTop, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nonzero
    simp [lt, mul_ne_zero unit lead]

/-- At the measured finite peak, the gcd contains exactly the prime components
whose local degree is strictly lower. A finite tie gives gcd one. The formula
also applies above the peak, where the gcd is the entire product. -/
theorem terminal_gcd {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p ≠ q) (pq : p < 2*q) (qp : q < 2*p) (F : ℤ[X]) (deg : F.natDegree ≤ 3) (s : ℤ)
    (upper : measured F (p*q) s ≤ (r : WithBot ℕ)) :
    (p*q).gcd ((fwdDiff (1 : ℤ))^[r] (reading F (p*q)) s).natAbs =
      (if (localPoly F p q).degree < (r : WithBot ℕ) then p else 1) *
      (if (localPoly F q p).degree < (r : WithBot ℕ) then q else 1) := by
  rw [exact_peak po qo ne pq qp F deg s, max_le_iff] at upper
  obtain ⟨h, hp⟩ := po
  obtain ⟨k, hq⟩ := qo
  have left := local_vanishing hp hq ne qp F deg s upper.1
  have right := local_vanishing hq hp ne.symm pq F deg s upper.2
  rw [Nat.mul_comm q p] at right
  apply combine ne (Nat.gcd_dvd_left ..)
  · rwa [Nat.dvd_gcd_iff, and_iff_right (dvd_mul_right p q)]
  · rwa [Nat.dvd_gcd_iff, and_iff_right (dvd_mul_left q p)]

end PrimeFactors.CubicHasseGeneralPeak
