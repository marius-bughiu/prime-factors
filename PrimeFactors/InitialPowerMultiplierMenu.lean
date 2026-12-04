import PrimeFactors.SharedMultiplierMenu

/-! # First separating multiplier in an initial interval

For distinct positive orders, the first exponent killing exactly one is
their minimum. On coprime powered images this leaves only two disjoint
classes of failures, independently of how many multipliers were tested.
-/

namespace PrimeFactors.InitialPowerMultiplierMenu

open Finset SharedMultiplierMenu
open scoped Classical
open private PrimeFactors.SharedMultiplierMenu.residual_kills from PrimeFactors.SharedMultiplierMenu

def separates (d e m : ℕ) : Prop := d∣m ↔ ¬e∣m

/-- The first separating multiplier is the smaller order. -/
theorem first {d e : ℕ} (dp : 0<d) (ep : 0<e) (distinct : d≠e) :
    IsLeast {m : ℕ | 0<m ∧ separates d e m} (min d e) := by
  constructor
  · refine ⟨lt_min dp ep,?_⟩
    rcases lt_or_gt_of_ne distinct with lt|gt
    · simp [separates,min_eq_left lt.le,Nat.not_dvd_of_pos_of_lt dp lt]
    · simp [separates,min_eq_right gt.le,Nat.not_dvd_of_pos_of_lt ep gt]
  · rintro m ⟨mp,hit⟩
    by_cases dl : d∣m
    · exact (min_le_left ..).trans (Nat.le_of_dvd mp dl)
    · have el : e∣m := by by_contra h; exact dl (hit.mpr h)
      exact (min_le_right ..).trans (Nat.le_of_dvd mp el)

/-- Initial intervals separate exactly the unequal orders whose minimum
has been reached. The empty menu at B=0 is included. -/
theorem interval {d e B : ℕ} (dp : 0<d) (ep : 0<e) :
    (∃ m∈Icc 1 B, separates d e m) ↔ min d e≤B ∧ d≠e := by
  constructor
  · rintro ⟨m,hm,hit⟩
    have ne : d≠e := by rintro rfl; unfold separates at hit; tauto
    exact ⟨((first dp ep ne).2 ⟨(mem_Icc.mp hm).1,hit⟩).trans (mem_Icc.mp hm).2,ne⟩
  · rintro ⟨bound,ne⟩
    have h := (first dp ep ne).1
    exact ⟨min d e,mem_Icc.mpr ⟨h.1,bound⟩,h.2⟩

theorem mem_interval {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    {E B : ℕ} {z : G×H} :
    z∈hits G H E (Icc 1 B) ↔
      min (orderOf (z.1^E)) (orderOf (z.2^E)) ≤ B ∧ orderOf (z.1^E) ≠ orderOf (z.2^E) := by
  rw [mem_hits,←interval (orderOf_pos _) (orderOf_pos _)]
  simp only [separates,orderOf_dvd_iff_pow_eq_one]

noncomputable def late (G : Type*) [Group G] [Fintype G] (E B : ℕ) : Finset G :=
  univ.filter (fun x : G => B < orderOf (x^E))

noncomputable def neutral (G : Type*) [Group G] [Fintype G] (E : ℕ) : Finset G :=
  univ.filter (fun x : G => x^E=1)

/-- Coprime residual group sizes permit equal powered orders only when
both are one. This description even holds in noncyclic finite groups. -/
theorem failure_set (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (E B : ℕ) (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E)) :
    univ \ hits G H E (Icc 1 B) =
      (late G E B ×ˢ late H E B) ∪ (neutral G E ×ˢ neutral H E) := by
  ext ⟨x,y⟩
  have equal : orderOf (x^E)=orderOf (y^E) ↔ x^E=1 ∧ y^E=1 := by
    constructor
    · intro same
      have left := orderOf_dvd_iff_pow_eq_one.mpr (PrimeFactors.SharedMultiplierMenu.residual_kills x E)
      have right := orderOf_dvd_iff_pow_eq_one.mpr (PrimeFactors.SharedMultiplierMenu.residual_kills y E)
      have one := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd left (same ▸ right))
      exact ⟨orderOf_eq_one_iff.mp one,orderOf_eq_one_iff.mp (same ▸ one)⟩
    · rintro ⟨a,b⟩
      simp [a,b]
  simp only [mem_sdiff,mem_univ,true_and,mem_interval,not_and_or,not_le,not_not,lt_min_iff,
    equal,mem_union,mem_product,late,neutral,mem_filter]

/-- With a positive cutoff the two failure boxes are disjoint. -/
theorem failure_count (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    (E B : ℕ) (positive : 0<B)
    (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E)) :
    (univ \ hits G H E (Icc 1 B)).card =
      (late G E B).card*(late H E B).card+(neutral G E).card*(neutral H E).card := by
  have disjoint : Disjoint (late G E B ×ˢ late H E B) (neutral G E ×ˢ neutral H E) := by
    apply disjoint_left.mpr
    intro z big one
    have hb := (mem_filter.mp (mem_product.mp big).1).2
    have hz := (mem_filter.mp (mem_product.mp one).1).2
    rw [hz,orderOf_one] at hb
    omega
  rw [failure_set G H E B cop,card_union_of_disjoint disjoint,card_product,card_product]

noncomputable def lateSize (r B : ℕ) : ℕ := ∑ d ∈ r.divisors.filter (B<·), d.totient

/-- A large prime above the entire menu excludes every divisor containing
it. If the remaining factor is inside the menu, exactly that many elements
have order at most the cutoff. -/
theorem lateSize_large_prime {A L B : ℕ} (a : 0<A) (small : A≤B) (large : B<L)
    (prime : L.Prime) : lateSize (A*L) B = A*L-A := by
  have pos := Nat.mul_pos a prime.pos
  have low : (A*L).divisors.filter (fun d => ¬ B<d) = A.divisors := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,not_lt]
    constructor
    · rintro ⟨⟨dv,_⟩,le⟩
      have dp := Nat.pos_of_dvd_of_pos dv pos
      have cop := prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt dp (le.trans_lt large))
      exact ⟨cop.symm.dvd_of_dvd_mul_right dv,a.ne'⟩
    · rintro ⟨dv,_⟩
      exact ⟨⟨dv.trans (dvd_mul_right ..),pos.ne'⟩,(Nat.le_of_dvd a dv).trans small⟩
  have total := sum_filter_add_sum_filter_not (A*L).divisors (fun d => B<d) Nat.totient
  rw [low,Nat.sum_totient,Nat.sum_totient] at total
  unfold lateSize
  omega

/-- The powered distribution gives the totient tail multiplied by one
kernel size for the original unconditioned sample. -/
theorem late_count (G : Type*) [Group G] [Fintype G] [IsCyclic G] (E B : ℕ) :
    (late G E B).card=(Fintype.card G).gcd E * lateSize (residual (Fintype.card G) E) B := by
  let r := residual (Fintype.card G) E
  let S := r.divisors.filter (B<·)
  have rp : r≠0 := (PoweredOrderCounts.image_pos _ E Fintype.card_pos).ne'
  have eq : late G E B = univ.filter (fun x : G => orderOf (x^E)∈S) := by
    ext x
    have dv := orderOf_dvd_iff_pow_eq_one.mpr (PrimeFactors.SharedMultiplierMenu.residual_kills x E)
    simp [late,S,Nat.mem_divisors,rp,show orderOf (x^E) ∣ r from dv]
  rw [eq,←sum_card_fiberwise_eq_card_filter,lateSize,mul_sum]
  apply sum_congr rfl
  intro d hd
  have dv := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  change PoweredOrderCounts.count G E d = _
  exact (PoweredOrderCounts.exact_count G E d).trans (if_pos dv)

private theorem neutral_card (G : Type*) [Group G] [Fintype G] [IsCyclic G] (E : ℕ) :
    (neutral G E).card=(Fintype.card G).gcd E :=
  (FrobeniusFixedCounts.cyclic_count G E).trans (Nat.gcd_comm ..)

/-- For coprime cyclic powered images, failure has one neutral image pair
besides the product of the two order tails. Every image pair has equally
many original preimages. -/
theorem cyclic_failures (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] (E B : ℕ) (positive : 0<B)
    (cop : (residual (Fintype.card G) E).Coprime (residual (Fintype.card H) E)) :
    (univ \ hits G H E (Icc 1 B)).card =
      (Fintype.card G).gcd E * (Fintype.card H).gcd E *
      (lateSize (residual (Fintype.card G) E) B * lateSize (residual (Fintype.card H) E) B+1) := by
  rw [failure_count G H E B positive cop,late_count,late_count,neutral_card,neutral_card]
  ring

theorem unpowered (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] (B : ℕ) (positive : 0<B)
    (cop : (Fintype.card G).Coprime (Fintype.card H)) :
    (univ \ hits G H 1 (Icc 1 B)).card =
      lateSize (Fintype.card G) B * lateSize (Fintype.card H) B + 1 := by
  simpa [SharedMultiplierMenu.residual] using cyclic_failures G H 1 B positive (by simpa [SharedMultiplierMenu.residual] using cop)

end PrimeFactors.InitialPowerMultiplierMenu
