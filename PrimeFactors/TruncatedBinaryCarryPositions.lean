import PrimeFactors.SparseProductPositions

/-! # Binary carries when only a low product prefix is visible

A partial product below the cutoff can finish at a visible set bit or cross
the cutoff. Crossing consumes at least one set bit outside the visible
prefix, which saves one position in the boundary interval. -/

namespace PrimeFactors.TruncatedBinaryCarryPositions

open Finset BinaryCarryLocalization
open private PrimeFactors.SparseProductPositions.zero_mem from PrimeFactors.SparseProductPositions

/-- Reduction modulo a power of two retains precisely the lower occupied positions. -/
theorem bits_mod (n k : ℕ) : bits (n%2^k) = (bits n).filter (·<k) := by
  let low := (bits n).filter (·<k)
  have sub : low⊆bits n := filter_subset ..
  have split := sum_sdiff (f:=fun i => (2:ℕ)^i) sub
  rw [show ∑ i∈bits n, (2:ℕ)^i=n by simp [bits]] at split
  have bound : ∑ i∈low, (2:ℕ)^i<2^k := Nat.geomSum_lt (by decide)
    (fun _ hi => (mem_filter.mp hi).2)
  have high : 2^k∣∑ i∈bits n \ low, (2:ℕ)^i := by
    apply dvd_sum
    intro i hi
    obtain ⟨hb,out⟩ := mem_sdiff.mp hi
    apply pow_dvd_pow
    by_contra! less
    exact out (mem_filter.mpr ⟨hb,less⟩)
  obtain ⟨m,hm⟩ := high
  have residue : n%2^k=∑ i∈low, (2:ℕ)^i := by
    rw [←split,hm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  rw [residue]
  exact toFinset_bitIndices_twoPowSum low

/-- Visible carry intervals plus the final strictly shorter cutoff interval. -/
noncomputable def allowed (N k T : ℕ) : Finset ℕ :=
  let P := N%2^k
  let D := T-(bits P).card
  range k ∩ (SparseProductPositions.positions P T ∪ Ico (k+1-D) k)

theorem mem_allowed {N k T a : ℕ} : a∈allowed N k T ↔ a<k ∧
    (a∈SparseProductPositions.positions (N%2^k) T ∨ k<a+(T-(bits (N%2^k)).card)) := by
  simp only [allowed,mem_inter,mem_range,mem_union,mem_Ico]
  by_cases visible : a∈SparseProductPositions.positions (N%2^k) T
  · simp [visible]
  · simp only [visible,false_or]
    omega

theorem capacity (N k T : ℕ) :
    let c := (bits (N%2^k)).card
    let D := T-c
    (allowed N k T).card ≤ c*(D+1)+(D-1) := by
  dsimp only
  unfold allowed
  refine (card_le_card inter_subset_right).trans ((card_union_le _ _).trans ?_)
  have bound := SparseProductPositions.positions_card (N%2^k) T
  rw [Nat.card_Ico]
  omega

/-- The source may be any multiset of binary powers. The public input only
needs to agree with their sum modulo `2^k`. -/
theorem locate {N k T : ℕ} (s : Multiset ℕ) (agree : N ≡ value s [MOD 2^k])
    (budget : s.card≤T) :
    (bits (N%2^k)).card≤T ∧ ∀ a∈s, a<k → a∈allowed N k T := by
  have visible : bits (N%2^k) = (bits (value s)).filter (·<k) := by
    rw [show N%2^k=value s%2^k from agree,bits_mod]
  have sub : bits (N%2^k) ⊆ bits (value s) := visible ▸ filter_subset ..
  have card := card_le_card sub
  obtain ⟨total,terms⟩ := BinaryCarryLocalization.locate s
  refine ⟨by omega,?_⟩
  intro a ha ak
  obtain ⟨b,hb,lo,travel⟩ := terms a ha
  apply mem_allowed.mpr
  refine ⟨ak,?_⟩
  by_cases seen : b<k
  · exact Or.inl (SparseProductPositions.mem_positions.mpr
      ⟨b,visible ▸ mem_filter.mpr ⟨hb,seen⟩,lo,by omega⟩)
  · have missing : b∉bits (N%2^k) := by
      rw [visible]
      exact fun h => seen (mem_filter.mp h).2
    have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨b,hb,missing⟩)
    exact Or.inr (by omega)

/-- Every partial-product position below the cutoff obeys the truncated bound. -/
theorem pairs {N k T x y : ℕ} (agree : N ≡ x*y [MOD 2^k])
    (budget : (bits x).card*(bits y).card≤T) :
    (bits (N%2^k)).card≤T ∧
    ∀ i∈bits x, ∀ j∈bits y, i+j<k → i+j∈allowed N k T := by
  obtain ⟨size,terms⟩ := locate (SparseProductPositions.terms x y)
    (by simpa only [SparseProductPositions.terms_value] using agree)
    (by simpa only [SparseProductPositions.terms_card] using budget)
  refine ⟨size,?_⟩
  intro i hi j hj
  exact terms _ (Multiset.mem_map.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩)

theorem complement_modEq {B x y : ℕ} (hx : x≤B) (hy : y≤B) :
    (B-x)*(B-y) ≡ x*y [MOD B] := by
  apply Nat.modEq_iff_dvd.mpr
  push_cast [Nat.cast_sub hx,Nat.cast_sub hy]
  exact ⟨(x:ℤ)+y-B,by ring⟩

/-- For a product of differences from a common power of two, the public
product prefix restricts the bits in both odd complements. -/
theorem complement_coverage {h x y T : ℕ} (ox : Odd x) (oy : Odd y)
    (hx : x<2^h) (hy : y<2^h) (budget : (bits x).card*(bits y).card≤T) :
    bits x ∪ bits y ⊆ allowed ((2^h-x)*(2^h-y)) h T := by
  have cover := (pairs (complement_modEq hx.le hy.le) budget).2
  have below {z i : ℕ} (width : z<2^h) (bit : i∈bits z) : i<h := by
    have filtered := bits_mod z h
    rw [Nat.mod_eq_of_lt width] at filtered
    have kept : i∈(bits z).filter (·<h) := filtered ▸ bit
    exact (mem_filter.mp kept).2
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · have low := below hx hi
    simpa only [add_zero] using cover i hi 0 (PrimeFactors.SparseProductPositions.zero_mem oy) (by omega)
  · have low := below hy hi
    simpa only [zero_add] using cover 0 (PrimeFactors.SparseProductPositions.zero_mem ox) i hi (by omega)

/-- In 3 × 3 the term at position one reaches the cutoff at three. The
visible bit alone would discard it. It attains the strict boundary bound. -/
theorem cutoff_control : bits (9%2^3)={0} ∧ 1∉SparseProductPositions.positions (9%2^3) 4 ∧
    1∈allowed 9 3 4 ∧ 1+(4-(bits (9%2^3)).card)=3+1 := by
  norm_num [mem_allowed,SparseProductPositions.mem_positions,bits]

end PrimeFactors.TruncatedBinaryCarryPositions
