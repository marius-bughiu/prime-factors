import PrimeFactors.FixedRatioShiftedPrimeSlabs

/-!
# Distinct prime partners in selected translated windows

For each small prime common to the good set, consecutive partner windows
are open at the left and closed at the right. Their prime counts therefore
add over any selected offsets. Pairing those partners with their first
prime preserves the count across good anchors. The estimates use the same
Selberg integral and anchor supply as the simultaneous window bound.
-/
namespace PrimeFactors.FixedRatioShiftedPrimeSlabs
open Finset InteriorBatchPopulation
open MeanSquarePrimePartners (H window SelbergEstimate)
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] InteriorBatchPopulation.interior good bad poor offsets partners window

/-- A selected partner belongs to the open-left, closed-right translated
window. Adjacent windows share an endpoint but have disjoint members. -/
theorem mem_partners {p q : ℕ} {j : ℤ} (m : q∈partners j p) :
    q.Prime ∧ shiftedCenter j p<(q:ℝ) ∧ (q:ℝ)≤shiftedCenter j p+H+1 := by
  rw [partners,window,mem_filter] at m
  exact m.2

theorem partners_disjoint (p : ℕ) {i j : ℤ} (ne : i≠j) :
    Disjoint (partners i p) (partners j p) := by
  have before {a b : ℤ} (h : a<b) : shiftedCenter a p+H+1≤shiftedCenter b p := by
    have step : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast (show a+1≤b by omega)
    have shift := mul_le_mul_of_nonneg_right step (show (0:ℝ)≤(H:ℝ)+1 by positivity)
    simp only [shiftedCenter,Nat.cast_add_one]
    linarith only [shift]
  apply Finset.disjoint_left.mpr
  intro q qi qj
  obtain ⟨_,il,ih⟩ := mem_partners qi
  obtain ⟨_,jl,jh⟩ := mem_partners qj
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact (not_lt_of_ge (ih.trans (before ij))) jl
  · exact (not_lt_of_ge (jh.trans (before ji))) il

noncomputable def selectedPartners (J : Finset ℤ) (p : ℕ) := J.biUnion (fun j => partners j p)

theorem selected_count (J : Finset ℤ) (p : ℕ) :
    (selectedPartners J p).card=∑ j∈J,(partners j p).card :=
  card_biUnion (fun _ _ _ _ ne => partners_disjoint p ne)

theorem per_anchor (estimate : SelbergEstimate) (supply : 2^1009 < interior.card)
    (J : Finset ℤ) (sub : J⊆offsets) :
    2^1008<good.card ∧ ∀ p∈good, J.card*2^501≤(selectedPartners J p).card := by
  obtain ⟨many,all⟩ := simultaneous estimate supply
  refine ⟨many,fun p pm => ?_⟩
  rw [selected_count]
  calc J.card*2^501 = ∑ _j∈J, 2^501 := by simp
       _ ≤ _ := sum_le_sum (fun j jm => (all p pm).2 j (sub jm))

noncomputable def selectedPairs (J : Finset ℤ) : Finset (ℕ×ℕ) :=
  good.biUnion (fun p => (selectedPartners J p).image (fun q => (p,q)))

theorem mem_selectedPairs {J : Finset ℤ} {p q : ℕ} :
    (p,q)∈selectedPairs J ↔ p∈good ∧ ∃ j∈J, q∈partners j p := by
  constructor
  · rintro mem
    obtain ⟨r,rm,m⟩ := mem_biUnion.mp mem
    obtain ⟨s,sm,eq⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨rm,mem_biUnion.mp sm⟩
  · rintro ⟨pm,j,jm,qm⟩
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_biUnion.mpr ⟨j,jm,qm⟩ : q∈selectedPartners J p)⟩

theorem pair_count (J : Finset ℤ) :
    (selectedPairs J).card=∑p∈good,(selectedPartners J p).card := by
  rw [selectedPairs,card_biUnion]
  · exact sum_congr rfl (fun p _ => card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).2)
  · intro p _ r _ ne
    apply Finset.disjoint_left.mpr
    intro z pm rm
    obtain ⟨q,_,rfl⟩ := mem_image.mp pm
    obtain ⟨s,_,eq⟩ := mem_image.mp rm
    exact ne (Prod.mk.inj eq).1.symm

private theorem sum_lower (S : Finset ℕ) (f : ℕ→ℕ) (n : ℕ) (each : ∀ p∈S, n≤f p) :
    S.card*n≤∑p∈S, f p := by
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum each)

theorem all_selected (estimate : SelbergEstimate) (supply : 2^1009 < interior.card)
    (J : Finset ℤ) (sub : J⊆offsets) :
    good.card*(J.card*2^501)≤(selectedPairs J).card := by
  exact (sum_lower good _ _ (per_anchor estimate supply J sub).2).trans_eq (pair_count J).symm

theorem many_selected (estimate : SelbergEstimate) (supply : 2^1009 < interior.card)
    {J : Finset ℤ} (sub : J⊆offsets) (nonempty : J.Nonempty) :
    2^1008*J.card*2^501<(selectedPairs J).card := by
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_right (simultaneous estimate supply).1
    (Nat.mul_pos (card_pos.mpr nonempty) (by positivity))).trans_le (all_selected estimate supply J sub)

/-- Two disjoint integer-index windows. Their partner intervals measure
absolute displacement between m and n translated steps from the center. -/
noncomputable def shellOffsets (m n : ℕ) : Finset ℤ := Ico (m:ℤ) n ∪ Ico (-(n:ℤ)) (-(m:ℤ))

theorem mem_shellOffsets {m n : ℕ} {j : ℤ} : j∈shellOffsets m n ↔
    ((m:ℤ)≤j ∧ j<(n:ℤ)) ∨ (-(n:ℤ)≤j ∧ j< -(m:ℤ)) := by simp [shellOffsets]

theorem shell_card (m n : ℕ) : (shellOffsets m n).card=2*(n-m) := by
  have dis : Disjoint (Ico (m:ℤ) n) (Ico (-(n:ℤ)) (-(m:ℤ))) := by
    apply Finset.disjoint_left.mpr
    intro z zp zn
    obtain ⟨a,_⟩ := mem_Ico.mp zp
    obtain ⟨_,b⟩ := mem_Ico.mp zn
    omega
  rw [shellOffsets,card_union_of_disjoint dis,Int.card_Ico,Int.card_Ico]
  omega

theorem shell_subset {m n : ℕ} (cap : n≤1152) : shellOffsets m n⊆offsets := by
  intro j jm
  rw [offsets,mem_Icc]
  rcases mem_shellOffsets.mp jm with h|h <;> omega

theorem shell_many (estimate : SelbergEstimate) (supply : 2^1009 < interior.card)
    {m n : ℕ} (mn : m<n) (cap : n≤1152) :
    2^1509*(2*(n-m)) < (selectedPairs (shellOffsets m n)).card := by
  have pos : (shellOffsets m n).Nonempty := card_pos.mp (by rw [shell_card]; omega)
  have lt := many_selected estimate supply (shell_subset (m:=m) cap) pos
  rw [shell_card] at lt
  apply lt_of_eq_of_lt _ lt
  rw [show (2:ℕ)^1509=2^1008*2^501 by decide +kernel]
  ac_rfl

end PrimeFactors.FixedRatioShiftedPrimeSlabs
