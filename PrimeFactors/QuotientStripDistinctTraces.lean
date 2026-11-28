import PrimeFactors.QuotientStripCoverLower
import PrimeFactors.QuotientStripThinCover
import PrimeFactors.QuotientStripTraceWitnesses

/-!
# Counting distinct weighted trace labels in a complete ratio cover

After thinning a cover to depth two, a triple consisting of two weights and
one live integer label occurs in at most four bins. The label has at most two
possible witness ratios; each witness ratio belongs to at most two bins.
This permits a lower bound that charges each distinct triple only once.
-/

namespace PrimeFactors.QuotientStripDistinctTraces
open Finset QuotientStripTraceWidth QuotientStripAdaptiveTrace QuotientStripTraceWitnesses
open scoped Classical

abbrev Triple := ℕ × ℕ × ℤ

/-- The ordered weights form part of the key, even when the integer sums coincide. -/
noncomputable def row (K lo hi : ℝ) (a b : ℕ) : Finset Triple :=
  (liveLabels K lo hi a b).image fun z => (a,b,z)

/-- Union of all triples contributed by the original finite cover. -/
noncomputable def distinct {ι : Type*} (bins : Finset ι) (K : ℝ)
    (lo hi : ι→ℝ) (a b : ι→ℕ) : Finset Triple :=
  bins.biUnion fun i => row K (lo i) (hi i) (a i) (b i)

theorem row_card (K lo hi : ℝ) (a b : ℕ) :
    (row K lo hi a b).card=(liveLabels K lo hi a b).card := by
  apply card_image_of_injective
  intro z w same
  exact congrArg (fun t : Triple => t.2.2) same

private theorem row_mem {K lo hi : ℝ} {a b s t : ℕ} {z : ℤ} :
    (s,t,z)∈row K lo hi a b ↔ a=s ∧ b=t ∧ z∈liveLabels K lo hi a b := by
  constructor
  · intro mem
    obtain ⟨w,wm,same⟩ := mem_image.mp mem
    simp only [Prod.mk_inj] at same
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact ⟨rfl,rfl,wm⟩
  · rintro ⟨rfl,rfl,zm⟩
    exact mem_image.mpr ⟨_,zm,rfl⟩

/-- In a cover with overlap at most two even at closed endpoints, any
particular triple is present in at most four bins. -/
theorem multiplicity {ι : Type*} (S : Finset ι) {K : ℝ} (kp : 0<K)
    (lo hi : ι→ℝ) (a b : ι→ℕ)
    (valid : ∀ i∈S, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈S, 0<a i+b i)
    (depth : ∀ ρ : ℝ, (S.filter fun i => lo i≤ρ ∧ ρ≤hi i).card≤2)
    (key : Triple) : (S.filter fun i => key∈row K (lo i) (hi i) (a i) (b i)).card≤4 := by
  classical
  obtain ⟨s,t,z⟩ := key
  let F := S.filter fun i => (s,t,z)∈row K (lo i) (hi i) (a i) (b i)
  have info (i : ι) (im : i∈F) : i∈S ∧ a i=s ∧ b i=t ∧ z∈liveLabels K (lo i) (hi i) s t := by
    obtain ⟨sm,tag⟩ := mem_filter.mp im
    obtain ⟨ae,be,zm⟩ := row_mem.mp tag
    exact ⟨sm,ae,be,by simpa only [←ae,←be] using zm⟩
  have choices (i : ι) (im : i∈F) :
      ∃ ρ : ℝ, (lo i≤ρ ∧ ρ≤hi i) ∧ ∃ x : ℝ, 0<x ∧ trace K s t x=z ∧ K^2/x^2=ρ := by
    obtain ⟨sm,_,_,zm⟩ := info i im
    obtain ⟨x,_,xp,eq,ratio⟩ := realizes_live kp (valid i sm).1 (valid i sm).2.1 zm
    exact ⟨_,ratio,x,xp,eq,rfl⟩
  let select (i : ι) := if hm : i∈F then (choices i hm).choose else 0
  have spec (i : ι) (im : i∈F) : (lo i≤select i ∧ select i≤hi i) ∧
      ∃ x : ℝ, 0<x ∧ trace K s t x=z ∧ K^2/x^2=select i := by
    simpa only [select,dif_pos im] using (choices i im).choose_spec
  change F.card≤4
  rcases F.eq_empty_or_nonempty with e|⟨w,wm⟩
  · simp [e]
  let R := F.image select
  have count : R.card≤2 := by
    obtain ⟨sw,ae,be,_⟩ := info w wm
    apply at_most_two_ratios kp (show 0<s+t by simpa only [←ae,←be] using weights w sw) z R
    intro ρ hit
    obtain ⟨i,im,rfl⟩ := mem_image.mp hit
    exact (spec i im).2
  let cover := fun ρ : ℝ => S.filter fun i => lo i≤ρ ∧ ρ≤hi i
  have contained : F⊆R.biUnion cover := by
    intro i im
    exact mem_biUnion.mpr ⟨select i,mem_image_of_mem select im,
      mem_filter.mpr ⟨(info i im).1,(spec i im).1⟩⟩
  exact (card_le_card contained).trans ((card_biUnion_le_card_mul R cover 2
    (fun ρ _ => depth ρ)).trans (Nat.mul_le_mul_right 2 count))

/-- Sum of finite row sizes when all entries lie in one set and each entry
occurs in at most four rows. The rows may overlap. -/
theorem incidence {ι α : Type*} (S : Finset ι) (U : Finset α) (rows : ι→Finset α)
    (includeRows : ∀ i∈S, rows i⊆U)
    (limit : ∀ t∈U, (S.filter fun i => t∈rows i).card≤4) :
    (∑ i∈S,(rows i).card)≤4*U.card := by
  classical
  have each i (im : i∈S) : (rows i).card=∑ t∈U, if t∈rows i then (1:ℕ) else 0 := by
    rw [sum_boole]
    have eq : U.filter (fun t => t∈rows i)=rows i := by
      ext t
      exact ⟨fun tm => (mem_filter.mp tm).2, fun tm => mem_filter.mpr ⟨includeRows i im tm,tm⟩⟩
    simp only [eq,Nat.cast_id]
  calc
    _ = ∑ i∈S, ∑ t∈U, if t∈rows i then (1:ℕ) else 0 := sum_congr rfl each
    _ = ∑ t∈U, ∑ i∈S, if t∈rows i then (1:ℕ) else 0 := sum_comm
    _ ≤ ∑ _t∈U,4 := sum_le_sum fun t tm => by simpa only [sum_boole,Nat.cast_id] using limit t tm
    _ = _ := by simp [mul_comm]

/-- Total live-label occurrences even on a thinned subcover are charged to
at most four copies of each distinct triple in the original cover. -/
theorem label_sum {ι : Type*} (bins S : Finset ι) (sub : S⊆bins) {K : ℝ} (kp : 0<K)
    (lo hi : ι→ℝ) (a b : ι→ℕ) (valid : ∀ i∈S, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈S, 0<a i+b i)
    (depth : ∀ ρ : ℝ, (S.filter fun i => lo i≤ρ ∧ ρ≤hi i).card≤2) :
    (∑ i∈S,(liveLabels K (lo i) (hi i) (a i) (b i)).card)≤4*(distinct bins K lo hi a b).card := by
  apply le_trans _ (incidence S (distinct bins K lo hi a b) (fun i => row K (lo i) (hi i) (a i) (b i))
    (fun i im _ tm => mem_biUnion.mpr ⟨i,sub im,tm⟩)
    (fun t _ => by
      convert multiplicity S kp lo hi a b valid weights depth t using 1
      congr 1
      ext i
      simp only [mem_filter]))
  exact (sum_congr rfl (fun i _ => (row_card K (lo i) (hi i) (a i) (b i)).symm)).le

/-- Charging all original bin visits and four copies of each distinct live
triple dominates the original per-visit, per-label lower bound. -/
theorem weighted_full_width {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^675<bins.card+4*(distinct bins (Real.sqrt N) lo hi a b).card := by
  classical
  let K := Real.sqrt (N:ℝ)
  have np : 0<N := (by positivity : 0<(2:ℕ)^2047).trans_le width
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  obtain ⟨S,sub,keep,depth⟩ := QuotientStripThinCover.thin bins lo hi covers
  let L (i : ι) := liveLabels K (lo i) (hi i) (a i) (b i)
  let cost (i : ι) := 1+(L i).card
  have each (i : ι) (im : i∈S) (room : 72≤K*(hi i-lo i)) :
      QuotientStripCoverBudget.labels K (lo i) (hi i) (a i) (b i)<cost i := by
    obtain ⟨l,h,low,high,_,ordered,_,_,_⟩ :=
      QuotientStripPellWidth.rounded_center kp (valid i (sub im)).1
        (valid i (sub im)).2.1 (valid i (sub im)).2.2 room
    have dom : firstX K (hi i)≤lastX K (lo i) := by exact_mod_cast low.trans (ordered.trans high)
    simp only [cost,L,liveLabels,if_pos dom,QuotientStripCoverBudget.labels,enclosure]
    omega
  have base := QuotientStripCoverLower.full_width S lo hi a b cost width
    (fun i im => valid i (sub im)) (fun i im => weights i (sub im))
    (fun i _ => by dsimp only [cost]; omega) each keep
  have count := label_sum bins S sub kp lo hi a b (fun i im => valid i (sub im))
    (fun i im => weights i (sub im)) depth
  have amt : S.sum cost = S.card + ∑ i∈S,(L i).card := by simp [cost,sum_add_distrib]
  rw [amt] at base
  exact base.trans_le (Nat.add_le_add (card_le_card sub) count)

/-- Even with perfect reuse of every weighted integer label, charging one
unit per original bin and one per distinct live triple costs more than 2^673. -/
theorem full_width {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {N : ℕ} (width : 2^2047≤N)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i)
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    2^673<bins.card+(distinct bins (Real.sqrt N) lo hi a b).card := by
  have raw := weighted_full_width bins lo hi a b width valid weights covers
  rw [show (2:ℕ)^675=4*2^673 by decide +kernel] at raw
  omega

end PrimeFactors.QuotientStripDistinctTraces
