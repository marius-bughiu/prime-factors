import PrimeFactors.OddPrefixWindowCompetitors

/-! # A uniform bound on first endings compatible with an initial third -/

namespace PrimeFactors.OddPrefixThirdCompetitors
open Finset OddPrefixShiftKernel ThirdGridFlatProfiles OddPrefixThirdResonance
open scoped Classical

/-- All first remainders for a product-compatible row agreeing at the initial third. -/
noncomputable abbrev competitors {d : ℕ} [NeZero d] (a b : (ZMod d)ˣ) :=
  OddPrefixWindowCompetitors.competitors (cutoff d) a b

private theorem frequency_condition {d : ℕ} [Fact d.Prime] (lo : Odd d) :
    OddPrefixWindowCompetitors.Resonates (cutoff d) (nearTwo d).toFinset (nearEven d).toFinset := by
  intro a b c e same
  simpa only [List.mem_toFinset] using resonance lo a b c e same

private theorem menu_size (d : ℕ) :
    2*(12*(nearTwo d).toFinset.card+4*(nearEven d).toFinset.card)≤192 := by
  have a : (nearTwo d).toFinset.card≤5 := List.toFinset_card_le _
  have b : (nearEven d).toFinset.card≤9 := List.toFinset_card_le _
  omega

/-- The three exclusions involve the fixed first row only. -/
theorem at_most_192 {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b : (ZMod d)ˣ)
    (ga : a.val∉nearTwo d) (gb : b.val∉nearTwo d) (gab : a.val+b.val∉nearTwo d) :
    (competitors a b).card≤192 :=
  (OddPrefixWindowCompetitors.generic _ _ (frequency_condition lo) a b
    (by simpa using ga) (by simpa using gb) (by simpa using gab)).trans (menu_size d)

noncomputable def exceptional {d : ℕ} [Fact d.Prime] (r : ZMod d) :=
  univ.filter (fun x : ZMod d=> x≠0 ∧ (x∈nearTwo d ∨ r/x∈nearTwo d ∨ x+r/x∈nearTwo d))

/-- Each fixed nonzero product has at most 18 first endings at which one
of the three exclusions of the preceding bound fails. -/
theorem exceptional_count {d : ℕ} [Fact d.Prime] {r : ZMod d} (rn : r≠0) :
    (exceptional r).card≤18 := by
  let L : List (ZMod d):=[1,-1,2,-2]
  let P:=L.toFinset
  let Q:=(nearTwo d).toFinset
  let S:=univ.filter (fun x : ZMod d=>x≠0 ∧ x+r/x∈Q)
  have lin: S.card≤2*Q.card := by
    apply OddGridHarmonicExceptions.linear_family Q (fun _=>1) (fun x=> -x) (fun _=>1) r rn
      (fun _ _=>Or.inl one_ne_zero)
    intro x h
    obtain ⟨nz,near⟩:=(mem_filter.mp h).2
    exact ⟨nz,x+r/x,near,by ring⟩
  have notzero (x : ZMod d) (nz : x≠0) (h : x∈nearTwo d) : x∈P := by
    change x∈0::L at h
    exact List.mem_toFinset.mpr ((List.mem_cons.mp h).resolve_left nz)
  have inside : exceptional r⊆(P∪P.image (fun z=>r/z))∪S := by
    intro x h
    obtain ⟨nz,a|b|c⟩:=(mem_filter.mp h).2
    · exact mem_union_left _ (mem_union_left _ (notzero x nz a))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨r/x,notzero _ (div_ne_zero rn nz) b,div_div_cancel₀ rn⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,nz,List.mem_toFinset.mpr c⟩)
  have hP : P.card≤4 := List.toFinset_card_le L
  have hQ : Q.card≤5 := List.toFinset_card_le (nearTwo d)
  have sum : (exceptional r).card≤P.card+(P.image (fun z=>r/z)).card+S.card :=
    (card_le_card inside).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have image := card_image_le (s:=P) (f:=fun z=>r/z)
  omega

/-- The bound includes all exceptional rows and the equivalent representatives
obtained by interchanging or simultaneously negating the factors. -/
theorem all_rows {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b : (ZMod d)ˣ) :
    (competitors a b).card≤192 :=
  (OddPrefixWindowCompetitors.all_rows _ _ (frequency_condition lo) a b).trans (menu_size d)

end PrimeFactors.OddPrefixThirdCompetitors
