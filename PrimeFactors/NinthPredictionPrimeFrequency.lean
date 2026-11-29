import PrimeFactors.NinthPrefixPredictionError
import PrimeFactors.JointDyadicPrimeFrequency

/-! # Optimal early signed-sum guess on two prime intervals

The model observes the product modulo 128 and all fourteen proper grid
parities below one ninth. On its only ambiguous transcript, four residue
cells give 10 and two give 26. BMOR's endpoint bounds preserve that
majority on the finite prime population. Mistakes have unit cost. -/

namespace PrimeFactors.NinthPredictionPrimeFrequency

open Finset NinthPrefixRefinement
open NinthPrefixPredictionError (Observation Sites observe zeros)
open NinthPrefixExceptionalStates (NeedsFinal unique_transcript needs_final_iff exceptional profiles)
open JointDyadicPrimeFrequency (Cell population rectangle residue eligible partition_estimates mem_filter_residues)

set_option maxRecDepth 4096
attribute [local irreducible] population

/-- The zero numerator is included for convenience and carries no information. -/
noncomputable def actual (N : ℕ) : Observation 1 :=
  (N%128,fun j=>((JacobiEighthParity.characterSum N (j.val*N/128):ZMod 2)).val)

private theorem observed {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    actual (p*q)=observe 1 (p,q) := by
  refine Prod.ext (show (actual (p*q)).1=(observe 1 (p,q)).1 from rfl) ?_
  funext j
  have bound : 9*j.val<128 := j.property
  have proper : j.val<128 := by omega
  change ((JacobiEighthParity.characterSum (p*q) (j.val*(p*q)/128):ZMod 2)).val=raw 128 p q j.val
  rw [TripledDyadicPrefix.actual pp qp ne proper,ZMod.val_natCast]
  simp only [raw,TripledDyadicPrefix.raw,Nat.mod_mod]

private theorem common {p q : ℕ} (one : (p*q)%8=1) :
    (p%128,q%128)∈exceptional 128 ↔ observe 1 (p,q)=zeros 1 := by
  change (p%width 1,q%width 1)∈exceptional (width 1) ↔ _
  rw [←(needs_final_iff (k:=1) one),unique_transcript one]
  constructor
  · rintro ⟨panel,word⟩
    exact Prod.ext panel (funext fun j=>word j.val j.property)
  · intro same
    exact ⟨congrArg Prod.fst same,fun j small=>congrFun (congrArg Prod.snd same) ⟨j,small⟩⟩

/-- Predict 10 on the exceptional word. Else every compatible modular row gives the same sum. -/
noncomputable def guess (w : Observation 1) : ℕ := by
  classical
  exact if w=zeros 1 then 10 else
    if h : ∃ z∈NinthPrefixExceptionalStates.eligible 1, observe 1 z=w then oriented (h.choose.1+h.choose.2) else 0

private theorem reduction (p q : ℕ) (one : (p*q)%8=1) :
    (p%128,q%128)∈NinthPrefixExceptionalStates.eligible 1 ∧
    observe 1 (p%128,q%128)=observe 1 (p,q) := by
  have prod:=Nat.mul_mod p q 128
  have small := (show p*q≡p%128*(q%128) [MOD 128] from prod).of_dvd (by decide : 8∣128)
  have odd:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  refine ⟨NinthPrefixExceptionalStates.mem_eligible.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Eq.trans small.symm one⟩,?_⟩
  exact Prod.ext prod.symm (funext fun j=>(DyadicParityLaneCollapse.reduce_factors (by decide : 0<128)
    (by decide) odd.1 odd.2 j.val).symm)

attribute [local irreducible] NinthPrefixExceptionalStates.eligible

private theorem off_common (p q : ℕ) (one : (p*q)%8=1) (outside : observe 1 (p,q)≠zeros 1) :
    guess (observe 1 (p,q))=oriented (p+q) := by
  classical
  have seen : ∃ z∈NinthPrefixExceptionalStates.eligible 1, observe 1 z=observe 1 (p,q) :=
    ⟨(p%128,q%128),(reduction p q one).1,(reduction p q one).2⟩
  simp only [guess,if_neg outside,dif_pos seen]
  by_contra diff
  have need : NeedsFinal 1 p q :=
    ⟨seen.choose.1,seen.choose.2,congrArg Prod.fst seen.choose_spec.2.symm,
      fun j hj=>congrFun (congrArg Prod.snd seen.choose_spec.2.symm) ⟨j,hj⟩,Ne.symm diff⟩
  exact outside ((common one).mp ((needs_final_iff (k:=1) one).mp need))

noncomputable def rare : Finset Cell := eligible.filter fun c => (residue c.1,residue c.2)∈exceptional 128
noncomputable def missed : Finset Cell := rare.filter fun c => oriented (residue c.1+residue c.2)=26

private theorem rare_subset : rare⊆eligible := filter_subset ..
private theorem missed_subset : missed⊆rare := filter_subset ..

private theorem known (p q : ℕ) (h : (p,q)∈population eligible) :
    actual (p*q)=observe 1 (p,q) ∧ (p*q)%8=1 := by
  obtain ⟨pp,qp,_,_,_,_,one⟩:=JointDyadicPrimeFrequency.mem_sample.mp h
  exact ⟨observed pp qp (JointDyadicPrimeFrequency.full_size h).2.1.ne,one⟩

/-- Exactly the pairs with the one ambiguous actual transcript. -/
theorem mem_rare {p q : ℕ} : (p,q)∈population rare ↔ (p,q)∈population eligible ∧ actual (p*q)=zeros 1 := by
  rw [rare,mem_filter_residues (C:=eligible) (p:=p) (q:=q) (fun a b=>(a,b)∈exceptional 128)]
  apply and_congr_right
  intro h
  obtain ⟨word,one⟩:=known p q h
  rw [word]
  exact common one

private theorem oriented_reduce (p q : ℕ) : oriented (p%128+q%128)=oriented (p+q) := by
  have eq:=Nat.add_mod p q 128
  simp only [oriented]
  split <;> split <;> omega

/-- Within the exceptional transcript the two missed residue cells give sum 26. -/
theorem mem_missed {p q : ℕ} : (p,q)∈population missed ↔ (p,q)∈population rare ∧ oriented (p+q)=26 := by
  rw [missed,mem_filter_residues (C:=rare) (p:=p) (q:=q) (fun a b=>oriented (a+b)=26),oriented_reduce]

private theorem rare_values {p q : ℕ} (h : (p,q)∈population rare) :
    oriented (p+q)=10 ∨ oriented (p+q)=26 := by
  obtain ⟨inside,word⟩:=mem_rare.mp h
  obtain ⟨actualEq,one⟩:=known p q inside
  have ends:=(common one).mpr (actualEq.symm.trans word)
  rcases mem_union.mp ends with a|b
  · exact .inl (((profiles (k:=1) one).1 (NinthPrefixExceptionalStates.mem_ten.mp a)).2.1)
  · exact .inr (((profiles (k:=1) one).2 (NinthPrefixExceptionalStates.mem_twentySix.mp b)).2.1)

/-- The actual set of incorrect predictions on the complete eligible sample. -/
noncomputable def errors (f : Observation 1 → ℕ) := (population eligible).filter fun z=>f (actual (z.1*z.2))≠oriented (z.1+z.2)

theorem guess_errors : errors guess=population missed := by
  ext ⟨p,q⟩
  rw [errors,mem_filter,mem_missed,mem_rare]
  constructor
  · rintro ⟨inside,bad⟩
    obtain ⟨eq,one⟩:=known p q inside
    by_cases word : actual (p*q)=zeros 1
    · have choice:=rare_values (mem_rare.mpr ⟨inside,word⟩)
      have pred : guess (actual (p*q))=10 := by simp [guess,word]
      exact ⟨⟨inside,word⟩,choice.resolve_left (fun h=>bad (pred.trans h.symm))⟩
    · exact False.elim (bad (eq ▸ off_common p q one (fun h=>word (eq.trans h))))
  · rintro ⟨⟨inside,word⟩,ans⟩
    exact ⟨inside,by simp [guess,word,ans]⟩

private theorem mem_ten_group {p q : ℕ} : (p,q)∈population (rare\missed) ↔
    (p,q)∈population rare ∧ oriented (p+q)=10 := by
  have cut : rare\missed=rare.filter fun c=>oriented (residue c.1+residue c.2)≠26 := by
    ext c; simp only [missed,mem_sdiff,mem_filter]; tauto
  rw [cut,mem_filter_residues (C:=rare) (p:=p) (q:=q) (fun a b=>oriented (a+b)≠26),oriented_reduce]
  apply and_congr_right
  intro h
  rcases rare_values h with x|x <;> omega

private theorem counts : eligible.card=1024 ∧ rare.card=6 ∧ missed.card=2 := by decide +kernel

/-- More actual prime products give sum 10 than sum 26 at the common observation. -/
theorem majority {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) :
    (population missed).card < (population (rare\missed)).card := by
  obtain ⟨Z,z,_,bad,good⟩:=partition_estimates left right missed_subset
  have four : (rare\missed).card=4 := by rw [card_sdiff missed_subset,counts.2.1,counts.2.2]
  rw [counts.2.2] at bad
  rw [four] at good
  exact_mod_cast (show ((population missed).card:ℝ)<(population (rare\missed)).card by
    norm_num only [Nat.cast_ofNat] at bad good
    nlinarith only [bad.2,good.1,z])

/-- No deterministic rule on the supplied readings makes fewer mistakes.
Giving any answer other than 10 at the exceptional word strictly increases them. -/
theorem optimal {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) (f : Observation 1 → ℕ) :
    (errors guess).card≤(errors f).card ∧ (f (zeros 1)≠10 → (errors guess).card<(errors f).card) := by
  rw [guess_errors]
  by_cases chose : f (zeros 1)=10
  · refine ⟨card_le_card ?_,fun h=>False.elim (h chose)⟩
    rintro ⟨p,q⟩ wrong
    obtain ⟨rareHit,out⟩:=mem_missed.mp wrong
    obtain ⟨inside,word⟩:=mem_rare.mp rareHit
    exact mem_filter.mpr ⟨inside,by change f (actual (p*q))≠oriented (p+q); rw [word,chose,out]; decide⟩
  · have sub : population (rare\missed)⊆errors f := by
      rintro ⟨p,q⟩ ten
      obtain ⟨rareHit,out⟩:=mem_ten_group.mp ten
      obtain ⟨inside,word⟩:=mem_rare.mp rareHit
      exact mem_filter.mpr ⟨inside,by change f (actual (p*q))≠oriented (p+q); rwa [word,out]⟩
    have strict:=(majority left right).trans_le (card_le_card sub)
    exact ⟨strict.le,fun _=>strict⟩

private theorem share {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) {C E : Finset Cell} (sub : E⊆C) {H F : ℕ}
    (hits : E.card=H) (misses : (C\E).card=F) (hp : 0<H) (lo hi : ℝ)
    (hl : 0≤lo ∧ lo≤1) (hh : 0≤hi ∧ hi≤1)
    (lower : lo*(H*0.99808+F*1.001921)<H*0.99808)
    (upper : H*1.001921<hi*(H*1.001921+F*0.99808)) :
    let T:=(population C).card
    let N:=(population E).card
    0<T ∧ lo<(N:ℝ)/T ∧ (N:ℝ)/T<hi := by
  obtain ⟨Z,z,split,a,b⟩:=partition_estimates left right sub
  rw [hits] at a
  rw [misses] at b
  have eq:=congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  have pos : 0<(H:ℝ)*(0.99808*Z) := by positivity
  have denom : (0:ℝ)<(population C).card := by nlinarith only [a.1,b.1,eq,pos,Nat.cast_nonneg (population (C\E)).card (α:=ℝ)]
  refine ⟨by exact_mod_cast denom,(lt_div_iff₀ denom).mpr ?_,(div_lt_iff₀ denom).mpr ?_⟩
  · rw [←eq]
    nlinarith only [mul_lt_mul_of_pos_right lower z,mul_le_mul_of_nonneg_left a.1 (sub_nonneg.mpr hl.2),
      mul_le_mul_of_nonneg_left b.2 hl.1]
  · rw [←eq]
    nlinarith only [mul_lt_mul_of_pos_right upper z,mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr hh.2),
      mul_le_mul_of_nonneg_left b.1 hh.1]

/-- Error over all eligible prime products and conditional on the one ambiguous
transcript, as well as the frequency of that transcript. -/
theorem frequency {l r : ℝ} (left : LastGridPrimeFrequency.Endpoints false l)
    (right : LastGridPrimeFrequency.Endpoints true r) :
    let T:=(population eligible).card
    let U:=(population rare).card
    let E:=(errors guess).card
    0<T ∧ 0<U ∧ 0.0019456<(E:ℝ)/T ∧ (E:ℝ)/T<0.0019607 ∧
      0.33248<(E:ℝ)/U ∧ (E:ℝ)/U<0.33419 ∧
      0.0058370<(U:ℝ)/T ∧ (U:ℝ)/T<0.0058818 := by
  rw [guess_errors]
  have se:=missed_subset.trans rare_subset
  have f₁ : (eligible\missed).card=1022 := by rw [card_sdiff se,counts.1,counts.2.2]
  have f₂ : (rare\missed).card=4 := by rw [card_sdiff missed_subset,counts.2.1,counts.2.2]
  have f₃ : (eligible\rare).card=1018 := by rw [card_sdiff rare_subset,counts.1,counts.2.1]
  have a:=share left right se counts.2.2 f₁ (by decide) 0.0019456 0.0019607
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b:=share left right missed_subset counts.2.2 f₂ (by decide) 0.33248 0.33419
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c:=share left right rare_subset counts.2.1 f₃ (by decide) 0.0058370 0.0058818
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨a.1,b.1,a.2.1,a.2.2,b.2.1,b.2.2,c.2⟩

end PrimeFactors.NinthPredictionPrimeFrequency
