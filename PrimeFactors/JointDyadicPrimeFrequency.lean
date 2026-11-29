import PrimeFactors.LastGridPrimeFrequency
import PrimeFactors.JointDyadicSumClasses

/-! # Actual frequency of a six-prefix decision in separated prime intervals

The ambiguity event factors through residues modulo 128. This lets us reuse
the two endpoint estimates and the actual prime-count bounds of
`LastGridPrimeFrequency` directly, with no prime equidistribution assumption.
The external bound is Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.3,
https://personal.math.ubc.ca/~gerg/papers/downloads/EBPAP.pdf#page=5. -/

namespace PrimeFactors.JointDyadicPrimeFrequency

open Finset JointDyadicSumClasses LastGridPrimeFrequency
open private PrimeFactors.LastGridPrimeFrequency.cell_range PrimeFactors.LastGridPrimeFrequency.center_pos
  PrimeFactors.LastGridPrimeFrequency.mem_rows from PrimeFactors.LastGridPrimeFrequency
open private PrimeFactors.JointDyadicSumClasses.word_reduce from PrimeFactors.JointDyadicSumClasses
open private PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

private theorem exceptional_rows : ∀ (i : Fin 128) (v : Fin 32),
    let p:=2*i.val+1
    let q:=p%8+8*v.val
    (p*q)%128=49 → (word p q=17 ∨ word p q=25 ↔ p%8=3 ∨ p%8=5) := by decide +kernel

/-- Although the signed sum is modulo 256, ambiguity depends on the low seven
product bits and the common three-bit factor class. -/
theorem ambiguous_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    ambiguous ((p*q)%256) (measured (p*q)) ↔ (p*q)%128=49 ∧ (p%8=3 ∨ p%8=5) := by
  rw [actual_word pp qp ne,ambiguous,Nat.mod_mod,
    (show ((p*q)%256=49 ∨ (p*q)%256=177) ↔ (p*q)%128=49 by omega)]
  apply and_congr_right
  intro hit
  let i : Fin 128 := ⟨p%256/2,by have := Nat.mod_lt p (by decide : 0<256); omega⟩
  let v : Fin 32 := ⟨q%256/8,by have := Nat.mod_lt q (by decide : 0<256); omega⟩
  have odd : p%2=1 := (Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (p*q)%2=1))).1)
  have a : 2*i.val+1=p%256 := by dsimp [i]; omega
  have same := PrimeFactors.TripledDyadicPrefix.equal_low p q one
  have b : (p%256)%8+8*v.val=q%256 := by dsimp [v]; omega
  have pr := Nat.mul_mod p q 256
  have t:=exceptional_rows i v
  dsimp only at t
  rw [a,b] at t
  rw [PrimeFactors.JointDyadicSumClasses.word_reduce]
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 8∣256)] using t (by omega)

abbrev Cell := Fin 64 × Fin 64

/-- The odd residue represented by a cell index. -/
def residue (i : Fin 64) : ℕ := 2*i.val+1

private def unit (i : Fin 64) : U := ZMod.unitOfCoprime (residue i) (by
  have odd : Odd (residue i) := ⟨i.val,rfl⟩
  exact odd.coprime_two_right.pow_right 7)

private theorem unit_val (i : Fin 64) : (unit i).val.val = residue i := by
  have hi := i.isLt
  simp only [unit,ZMod.coe_unitOfCoprime,ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (by dsimp [residue]; omega)

/-- The complete prime rectangle for one ordered pair of odd residues. -/
noncomputable def rectangle (c : Cell) : Finset (ℕ×ℕ) :=
  band false (unit c.1) ×ˢ band true (unit c.2)

/-- Actual prime pairs in any supplied union of residue cells. -/
noncomputable def population (C : Finset Cell) : Finset (ℕ×ℕ) := C.biUnion rectangle

private theorem loc {r : Bool} {i : Fin 64} {p : ℕ} :
    p∈band r (unit i) ↔ p.Prime ∧ p%128=residue i ∧ start r<p ∧ p≤start r+W := by
  rw [band,WideResiduePrimeSupply.mem_band,unit_val]

attribute [local irreducible] band LastGridPrimeFrequency.pairs

private theorem res_inj {i j : Fin 64} (e : residue i=residue j) : i=j := by
  apply Fin.ext
  dsimp [residue] at e
  omega

private theorem rect_mem {C : Finset Cell} {p q : ℕ} :
    (p,q)∈population C ↔ ∃ c∈C, p∈band false (unit c.1) ∧ q∈band true (unit c.2) := by
  simp [population,rectangle]

private theorem total_cells (C : Finset Cell) :
    (population C).card = ∑ c ∈ C, (band false (unit c.1)).card*(band true (unit c.2)).card := by
  unfold population
  rw [card_biUnion]
  · simp only [rectangle,card_product]
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro z za zb
    change z∈band false (unit a.1) ×ˢ band true (unit a.2) at za
    change z∈band false (unit b.1) ×ˢ band true (unit b.2) at zb
    obtain ⟨a1,a2⟩ := mem_product.mp za
    obtain ⟨b1,b2⟩ := mem_product.mp zb
    exact ne (Prod.ext (res_inj ((loc.mp a1).2.1.symm.trans (loc.mp b1).2.1))
      (res_inj ((loc.mp a2).2.1.symm.trans (loc.mp b2).2.1)))

attribute [local irreducible] population

/-- Generic count transfer for any event depending on the two residues modulo 128. -/
theorem transfer {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r) (C : Finset Cell) :
    let Z:=center false*center true
    C.card*(0.99808*Z) ≤ ((population C).card:ℝ) ∧
      ((population C).card:ℝ) ≤ C.card*(1.001921*Z) := by
  have lo := sum_le_sum (s:=C) fun c _ => (PrimeFactors.LastGridPrimeFrequency.cell_range left right
    (unit c.1) (unit c.2)).1
  have hi := sum_le_sum (s:=C) fun c _ => (PrimeFactors.LastGridPrimeFrequency.cell_range left right
    (unit c.1) (unit c.2)).2
  rw [total_cells]
  push_cast
  simpa only [sum_const,nsmul_eq_mul] using And.intro lo hi

noncomputable def eligible : Finset Cell := univ.filter fun c => (residue c.1*residue c.2)%8=1

noncomputable def successes : Finset Cell := eligible.filter fun c =>
  ¬((residue c.1*residue c.2)%128=49 ∧ (residue c.1%8=3 ∨ residue c.1%8=5))

/-- The count uses the 1024 eligible ordered residue pairs modulo 128. -/
theorem counts : successes.card=992 ∧ (eligible\successes).card=32 := by
  have good : successes.card=992 := by decide +kernel
  have all : eligible.card=1024 := by decide +kernel
  have sub : successes ⊆ eligible := filter_subset ..
  exact ⟨good,by rw [card_sdiff sub,all,good]⟩

private theorem representative {p : ℕ} (odd : p%2=1) :
    ∃ i : Fin 64, p%128=residue i := by
  refine ⟨⟨p%128/2,by have := Nat.mod_lt p (by decide : 0<128); omega⟩,?_⟩
  dsimp [residue]; omega

/-- The denominator includes every prime pair in the stated bands with product one modulo eight. -/
theorem mem_sample {p q : ℕ} : (p,q)∈population eligible ↔
    p.Prime ∧ q.Prime ∧ start false<p ∧ p≤start false+W ∧
    start true<q ∧ q≤start true+W ∧ (p*q)%8=1 := by
  rw [rect_mem]
  constructor
  · rintro ⟨c,h,pc,qc⟩
    obtain ⟨pp,pr,pl,ph⟩ := loc.mp pc
    obtain ⟨qp,qr,ql,qh⟩ := loc.mp qc
    change c∈univ.filter (fun k : Cell => (residue k.1*residue k.2)%8=1) at h
    have e := (mem_filter.mp h).2
    have eq := Nat.mul_mod p q 128
    rw [pr,qr] at eq
    exact ⟨pp,qp,pl,ph,ql,qh,by omega⟩
  · rintro ⟨pp,qp,pl,ph,ql,qh,one⟩
    obtain ⟨op,oq⟩ := Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : (p*q)%2=1))
    obtain ⟨i,pi⟩ := representative (Nat.odd_iff.mp op)
    obtain ⟨j,qj⟩ := representative (Nat.odd_iff.mp oq)
    refine ⟨(i,j),?_,loc.mpr ⟨pp,pi,pl,ph⟩,loc.mpr ⟨qp,qj,ql,qh⟩⟩
    apply (mem_filter (p:=fun c : Cell => (residue c.1*residue c.2)%8=1)).mpr
    refine ⟨mem_univ _,?_⟩
    have eq := Nat.mul_mod p q 128
    rw [pi,qj] at eq
    change (residue i*residue j)%8=1
    omega

/-- Restricting a set of cells tests the given predicate on the actual prime remainders. -/
theorem mem_filter_residues {C : Finset Cell} {p q : ℕ} (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (p,q)∈population (C.filter fun c => P (residue c.1) (residue c.2)) ↔
      (p,q)∈population C ∧ P (p%128) (q%128) := by
  constructor
  · intro hit
    obtain ⟨c,inc,pc,qc⟩ := rect_mem.mp hit
    obtain ⟨hc,good⟩ := mem_filter.mp inc
    exact ⟨rect_mem.mpr ⟨c,hc,pc,qc⟩,by rwa [(loc.mp pc).2.1,(loc.mp qc).2.1]⟩
  · rintro ⟨hit,good⟩
    obtain ⟨c,hc,pc,qc⟩ := rect_mem.mp hit
    rw [(loc.mp pc).2.1,(loc.mp qc).2.1] at good
    exact rect_mem.mpr ⟨c,mem_filter.mpr ⟨hc,good⟩,pc,qc⟩

/-- The numerator is precisely the six-reading success event on actual products. -/
theorem mem_success {p q : ℕ} : (p,q)∈population successes ↔
    (p,q)∈population eligible ∧ ¬ambiguous ((p*q)%256) (measured (p*q)) := by
  let P (a b : ℕ) := ¬((a*b)%128=49 ∧ (a%8=3 ∨ a%8=5))
  change (p,q)∈population (eligible.filter fun c=>P (residue c.1) (residue c.2)) ↔ _
  rw [mem_filter_residues (C:=eligible) (p:=p) (q:=q) P]
  apply and_congr_right
  intro inside
  obtain ⟨pp,qp,_,ph,ql,_,one⟩ := mem_sample.mp inside
  rw [show start false+W=start true by decide +kernel] at ph
  rw [ambiguous_iff pp qp (ph.trans_lt ql).ne one]
  dsimp only [P]
  rw [← Nat.mul_mod p q 128,Nat.mod_mod_of_dvd _ (by decide : 8∣128)]

/-- The two disjoint prime intervals give sorted, full-width 2048-bit products. -/
theorem full_size {C : Finset Cell} {p q : ℕ} (h : (p,q)∈population C) :
    2^1023≤p ∧ p<q ∧ q<2^1024 ∧ 2^2047≤p*q ∧ p*q<2^2048 := by
  obtain ⟨c,_,pc,qc⟩ := rect_mem.mp h
  apply LastGridPrimeFrequency.full_size (n:=unit c.1*unit c.2)
  apply PrimeFactors.LastGridPrimeFrequency.mem_rows.mpr
  exact ⟨unit c.1,mem_univ _,pc,by simpa using qc⟩

/-- Each counted prime pair yields a different integer product. -/
theorem distinct_products (C : Finset Cell) :
    ((population C).image fun z=>z.1*z.2).card=(population C).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ hp ⟨a,b⟩ ha eq
  obtain ⟨x,_,pc,_⟩ := rect_mem.mp hp
  obtain ⟨y,_,ac,bc⟩ := rect_mem.mp ha
  obtain ⟨pp,_,_,ph⟩ := loc.mp pc
  obtain ⟨bp,_,bl,_⟩ := loc.mp bc
  rw [show start false+W=start true by decide +kernel] at ph
  change p*q=a*b at eq
  have div : p∣a*b := eq ▸ dvd_mul_right p q
  have same : p=a := (pp.dvd_mul.mp div).elim (Nat.prime_dvd_prime_iff_eq pp (loc.mp ac).1).mp
    (fun other => False.elim ((ph.trans_lt bl).ne ((Nat.prime_dvd_prime_iff_eq pp bp).mp other)))
  subst a
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos eq)

/-- The two parts of any finite selection use the same positive normalizing factor. -/
theorem partition_estimates {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r)
    {C E : Finset Cell} (sub : E⊆C) :
    ∃ Z : ℝ, 0<Z ∧ (population E).card+(population (C\E)).card=(population C).card ∧
      ((E.card:ℝ)*(0.99808*Z) ≤ (population E).card ∧ ((population E).card:ℝ) ≤ E.card*(1.001921*Z)) ∧
      (((C\E).card:ℝ)*(0.99808*Z) ≤ (population (C\E)).card ∧
        ((population (C\E)).card:ℝ) ≤ (C\E).card*(1.001921*Z)) := by
  refine ⟨center false*center true,mul_pos (PrimeFactors.LastGridPrimeFrequency.center_pos false)
    (PrimeFactors.LastGridPrimeFrequency.center_pos true),?_,transfer left right E,transfer left right (C\E)⟩
  simp_rw [total_cells]
  rw [add_comm,sum_sdiff sub]

/-- Actual success is between 96.863% and 96.887% on this finite population.
The explicit analytic premises are BMOR Theorem 1.3 at the interval endpoints. -/
theorem frequency {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r) :
    let H:=(population successes).card
    let T:=(population eligible).card
    0<T ∧ 0.96863 < (H:ℝ)/T ∧ (H:ℝ)/T < 0.96887 := by
  have sub : successes⊆eligible := filter_subset ..
  obtain ⟨Z,z,split,good,bad⟩ := partition_estimates left right sub
  have eq := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  rw [counts.1] at good
  rw [counts.2] at bad
  push_cast at good bad
  have pos : (0:ℝ)<(population eligible).card := by nlinarith only [good.1,bad.1,eq,z]
  refine ⟨by exact_mod_cast pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
    nlinarith only [good.1,good.2,bad.1,bad.2,eq,z]

end PrimeFactors.JointDyadicPrimeFrequency
