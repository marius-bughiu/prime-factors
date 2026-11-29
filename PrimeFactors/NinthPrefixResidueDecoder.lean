import PrimeFactors.ProductDependentNinthPrefix

/-! # At most 24 child residue pairs at an unresolved refinement

The inputs to a refinement are the public product, the previous survivors,
and two observed bits. Inherited bits are reused by scaling the numerator. -/

namespace PrimeFactors.NinthPrefixResidueDecoder

open Finset NinthPrefixRefinement NinthPrefixExceptionalStates

abbrev Pair := ℕ × ℕ

/-- Reference specification of the rows consistent with public N and readings w. -/
noncomputable def candidates (k N : ℕ) (w : ℕ → ℕ) : Finset Pair :=
  (eligible k).filter fun z=>z.1*z.2%width k=N%width k ∧
    ∀ j∈lowMenu k, raw (width k) z.1 z.2 j=w j

def ambiguous (S : Finset Pair) : Prop :=
  ∃ x∈S, ∃ y∈S, oriented (x.1+x.2)≠oriented (y.1+y.2)

private theorem rival_member {k N : ℕ} {w : ℕ → ℕ} {x y : Pair}
    (hx : x∈candidates k N w) (hy : y∈candidates k N w)
    (diff : oriented (x.1+x.2)≠oriented (y.1+y.2)) : x∈exceptional (width k) := by
  obtain ⟨ex,px,rx⟩:=mem_filter.mp hx
  obtain ⟨_,py,ry⟩:=mem_filter.mp hy
  obtain ⟨lp,lq,one⟩:=mem_eligible.mp ex
  have r:=rivals one (show x.1*x.2≡y.1*y.2 [MOD width k] from px.trans py.symm)
    (fun j hj=>(rx j hj).trans (ry j hj).symm) diff
  rw [exceptional_eq,mem_union]
  rcases r with h|h
  · left; simpa only [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq,Prod.mk.eta] using mem_ten.mpr h.1
  · right; simpa only [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq,Prod.mk.eta] using mem_twentySix.mpr h.2

/-- An ambiguous survivor set has at most six rows for any public transcript,
including a proposed transcript that was not emitted by actual prime factors. -/
theorem old_budget {k N : ℕ} {w : ℕ → ℕ} (h : ambiguous (candidates k N w)) :
    (candidates k N w).card≤6 := by
  obtain ⟨x,hx,y,hy,diff⟩:=h
  rw [←exceptional_card k]
  apply card_le_card
  intro z hz
  by_cases eq : oriented (z.1+z.2)=oriented (x.1+x.2)
  · exact rival_member hz hy (eq ▸ diff)
  · exact rival_member hz hx eq

private noncomputable def lifts (H : ℕ) (z : Pair) : Finset Pair :=
  ({z.1,z.1+H} : Finset ℕ).product {z.2,z.2+H}

/-- Generate the four children of each old residue pair. -/
noncomputable def expand (k : ℕ) (S : Finset Pair) : Finset Pair :=
  S.biUnion (lifts (width k))

/-- The filter consumes just the public product residue and the two new bits. -/
noncomputable def step (k N : ℕ) (S : Finset Pair) (first next : ℕ) : Finset Pair :=
  (expand k S).filter fun z=>z.1*z.2%width (k+1)=N%width (k+1) ∧
    raw (width (k+1)) z.1 z.2 1=first ∧ raw (width (k+1)) z.1 z.2 (8*2^k+1)=next

private theorem twice (k : ℕ) : width (k+1)=2*width k := by dsimp [width]; rw [pow_succ]; ring

private theorem width_pos (k : ℕ) : 0<width k := by dsimp [width]; positivity

private theorem lift_mem {H : ℕ} {z y : Pair} : z∈lifts H y ↔
    (z.1=y.1 ∨ z.1=y.1+H) ∧ (z.2=y.2 ∨ z.2=y.2+H) := by
  simp only [lifts,product_eq_sprod,mem_product,mem_insert,mem_singleton]

private theorem projection {H p : ℕ} (bound : p<2*H) : p=p%H ∨ p=p%H+H := by
  by_cases h : p<H
  · exact .inl (Nat.mod_eq_of_lt h).symm
  · right; rw [Nat.mod_eq_sub_mod (by omega : H≤p), Nat.mod_eq_of_lt (by omega)]; omega

private theorem lifted {H p u : ℕ} (small : u<H) (h : p=u ∨ p=u+H) :
    p<2*H ∧ p%H=u := by
  rcases h with rfl|rfl
  · exact ⟨by omega,Nat.mod_eq_of_lt small⟩
  · exact ⟨by omega,by rw [Nat.add_mod_right,Nat.mod_eq_of_lt small]⟩

private theorem lower_one {k p q : ℕ} :
    (p%width k*(q%width k))%8=(p*q)%8 :=
  ((Nat.mod_modEq p (width k)).mul (Nat.mod_modEq q (width k))).of_dvd
    ((by decide : 8∣64).trans (dvd_mul_right ..))

private theorem inherited {k p q : ℕ} (one : p*q%8=1) (j : ℕ) :
    raw (width (k+1)) p q (2*j)=raw (width k) (p%width k) (q%width k) j := by
  rw [twice,scale _ _ _ _ _ (by decide)]
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  exact DyadicParityLaneCollapse.reduce_factors (width_pos k) ((by decide : 2∣64).trans (dvd_mul_right ..)) po qo j

/-- This bounded update gives exactly the same rows as scanning the full
finer grid against all earlier and current observations. -/
theorem step_exact (k N : ℕ) (w : ℕ → ℕ) :
    step k N (candidates k N (fun j=>w (2*j))) (w 1) (w (8*2^k+1))=candidates (k+1) N w := by
  ext ⟨p,q⟩
  have pos:=width_pos k
  have divides : width k∣width (k+1) := by rw [twice]; exact dvd_mul_left ..
  constructor
  · intro h
    obtain ⟨expanded,prod,first,next⟩:=mem_filter.mp h
    obtain ⟨⟨u,v⟩,old,child⟩:=mem_biUnion.mp expanded
    obtain ⟨bounds,_,oldRead⟩:=mem_filter.mp old
    obtain ⟨smallU,smallV,oldOne⟩:=mem_eligible.mp bounds
    obtain ⟨largP,oldP⟩:=lifted smallU (lift_mem.mp child).1
    obtain ⟨largQ,oldQ⟩:=lifted smallV (lift_mem.mp child).2
    have one : (p*q)%8=1 := by
      rw [←lower_one (k:=k),oldP,oldQ]; exact oldOne
    apply mem_filter.mpr
    refine ⟨mem_eligible.mpr ⟨by rwa [twice],by rwa [twice],one⟩,prod,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|rest
    · exact first
    rcases mem_insert.mp rest with rfl|inheritedJ
    · exact next
    obtain ⟨i,hi,rfl⟩:=mem_image.mp inheritedJ
    rw [inherited one i,oldP,oldQ]
    exact oldRead i hi
  · intro h
    obtain ⟨bounds,prod,read⟩:=mem_filter.mp h
    obtain ⟨hp,hq,one⟩:=mem_eligible.mp bounds
    rw [twice] at hp hq
    apply mem_filter.mpr
    refine ⟨?_,prod,read 1 (mem_insert_self ..),read _ (mem_insert_of_mem (mem_insert_self ..))⟩
    apply mem_biUnion.mpr
    refine ⟨(p%width k,q%width k),?_,lift_mem.mpr ⟨projection hp,projection hq⟩⟩
    apply mem_filter.mpr
    have lowerProd := (((Nat.mod_modEq p (width k)).mul (Nat.mod_modEq q (width k))).trans
      ((show p*q≡N [MOD width (k+1)] from prod).of_dvd divides))
    refine ⟨mem_eligible.mpr ⟨Nat.mod_lt _ pos,Nat.mod_lt _ pos,(lower_one (k:=k)).trans one⟩,
      lowerProd,?_⟩
    intro j hj
    rw [←inherited one j]
    exact read _ (mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨j,hj,rfl⟩)))

/-- A direct base census has 256 rows. Each refinement entered with two
different remaining answers needs to test at most 24 ordered children. -/
theorem child_budget {k N : ℕ} {w : ℕ → ℕ} (h : ambiguous (candidates k N w)) :
    (eligible 0).card=256 ∧ (expand k (candidates k N w)).card≤24 := by
  refine ⟨by rw [eligible_card]; decide,?_⟩
  have pos:=width_pos k
  have four (z : Pair) : (lifts (width k) z).card=4 := by
    rw [lifts,product_eq_sprod,card_product]
    simp (disch := (simp only [mem_singleton]; omega)) only [card_insert_of_not_mem,card_singleton]
  have cap := card_biUnion_le_card_mul (candidates k N w) (lifts (width k)) (n:=4) (fun z _=>(four z).le)
  dsimp only [expand]
  have small:=old_budget h
  omega



/-- An actual public readout at the chosen dyadic width. -/
noncomputable def observed (k N j : ℕ) : ℕ :=
  ((JacobiEighthParity.characterSum N (j*N/width k) : ZMod 2)).val

theorem observed_scale (k N j : ℕ) : observed (k+1) N (2*j)=observed k N j := by
  simp only [observed,twice,Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

theorem observed_step (k N : ℕ) :
    step k N (candidates k N (observed k N)) (observed (k+1) N 1)
      (observed (k+1) N (8*2^k+1))=candidates (k+1) N (observed (k+1) N) := by
  simpa only [observed_scale] using step_exact k N (observed (k+1) N)

private theorem oriented_reduce (k p q : ℕ) :
    oriented (p%width k+q%width k)=oriented (p+q) := by
  have eq:=(Nat.mod_modEq p (width k)).add (Nat.mod_modEq q (width k))
  have e : (p%width k+q%width k)%8=(p+q)%8 := eq.of_dvd
    ((by decide : 8∣64).trans (dvd_mul_right ..))
  have t : (p%width k+q%width k)%32=(p+q)%32 := eq.of_dvd
    ((by decide : 32∣64).trans (dvd_mul_right ..))
  simp only [oriented,e,t]

theorem true_member (k : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1) :
    (p%width k,q%width k)∈candidates k (p*q) (observed k (p*q)) := by
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  refine mem_filter.mpr ⟨mem_eligible.mpr ⟨Nat.mod_lt _ (width_pos k),Nat.mod_lt _ (width_pos k),
    (lower_one (k:=k)).trans one⟩, ((Nat.mod_modEq p (width k)).mul (Nat.mod_modEq q (width k))),?_⟩
  intro j hj
  have cut:=low_bound k hj
  have red : raw (width k) p q j=raw (width k) (p%width k) (q%width k) j :=
    DyadicParityLaneCollapse.reduce_factors (width_pos k) ((by decide : 2∣64).trans (dvd_mul_right ..)) po qo j
  rw [observed,TripledDyadicPrefix.actual pp qp ne (by omega : j<width k),ZMod.val_natCast]
  simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using red.symm

/-- When all surviving rows agree, choosing any of them gives the true oriented sum. -/
theorem stop_sound (k : ℕ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (one : (p*q)%8=1)
    (done : ¬ ambiguous (candidates k (p*q) (observed k (p*q)))) {z : Pair}
    (hz : z∈candidates k (p*q) (observed k (p*q))) : oriented (z.1+z.2)=oriented (p+q) := by
  rw [←oriented_reduce k p q]
  by_contra diff
  exact done ⟨z,hz,_,true_member k pp qp ne one,diff⟩

/-- Actual measured rows are uniform once the designated public width is reached. -/
theorem sure_stop {k p q : ℕ} (chosen : ProductDependentNinthPrefix.depth (p*q)=some k)
    : ¬ ambiguous (candidates k (p*q) (observed k (p*q))) := by
  obtain ⟨escape,_,_⟩:=ProductDependentNinthPrefix.depth_spec.mp chosen
  rintro ⟨x,hx,y,hy,diff⟩
  obtain ⟨ex,px,rx⟩:=mem_filter.mp hx
  obtain ⟨_,py,ry⟩:=mem_filter.mp hy
  have oneX:=(mem_eligible.mp ex).2.2
  exact diff (ProductDependentNinthPrefix.determines oneX (fun nine=>escape (px.symm.trans nine))
    (show x.1*x.2≡y.1*y.2 [MOD width k] from px.trans py.symm)
    (fun j hj=>(rx j hj).trans (ry j hj).symm))

open scoped Classical in
noncomputable def childTests (k N : ℕ) (w : ℕ → ℕ) : ℕ :=
  if ambiguous (candidates k N w) then (expand k (candidates k N w)).card else 0

/-- A conservative total includes the complete starting census and a 24-child
allowance at every level through the chosen depth. -/
theorem total_budget (k N : ℕ) (w : ℕ → ℕ → ℕ) : (eligible 0).card +
    (∑ i∈range k, childTests i N (w i)) ≤ 256+24*k := by
  have each i : childTests i N (w i)≤24 := by
    classical
    unfold childTests
    split_ifs with h
    · exact (child_budget h).2
    · decide
  have sum := sum_le_sum (s:=range k) (fun i _=>each i)
  have base : (eligible 0).card=256 := by rw [eligible_card]; decide
  rw [base]
  apply Nat.add_le_add_left
  exact sum.trans_eq (by simp [Nat.mul_comm])

/-- At 26,441 the base transcript has the exceptional six pairs. Product
73 modulo 128 and the two new bits 0 and 1 retain four of their 24 lifts. -/
theorem control :
    (expand 0 (exceptional 64)).card=24 ∧
    step 0 26441 (exceptional 64) 0 1 = {(9,65),(65,9),(63,119),(119,63)} ∧
    256+24*2042=49264 := by decide +kernel

end PrimeFactors.NinthPrefixResidueDecoder
