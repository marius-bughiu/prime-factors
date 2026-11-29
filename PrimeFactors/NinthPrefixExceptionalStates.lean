import PrimeFactors.NinthPrefixRecovery

/-! # The only two possible answers left before the first ninth

A state consists of the public product remainder and its raw prefix parities.
The exceptional unordered shapes are (1,9) and (3,3), up to simultaneous sign.
The population counts ordered residue pairs without making any distributional
assertion about primes. -/

namespace PrimeFactors.NinthPrefixExceptionalStates

open NinthPrefixRefinement
open private PrimeFactors.NinthPrefixRefinement.narrow from PrimeFactors.NinthPrefixRefinement
open private PrimeFactors.NinthPrefixNormalization.neg_raw PrimeFactors.NinthPrefixNormalization.neg_prod
  PrimeFactors.NinthPrefixNormalization.reflected_dvd from PrimeFactors.NinthPrefixNormalization

private theorem large (k : ℕ) : 64 ≤ width k := by
  dsimp [width]; have := Nat.two_pow_pos k; omega

private theorem coprime {k t : ℕ} (odd : Odd t) : (width k).Coprime t := by
  rw [show width k = 2^(6+k) by rw [pow_add]; rfl]
  exact ((Nat.coprime_two_right.mpr odd).pow_right _).symm

private theorem complement {m a b c : ℕ} (pos : 0<c) (small : c<m)
    (dvd : m∣a+b) (eq : a%m=c) : b%m=m-c := by
  have h : (c+b%m)%m=0 := by
    rw [←eq,←Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd dvd
  have lim := Nat.mod_lt b (by omega : 0<m)
  by_cases low : c+b%m<m
  · rw [Nat.mod_eq_of_lt low] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega : m≤c+b%m), Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Align at the smaller modulus, keeping the actual swap or negation available
to carry any positive full-width representative back to the original pair. -/
private theorem normalize {H d p q x y : ℕ} (pos : 0<H) (base : d∣H) (pc : H.Coprime p)
    (qc : H.Coprime q) (xl : 0<x) (xh : x<d) (yl : 0<y) (yh : y<d)
    (rep : Represents d p q x y) :
    ∃ u v, u%d=x ∧ v%d=y ∧ u*v≡p*q [MOD H] ∧
      (∀ j, raw H u v j=raw H p q j) ∧
      ∀ X Y, 0<X → X<H → 0<Y → Y<H → u%H=X → v%H=Y → Represents H p q X Y := by
  have swap (u v j : ℕ) : raw H v u j=raw H u v j := by
    simp only [raw,TripledDyadicPrefix.raw,Nat.mul_comm v u]; congr 1; omega
  rcases rep with (⟨a,b⟩|⟨b,a⟩)|(⟨a,b⟩|⟨b,a⟩)
  · exact ⟨p,q,a,b,.rfl,fun _=>rfl,fun _ _ _ _ _ _ l r=>Or.inl (Or.inl ⟨l,r⟩)⟩
  · exact ⟨q,p,a,b,by rw [Nat.mul_comm],swap p q,fun _ _ _ _ _ _ l r=>Or.inl (Or.inr ⟨r,l⟩)⟩
  all_goals
    let m := H*2
    have md : H∣m := dvd_mul_right ..
    obtain ⟨u,pu⟩ : ∃ u, m∣p+u := ⟨_,PrimeFactors.NinthPrefixNormalization.reflected_dvd (by dsimp [m]; omega) p⟩
    obtain ⟨v,qv⟩ : ∃ v, m∣q+v := ⟨_,PrimeFactors.NinthPrefixNormalization.reflected_dvd (by dsimp [m]; omega) q⟩
    have revertAt {t r z : ℕ} (hz : 0<z) (small : z<d) (sum : m∣t+r)
        (eq : t%d=d-z) : r%d=z := by
      have h:=complement (by omega : 0<d-z) (by omega : d-z<d) ((base.trans md).trans sum) eq
      omega
    have back {t r z : ℕ} (hz : 0<z) (small : z<H) (sum : m∣t+r) (eq : r%H=z) :
        t%H=H-z := complement hz small (by rw [Nat.add_comm]; exact md.trans sum) eq
    have prod:=(PrimeFactors.NinthPrefixNormalization.neg_prod pu qv).symm.of_dvd md
    have read (j : ℕ) := (PrimeFactors.NinthPrefixNormalization.neg_raw pos pc qc pu qv j).symm
  · exact ⟨u,v,revertAt xl xh pu a,revertAt yl yh qv b,prod,read,
      fun _ _ l h l' h' e f=>Or.inr (Or.inl ⟨back l h pu e,back l' h' qv f⟩)⟩
  · exact ⟨v,u,revertAt xl xh qv a,revertAt yl yh pu b,by simpa only [Nat.mul_comm v u] using prod,
      fun j=>(swap u v j).trans (read j),
      fun _ _ l h l' h' e f=>Or.inr (Or.inr ⟨back l' h' pu f,back l h qv e⟩)⟩

private theorem refine {k p q a b : ℕ} (po : Odd p) (qo : Odd q) (ao : Odd a) (bo : Odd b)
    (prod : p*q≡a*b [MOD width k]) (same : ∀ j∈lowMenu k, raw (width k) p q j=raw (width k) a b j)
    (pr : Represents 64 p q 1 9) (ar : Represents 64 a b 3 3) :
    Represents (width k) p q 1 9 ∧ Represents (width k) a b 3 3 := by
  have big:=large k
  have pos : 0<width k := by omega
  have dvd : 64∣width k := dvd_mul_right ..
  obtain ⟨p',q',px,qy,pc,readp,backp⟩:=normalize pos dvd (coprime po) (coprime qo)
    (by decide) (by decide) (by decide) (by decide) pr
  obtain ⟨a',b',ax,by',ac,reada,backa⟩:=normalize pos dvd (coprime ao) (coprime bo)
    (by decide) (by decide) (by decide) (by decide) ar
  obtain ⟨hp,hq,ha,hb⟩:=below_sparse k p' q' a' b' ⟨px,qy,ax,by'⟩ ((pc.trans prod).trans ac.symm)
    (fun j hj=>((readp j).trans (same j hj)).trans (reada j).symm)
  exact ⟨backp 1 9 (by decide) (by omega) (by decide) (by omega) hp hq,
    backa 3 3 (by decide) (by omega) (by decide) (by omega) ha hb⟩

/-- Even the sparse pre-endpoint menu can leave different answers together
only for these two shapes, at the full width. -/
theorem rivals {k p q a b : ℕ} (one : (p*q)%8=1) (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈lowMenu k, raw (width k) p q j=raw (width k) a b j)
    (different : oriented (p+q)≠oriented (a+b)) :
    (Represents (width k) p q 1 9 ∧ Represents (width k) a b 3 3) ∨
    (Represents (width k) a b 1 9 ∧ Represents (width k) p q 3 3) := by
  have base (t x y u v : ℕ) (h : ∀ j∈lowMenu t, raw (width t) x y j=raw (width t) u v j) :
      ∀ j∈lowMenu 0, raw 64 x y j=raw 64 u v j := by
    induction t with
    | zero => exact h
    | succ t ih => exact ih (PrimeFactors.NinthPrefixRefinement.narrow h)
  have low:=prod.of_dvd (show 64∣width k from dvd_mul_right ..)
  have one' : (a*b)%8=1 := Eq.trans (low.of_dvd (by decide : 8∣64)).symm one
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  obtain ⟨ao,bo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (a*b)%2=1 by omega))
  rcases base_sparse one low (base k p q a b same) different with h|h
  · exact .inl (refine po qo ao bo prod same h.1 h.2)
  · exact .inr (refine ao bo po qo prod.symm (fun j hj=>(same j hj).symm) h.1 h.2)



private theorem profile {k p q x y : ℕ} (one : (p*q)%8=1)
    (xo : Odd x) (yo : Odd y) (xl : 0<x) (xh : x<width k) (yl : 0<y) (yh : y<width k)
    (rep : Represents (width k) p q x y) :
    p*q≡x*y [MOD width k] ∧ ∀ j, raw (width k) p q j=raw (width k) x y j := by
  have big:=large k
  have pos : 0<width k := by omega
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  obtain ⟨u,v,ux,vy,prod,read,_⟩:=normalize pos (dvd_refl _) (coprime po) (coprime qo)
    xl xh yl yh rep
  have eu : u≡x [MOD width k] := ux.trans (Nat.mod_eq_of_lt xh).symm
  have ev : v≡y [MOD width k] := vy.trans (Nat.mod_eq_of_lt yh).symm
  have two : 2∣width k := (by decide : 2∣64).trans (dvd_mul_right ..)
  have odd {t z : ℕ} (h : t≡z [MOD width k]) (o : Odd z) : Odd t :=
    Nat.odd_iff.mpr (Eq.trans (h.of_dvd two) (Nat.odd_iff.mp o))
  refine ⟨prod.symm.trans (eu.mul ev), fun j=>?_⟩
  have red : raw (width k) u v j=raw (width k) (u%width k) (v%width k) j :=
    DyadicParityLaneCollapse.reduce_factors pos two (odd eu xo) (odd ev yo) j
  rw [ux,vy] at red
  exact (read j).symm.trans red

private theorem answer {k p q x y : ℕ} (xy : (x=1 ∧ y=9) ∨ (x=3 ∧ y=3))
    (rep : Represents (width k) p q x y) : oriented (p+q)=oriented (x+y) := by
  have big:=large k
  have dvd : 32∣width k := (by decide : 32∣64).trans (dvd_mul_right ..)
  have w:=Nat.mod_eq_zero_of_dvd dvd
  have a:=Nat.mod_mod_of_dvd p dvd
  have b:=Nat.mod_mod_of_dvd q dvd
  rcases xy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases rep with (⟨l,r⟩|⟨l,r⟩)|(⟨l,r⟩|⟨l,r⟩) <;>
    simp only [oriented] <;> split_ifs <;> omega

/-- The two orbits have product nine. Their exact proper-prefix profiles are
zero and the parity of floor(9j/W), respectively. -/
theorem profiles {k p q : ℕ} (one : (p*q)%8=1) :
    (Represents (width k) p q 1 9 → (p*q)%width k=9 ∧ oriented (p+q)=10 ∧
      ∀ j<width k, raw (width k) p q j=0) ∧
    (Represents (width k) p q 3 3 → (p*q)%width k=9 ∧ oriented (p+q)=26 ∧
      ∀ j<width k, raw (width k) p q j=j*9/width k%2) := by
  have big:=large k
  constructor
  · intro rep
    obtain ⟨prod,read⟩:=profile one (by decide) (by decide) (by decide) (by omega) (by decide) (by omega) rep
    refine ⟨Eq.trans prod (Nat.mod_eq_of_lt (by omega)),answer (Or.inl ⟨rfl,rfl⟩) rep,?_⟩
    intro j hj
    rw [read,raw,TripledDyadicPrefix.raw,Nat.one_mul,Nat.mul_one,Nat.div_eq_of_lt hj]; omega
  · intro rep
    obtain ⟨prod,read⟩:=profile one (by decide) (by decide) (by decide) (by omega) (by decide) (by omega) rep
    refine ⟨Eq.trans prod (Nat.mod_eq_of_lt (by omega)),answer (Or.inr ⟨rfl,rfl⟩) rep,?_⟩
    intro j hj
    rw [read,raw,TripledDyadicPrefix.raw]; norm_num only [Nat.reduceMul]; omega

/-- An incompatible sum survives even after reading every grid point below
one ninth, with the public product remainder fixed. -/
def NeedsFinal (k p q : ℕ) : Prop := ∃ a b, p*q≡a*b [MOD width k] ∧
  (∀ j, 9*j<width k → raw (width k) p q j=raw (width k) a b j) ∧
  oriented (p+q) ≠ oriented (a+b)

noncomputable def ten (W : ℕ) : Finset (ℕ × ℕ) :=
  {(1,9),(9,1),(W-1,W-9),(W-9,W-1)}

noncomputable def twentySix (W : ℕ) : Finset (ℕ × ℕ) :=
  {(3,3),(W-3,W-3)}

noncomputable def exceptional (W : ℕ) : Finset (ℕ × ℕ) := ten W ∪ twentySix W

theorem exceptional_eq (k : ℕ) :
    exceptional (width k)=ten (width k) ∪ twentySix (width k) := rfl

theorem mem_ten {W p q : ℕ} : (p%W,q%W)∈ten W ↔ Represents W p q 1 9 := by
  simp only [ten,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Represents,or_assoc]

theorem mem_twentySix {W p q : ℕ} : (p%W,q%W)∈twentySix W ↔ Represents W p q 3 3 := by
  simp only [twentySix,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Represents,or_self]

private theorem mem_iff {W p q : ℕ} :
    (p%W,q%W)∈exceptional W ↔ Represents W p q 1 9 ∨ Represents W p q 3 3 := by
  rw [exceptional,Finset.mem_union,mem_ten,mem_twentySix]

private theorem candidate {k p q : ℕ} (prod : (p*q)%width k=9)
    (zero : ∀ j,9*j<width k → raw (width k) p q j=0) : NeedsFinal k p q := by
  have big:=large k
  have nine : 9%width k=9 := Nat.mod_eq_of_lt (by omega)
  have literal {x y : ℕ} (xl : x<width k) (yl : y<width k) : Represents (width k) x y x y :=
    Or.inl (Or.inl ⟨Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl⟩)
  by_cases h : oriented (p+q)=10
  · have d:=(profiles (k:=k) (p:=3) (q:=3) (by decide)).2 (literal (by omega) (by omega))
    refine ⟨3,3,show (p*q)%width k=(3*3)%width k from prod.trans nine.symm,?_,?_⟩
    · intro j hj
      rw [zero j hj,d.2.2 j (by omega),Nat.div_eq_of_lt (by omega : j*9<width k)]
    · rw [h,d.2.1]; decide
  · have d:=(profiles (k:=k) (p:=1) (q:=9) (by decide)).1 (literal (by omega) (by omega))
    exact ⟨1,9,show (p*q)%width k=(1*9)%width k from prod.trans nine.symm,
      fun j hj=>(zero j hj).trans (d.2.2 j (by omega)).symm, by rwa [d.2.1]⟩

/-- Exactly six ordered residue pairs remain ambiguous. Every other pair is
already determined by the sparse menu, by the stronger rival classification. -/
theorem needs_final_iff {k p q : ℕ} (one : (p*q)%8=1) :
    NeedsFinal k p q ↔ (p%width k,q%width k)∈exceptional (width k) := by
  rw [mem_iff]
  constructor
  · rintro ⟨a,b,prod,same,diff⟩
    rcases rivals one prod (fun j hj=>same j (low_bound k hj)) diff with h|h
    · exact .inl h.1
    · exact .inr h.2
  · rintro (h|h)
    · obtain ⟨prod,_,read⟩:=(profiles one).1 h
      exact candidate prod (fun j hj=>read j (by omega))
    · obtain ⟨prod,_,read⟩:=(profiles one).2 h
      apply candidate prod
      intro j hj
      rw [read j (by omega),Nat.div_eq_of_lt (by omega : j*9<width k)]

/-- Exactly one public transcript needs the final reading. -/
theorem unique_transcript {k p q : ℕ} (one : (p*q)%8=1) :
    NeedsFinal k p q ↔ (p*q)%width k=9 ∧ ∀ j,9*j<width k → raw (width k) p q j=0 := by
  refine ⟨?_,fun ⟨prod,zero⟩=>candidate prod zero⟩
  intro h
  rcases mem_iff.mp ((needs_final_iff one).mp h) with r|r
  · obtain ⟨prod,_,read⟩:=(profiles one).1 r
    exact ⟨prod,fun j hj=>read j (by omega)⟩
  · obtain ⟨prod,_,read⟩:=(profiles one).2 r
    refine ⟨prod,fun j hj=>?_⟩
    rw [read j (by omega),Nat.div_eq_of_lt (by omega : j*9<width k)]

theorem split_counts (k : ℕ) :
    (ten (width k)).card=4 ∧ (twentySix (width k)).card=2 ∧
    Disjoint (ten (width k)) (twentySix (width k)) := by
  have big:=large k
  refine ⟨?_,?_,Finset.disjoint_left.mpr ?_⟩
  · simp (disch := (simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]; omega)) only
      [ten,Finset.card_insert_of_not_mem,Finset.card_singleton]
  · simp (disch := (simp only [Finset.mem_singleton,Prod.mk.injEq]; omega)) only
      [twentySix,Finset.card_insert_of_not_mem,Finset.card_singleton]
  · intro z left right
    simp only [ten,Finset.mem_insert,Finset.mem_singleton] at left
    simp only [twentySix,Finset.mem_insert,Finset.mem_singleton] at right
    rcases left with rfl|rfl|rfl|rfl <;> simp only [Prod.mk.injEq] at right <;> omega

theorem exceptional_card (k : ℕ) : (exceptional (width k)).card=6 := by
  obtain ⟨l,r,dis⟩:=split_counts k
  rw [exceptional,Finset.card_union_of_disjoint dis,l,r]

theorem final_reading {k p q : ℕ} (one : (p*q)%8=1) :
    (Represents (width k) p q 1 9 → raw (width k) p q (width k/9+1)=0) ∧
    (Represents (width k) p q 3 3 → raw (width k) p q (width k/9+1)=1) := by
  have big:=large k
  have proper : width k/9+1<width k := by omega
  refine ⟨fun h=>((profiles one).1 h).2.2 _ proper,fun h=>?_⟩
  rw [((profiles one).2 h).2.2 _ proper,Nat.div_eq_of_lt_le
    (by omega : 1*width k ≤ (width k/9+1)*9) (by omega : (width k/9+1)*9 < (1+1)*width k)]

private def eligiblePair (z : ℕ × ℕ) : ℕ × ℕ :=
  let p:=2*z.1+1
  (p,p%8+8*z.2)

/-- All ordered residue pairs with product one modulo eight. -/
noncomputable def eligible (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (width k/2)).product (Finset.range (width k/8))).image eligiblePair

private theorem same_low {p q : ℕ} (one : (p*q)%8=1) : p%8=q%8 := by
  have table : ∀ a b : Fin 8, a.val*b.val%8=1 → a=b := by decide +kernel
  have h:=table ⟨_,Nat.mod_lt p (by decide)⟩ ⟨_,Nat.mod_lt q (by decide)⟩
    ((Nat.mul_mod ..).symm.trans one)
  exact congrArg Fin.val h

theorem mem_eligible {k p q : ℕ} : (p,q)∈eligible k ↔ p<width k ∧ q<width k ∧ (p*q)%8=1 := by
  have w8 : width k%8=0 := Nat.mod_eq_zero_of_dvd ((by decide : 8∣64).trans (dvd_mul_right ..))
  constructor
  · rintro mem
    obtain ⟨⟨i,v⟩,bounds,h⟩:=Finset.mem_image.mp mem
    obtain ⟨ip,vq⟩:=Finset.mem_product.mp bounds
    simp only [Finset.mem_range] at ip vq
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj h
    have table : ∀ x : Fin 8, x.val%2=1 → x.val*x.val%8=1 := by decide +kernel
    have low:=table ⟨(2*i+1)%8,Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.mul_mod]
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_mod] using low
  · rintro ⟨hp,hq,one⟩
    have po:=Nat.odd_iff.mp (Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))).1
    have same:=same_low one
    exact Finset.mem_image.mpr ⟨(p/2,q/8),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩,
      Prod.ext (by dsimp [eligiblePair]; omega) (by dsimp [eligiblePair]; omega)⟩

theorem eligible_card (k : ℕ) : (eligible k).card=(width k/2)*(width k/8) := by
  have inj : Function.Injective eligiblePair := by
    rintro ⟨i,v⟩ ⟨j,w⟩ h
    obtain ⟨l,r⟩:=Prod.mk.inj h
    dsimp only [eligiblePair] at l r
    have : i=j := by omega
    subst j; congr 1; omega
  rw [eligible,Finset.card_image_of_injective _ inj,Finset.product_eq_sprod,Finset.card_product,Finset.card_range,Finset.card_range]

local instance width_ne (k : ℕ) : NeZero (width k) := ⟨by have:=large k; omega⟩

private noncomputable def ninePair (k : ℕ) (u : (ZMod (width k))ˣ) : ℕ × ℕ :=
  ((u : ZMod (width k)).val,((9 : ZMod (width k))*(↑u⁻¹ : ZMod (width k))).val)

/-- Ordered residue pairs having the exceptional public product. -/
noncomputable def productNine (k : ℕ) : Finset (ℕ × ℕ) := Finset.univ.image (ninePair k)

theorem mem_productNine {k p q : ℕ} :
    (p,q)∈productNine k ↔ p<width k ∧ q<width k ∧ (p*q)%width k=9 := by
  have pos:=large k
  constructor
  · intro h
    obtain ⟨u,_,eq⟩:=Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj eq
    refine ⟨ZMod.val_lt _,ZMod.val_lt _,?_⟩
    have mul : (u : ZMod (width k))*(9*↑u⁻¹)=9 := by rw [mul_left_comm]; simp
    have result:=congrArg ZMod.val mul
    simpa only [ZMod.val_mul,ZMod.val_ofNat_of_lt (by omega : 9<width k)] using result
  · rintro ⟨hp,hq,prod⟩
    have eq : p*q≡9 [MOD width k] := prod.trans (Nat.mod_eq_of_lt (by omega)).symm
    have one : (p*q)%8=1 := eq.of_dvd ((by decide : 8∣64).trans (dvd_mul_right ..))
    have po:=(Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))).1
    have co : p.Coprime (width k) := (coprime po).symm
    obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime p (width k)).mpr co
    have mul : (u : ZMod (width k)) * (q : ZMod (width k))=9 := by
      rw [hu,←Nat.cast_mul]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr eq
    have second : (9 : ZMod (width k))* ↑u⁻¹ = q := by
      rw [←mul,mul_comm (u : ZMod (width k)),mul_assoc,Units.mul_inv, mul_one]
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _, Prod.ext
      (by simp [ninePair,hu,ZMod.val_natCast,Nat.mod_eq_of_lt hp]) (by simp [ninePair,second,ZMod.val_natCast,Nat.mod_eq_of_lt hq])⟩

theorem productNine_card (k : ℕ) : (productNine k).card=width k/2 := by
  have inj : Function.Injective (ninePair k) := by
    intro u v h
    exact Units.ext (ZMod.val_injective _ (congrArg Prod.fst h))
  rw [productNine,Finset.card_image_of_injective _ inj,Finset.card_univ,ZMod.card_units_eq_totient]
  rw [show width k=2^((5+k)+1) by rw [show 5+k+1=6+k by omega,pow_add]; rfl,
    Nat.totient_prime_pow_succ Nat.prime_two,pow_succ]; omega

private theorem exceptional_subset (k : ℕ) : exceptional (width k) ⊆ eligible k := by
  rintro ⟨p,q⟩ hz
  have big:=large k
  have even : width k%8=0 := Nat.mod_eq_zero_of_dvd ((by decide : 8∣64).trans (dvd_mul_right ..))
  have r1 : (width k-1)%8=7 := by omega
  have r9 : (width k-9)%8=7 := by omega
  have r3 : (width k-3)%8=5 := by omega
  simp only [exceptional,ten,twentySix,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hz
  apply mem_eligible.mpr
  rcases hz with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    refine ⟨by omega,by omega,?_⟩ <;> rw [Nat.mul_mod] <;> simp [r1,r9,r3]

open scoped Classical in
/-- Selecting the ambiguous rows from the entire eligible population returns
the same six rows as selecting them from the one public product population. -/
theorem ambiguous_populations (k : ℕ) :
    (eligible k).filter (fun z=>NeedsFinal k z.1 z.2) = exceptional (width k) ∧
    (productNine k).filter (fun z=>NeedsFinal k z.1 z.2) = exceptional (width k) := by
  classical
  have members {p q : ℕ} (h : (p,q)∈eligible k) : NeedsFinal k p q ↔ (p,q)∈exceptional (width k) := by
    obtain ⟨lp,lq,one⟩:=mem_eligible.mp h
    simpa only [Nat.mod_eq_of_lt lp,Nat.mod_eq_of_lt lq] using needs_final_iff (k:=k) one
  constructor
  · ext ⟨p,q⟩
    rw [Finset.mem_filter]
    exact ⟨fun ⟨he,hn⟩=>(members he).mp hn,fun h=>⟨exceptional_subset k h,(members (exceptional_subset k h)).mpr h⟩⟩
  · ext ⟨p,q⟩
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨he,hn⟩
      obtain ⟨lp,lq,prod⟩:=mem_productNine.mp he
      have small := large k
      have eq : p*q≡9 [MOD width k] := prod.trans (Nat.mod_eq_of_lt (by omega)).symm
      have one : (p*q)%8=1 := eq.of_dvd ((by decide : 8∣64).trans (dvd_mul_right ..))
      exact (members (mem_eligible.mpr ⟨lp,lq,one⟩)).mp hn
    · intro h
      have eligibleH:=exceptional_subset k h
      obtain ⟨lp,lq,one⟩:=mem_eligible.mp eligibleH
      have need:=(members eligibleH).mpr h
      exact ⟨mem_productNine.mpr ⟨lp,lq,((unique_transcript one).mp need).1⟩,need⟩

end PrimeFactors.NinthPrefixExceptionalStates
