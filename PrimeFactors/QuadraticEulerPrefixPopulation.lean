import PrimeFactors.FixedWidthSquareDecisionWheel
import PrimeFactors.FirstSumMenuPopulation

/-! # Identical local quadratic characters on a fixed list of primes

Match the two factors' sign vectors. Each queried prime then sees the
product as a square. The many matches come from prime counts in a single
progression and Cauchy–Schwarz, irrespective of independence between tests.
-/

namespace PrimeFactors.QuadraticEulerPrefixPopulation

open Finset WideResiduePrimeSupply
open private PrimeFactors.FirstSumMenuPopulation.collision_count from PrimeFactors.FirstSumMenuPopulation
open private PrimeFactors.FixedWidthSquareDecisionWheel.wheel_window from PrimeFactors.FixedWidthSquareDecisionWheel
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

set_option exponentiation.threshold 4096

private noncomputable def ordered {α : Type*} [DecidableEq α] (A : Finset ℕ) (f : ℕ→α) :=
  (A ×ˢ A).filter fun z => z.1<z.2 ∧ f z.1=f z.2

private noncomputable def products {α : Type*} [DecidableEq α] (A : Finset ℕ) (f : ℕ→α) :=
  (ordered A f).image fun z => z.1*z.2

private theorem products_card {α : Type*} [DecidableEq α] (A : Finset ℕ) (f : ℕ→α)
    (prime : ∀ p∈A,p.Prime) : (products A f).card=(ordered A f).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ hp ⟨u,v⟩ hu eq
  obtain ⟨pq,ord,_⟩ := mem_filter.mp hp
  obtain ⟨uv,ord',_⟩ := mem_filter.mp hu
  obtain ⟨pp,qp⟩ := mem_product.mp pq
  obtain ⟨up,vp⟩ := mem_product.mp uv
  obtain ⟨h,g⟩ := ordered_semiprime_pair_unique (prime u up) (prime v vp) ord'.le ord.le
    (prime p pp).one_lt eq
  exact Prod.ext h g

/-- If at least twice as many primes as possible readings are available,
counting every collision yields a quadratic lower bound on distinct products. -/
private theorem many {α : Type*} [Fintype α] [DecidableEq α] (A : Finset ℕ) (f : ℕ→α)
    (prime : ∀ p∈A,p.Prime) (room : 2*Fintype.card α≤A.card) :
    A.card^2 ≤ 4*Fintype.card α*(products A f).card := by
  classical
  let key (n : ℕ) := ((Fintype.equivFin α) (f n)).val
  let S := (A ×ˢ A).filter fun z => key z.1=key z.2
  have raw := PrimeFactors.FirstSumMenuPopulation.collision_count A key (Fintype.card α)
    (fun p _ => ((Fintype.equivFin α) (f p)).isLt)
  have sub : S ⊆ (ordered A f ∪ (ordered A f).image Prod.swap) ∪ A.diag := by
    rintro ⟨p,q⟩ h
    obtain ⟨pq,e⟩ := mem_filter.mp h
    obtain ⟨pm,qm⟩ := mem_product.mp pq
    have same : f p=f q := (Fintype.equivFin α).injective (Fin.ext e)
    rcases lt_trichotomy p q with lt|equal|gt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨pq,lt,same⟩))
    · exact mem_union_right _ (mem_diag.mpr ⟨pm,equal⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨qm,pm⟩,gt,same.symm⟩,rfl⟩))
  have cap := (card_le_card sub).trans (card_union_le ..)
  have twice := card_union_le (ordered A f) ((ordered A f).image Prod.swap)
  have flipped : ((ordered A f).image Prod.swap).card≤(ordered A f).card := card_image_le
  rw [diag_card] at cap
  have size : S.card≤2*(ordered A f).card+A.card := by omega
  have inequality := raw.trans (Nat.mul_le_mul_left _ size)
  rw [products_card A f prime]
  nlinarith only [inequality,Nat.mul_le_mul_right A.card room]

private abbrev X : ℕ := 2^1020

/-- A common prime-ending class is represented by a square root of one
modulo 9240. All four lifts are one modulo 1155. -/
private def lane (a : ℕ) := if a=1 then 1 else if a=3 then 6931 else if a=5 then 4621 else 2311

private theorem lane_data {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    lane a<9240 ∧ (lane a).Coprime 9240 ∧ lane a%8=a ∧ (lane a*lane a)%9240=1 := by
  rcases ha with rfl|rfl|rfl|rfl <;> decide +kernel

private noncomputable def available (L : Finset ℕ) (a : ℕ) := inBand 9240 (lane a) (12*X) X \ L

private def signs (L : Finset ℕ) (p : ℕ) (l : L) : Bool := decide (jacobiSym p l.val=1)

/-- Distinct products of matching prime pairs in a prescribed prime class. -/
noncomputable def matchingProducts (L : Finset ℕ) (a : ℕ) := products (available L a) (signs L)

private theorem available_size (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (menu : L.card≤995) : 2^998<(available L a).card := by
  obtain ⟨small,unit,_,_⟩ := lane_data ha
  have pop := PrimeFactors.FixedWidthSquareDecisionWheel.wheel_window (A:=12*X)
    bm small unit (by decide +kernel) (by decide +kernel)
  have comp := card_le_card (show inBand 9240 (lane a) (12*X) X ⊆ available L a ∪ L from by
    intro p hp; by_cases h : p∈L
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))
  have ub := comp.trans (card_union_le ..)
  change 2^999<(inBand 9240 (lane a) (12*X) X).card at pop
  omega

/-- For t fixed primes, at least 2^(1994−t) distinct 2048-bit products
in each of the four classes give the common all-positive sign reading. -/
theorem fixed_list_count (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (menu : L.card≤995) :
    2^(1994-L.card)<(matchingProducts L a).card := by
  classical
  have pop := available_size bm ha menu
  have bits : Fintype.card (L→Bool)=2^L.card := by simp
  have cap : 2^L.card≤2^995 := Nat.pow_le_pow_right (by decide) menu
  have room : 2*Fintype.card (L→Bool)≤(available L a).card := by rw [bits]; omega
  have prime : ∀ p∈available L a,p.Prime := fun p hp => (mem_band.mp (mem_sdiff.mp hp).1).1
  have bound := many (available L a) (signs L) prime room
  rw [bits] at bound
  have strict := Nat.pow_lt_pow_left pop (by decide : 2≠0)
  have id : 4*2^L.card*2^(1994-L.card)=(2^998)^2 := by
    rw [Nat.mul_assoc,←pow_add,show L.card+(1994-L.card)=1994 by omega]
    decide +kernel
  change 2^(1994-L.card)<(products (available L a) (signs L)).card
  by_contra! tooSmall
  exact (not_le.mpr strict) (bound.trans ((Nat.mul_le_mul_left _ tooSmall).trans_eq id))

/-- The actual roots at the queried primes, the shared product residue and
both supplementary-square decisions for each counted product. -/
theorem readings {L : Finset ℕ} (tests : ∀ l∈L,l.Prime) {a N : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (member : N∈matchingProducts L a) :
    N%9240=1 ∧ (2^2047≤N ∧ N<2^2048) ∧
    (∃ p q : ℕ, 2^1023≤p ∧ p<q ∧ q<2^1024 ∧ p.Prime ∧ q.Prime ∧
      12*q<13*p ∧ p%8=a ∧ q%8=a ∧ N=p*q) ∧
    (IsSquare (2:ZMod N) ↔ a=1 ∨ a=7) ∧
    ∀ l∈L, jacobiSym N l=1 ∧ ∀ d : ℤ, jacobiSym (d*N) l=jacobiSym d l := by
  classical
  obtain ⟨⟨p,q⟩,pairs,rfl⟩ := mem_image.mp member
  obtain ⟨pq,lt,e⟩ := mem_filter.mp pairs
  obtain ⟨pm,qm⟩ := mem_product.mp pq
  obtain ⟨pIn,pout⟩ := mem_sdiff.mp pm
  obtain ⟨qIn,qout⟩ := mem_sdiff.mp qm
  obtain ⟨pp,pRes,pLo,pHi⟩ := mem_band.mp pIn
  obtain ⟨qp,qRes,qLo,qHi⟩ := mem_band.mp qIn
  obtain ⟨_,_,mod8,unit⟩ := lane_data ha
  have pr : p≡lane a [MOD 9240] := (Nat.mod_modEq p _).symm.trans (pRes ▸ Nat.ModEq.refl _)
  have qr : q≡lane a [MOD 9240] := (Nat.mod_modEq q _).symm.trans (qRes ▸ Nat.ModEq.refl _)
  have p8 : p%8=a := (show p%8=lane a%8 from pr.of_dvd (by decide)).trans mod8
  have q8 : q%8=a := (show q%8=lane a%8 from qr.of_dvd (by decide)).trans mod8
  have pos : 2^1023≤p := (by decide +kernel : 2^1023≤12*X).trans pLo.le
  have cap : q<2^1024 := qHi.trans_lt (by decide +kernel)
  have low : 2^2047≤p*q := (by decide +kernel : 2^2047≤12*X*(12*X)).trans (Nat.mul_le_mul pLo.le qLo.le)
  have high : p*q<2^2048 := (Nat.mul_le_mul pHi qHi).trans_lt (by decide +kernel)
  have factorGap : 12*q<13*p := by
    have u := Nat.mul_le_mul_left 12 qHi
    have v := Nat.mul_lt_mul_of_pos_left pLo (by decide : 0<13)
    omega
  have pc : p≠2 := by omega
  have qc : q≠2 := by omega
  refine ⟨(show (p*q)%9240=(lane a*lane a)%9240 from pr.mul qr).trans unit,⟨low,high⟩,
    ⟨p,q,pos,lt,cap,pp,qp,factorGap,p8,q8,rfl⟩,?_,?_⟩
  · rw [PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp lt.ne pc qc,p8,q8,and_self]
  · intro l lm
    have lp := tests l lm
    have cop (r : ℕ) (rp : r.Prime) (out : r∉L) : (r:ℤ).gcd l=1 := by
      have h : r.Coprime l := (Nat.coprime_primes rp lp).mpr (fun same => out (same ▸ lm))
      simpa [Int.gcd_eq_natAbs] using h.gcd_eq_one
    have pSign := jacobiSym.eq_one_or_neg_one (cop p pp pout)
    have qSign := jacobiSym.eq_one_or_neg_one (cop q qp qout)
    have testEq := congrFun e (⟨l,lm⟩:L)
    change decide (jacobiSym p l=1)=decide (jacobiSym q l=1) at testEq
    have positive : jacobiSym (p*q:ℕ) l=1 := by
      rw [Nat.cast_mul,jacobiSym.mul_left]
      rcases pSign with h|h <;> rcases qSign with g|g <;> simp [h,g] at testEq ⊢
    exact ⟨positive,fun d => by rw [jacobiSym.mul_left,positive,mul_one]⟩


/-- A deterministic sampling rule sees its preceding answers, newest first.
The query specifies an integer twist and a prime at which to read it. -/
def transcript (query : List ℤ → ℤ × ℕ) (observe : ℤ → ℕ → ℤ) : ℕ → List ℤ
  | 0 => []
  | j+1 =>
    let h := transcript query observe j
    observe (query h).1 (query h).2 :: h

/-- The baseline transcript uses the character values of the twists themselves. -/
noncomputable def baselineMenu (query : List ℤ → ℤ × ℕ) (t : ℕ) : Finset ℕ :=
  (range t).image fun j => (query (transcript query jacobiSym j)).2

/-- Adaptive selection based on these answers follows exactly the baseline path.
The same counted families work for all steps along that path. -/
theorem adaptive_readings (bm : PrimeResidueRealization.BMOR) (query : List ℤ → ℤ × ℕ)
    (primes : ∀ h, (query h).2.Prime) {a t : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7)
    (budget : t≤995) :
    let L := baselineMenu query t
    2^(1994-t)<(matchingProducts L a).card ∧
      ∀ N∈matchingProducts L a, ∀ j≤t,
        transcript query (fun d l => jacobiSym (d*N) l) j = transcript query jacobiSym j := by
  dsimp only
  let L := baselineMenu query t
  have cap : L.card≤t := (card_image_le : L.card≤(range t).card).trans_eq (card_range t)
  have sites : ∀ l∈L, Nat.Prime l := by
    intro l hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hl
    exact primes _
  refine ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left cap 1994))
    (fixed_list_count bm ha (cap.trans budget)),?_⟩
  intro N member j hj
  have reads := (readings sites ha member).2.2.2.2
  induction j with
  | zero => rfl
  | succ j ih =>
    have mem : (query (transcript query jacobiSym j)).2 ∈ L :=
      mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    simp only [transcript,ih (Nat.le_of_succ_le hj)]
    rw [(reads _ mem).2]

/-- A pair of 29-bit products exposes identical Euler factors at three sites.
The prime factorizations also give opposite supplementary square answers. -/
theorem three_site_examples :
    16417*16993=278974081 ∧ 21803*22067=481126801 ∧
    278974081%9240=1 ∧ 481126801%9240=1 ∧
    (∀ l∈([13,17,19] : List ℕ), jacobiSym 278974081 l=1 ∧ jacobiSym 481126801 l=1) ∧
    IsSquare (2:ZMod 278974081) ∧ ¬IsSquare (2:ZMod 481126801) := by
  have yes := PrimeFactors.DyadicSquareDecisionReadout.two_product (p:=16417) (q:=16993)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  have no := PrimeFactors.DyadicSquareDecisionReadout.two_product (p:=21803) (q:=22067)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  norm_num at yes no
  refine ⟨rfl,rfl,rfl,rfl,?_,yes,no⟩
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl <;> norm_num

end PrimeFactors.QuadraticEulerPrefixPopulation
