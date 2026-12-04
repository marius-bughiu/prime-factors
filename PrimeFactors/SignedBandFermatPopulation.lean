import PrimeFactors.SignedMaskRunCount
import PrimeFactors.DyadicPairSumWeight
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.PrimeGridWindowPopulation

/-! # Complementary signed squares at the true Fermat midpoint and gap

There is no bound on how a mask is chosen. We count the full-width inputs
on which the canonical word can partition into the positive midpoint square
and the negative half-gap square. -/
namespace PrimeFactors.SignedBandFermatPopulation
open Finset SignedBinaryWeight SignedMaskEncoding MixedPrefixSample
open private PrimeFactors.SignedMaskEncoding.lower_sum PrimeFactors.SignedMaskEncoding.trit
  PrimeFactors.SignedMaskEncoding.signedTrit PrimeFactors.SignedMaskEncoding.split_value
  PrimeFactors.SignedMaskEncoding.trit_present from PrimeFactors.SignedMaskEncoding
open private PrimeFactors.SignedMaskRunCount.apart_members from PrimeFactors.SignedMaskRunCount
open private PrimeFactors.DyadicPairSumWeight.gap_roots from PrimeFactors.DyadicPairSumWeight
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

private abbrev M : ℕ := 2^1024
private abbrev J : ℕ := 328
private noncomputable abbrev digit (n i : ℕ) := PrimeFactors.SignedMaskEncoding.trit (target n) i
private noncomputable def partialDigit (n i : ℕ) : ℤ :=
  PrimeFactors.SignedMaskEncoding.signedTrit (digit n i)*2^i
private noncomputable def prefixSum (n : ℕ) (f : ℕ→Bool) (k : ℕ) : ℤ :=
  ∑ i∈range k, if f i then partialDigit n i else 0

private theorem residue (f : ℕ→Bool) (n : ℕ) :
    (selected f n : ZMod M)=(prefixSum n f 1024 : ℤ) := by
  have split := PrimeFactors.SignedMaskEncoding.split_value f (target n)
  have low : value ((target n).filter fun x => decide (x.1∈lowPositions f))=prefixSum n f 1024 := by
    rw [←PrimeFactors.SignedMaskEncoding.lower_sum _ _ (target_distinct n)]
    simp only [lowPositions,Finset.sum_filter,prefixSum,partialDigit,Bool.decide_eq_true]
  rw [selected,split,low,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  have zero : (2:ZMod M)^1024=0 := by
    rw [←Nat.cast_ofNat (R:=ZMod M) (n:=2),←Nat.cast_pow,ZMod.natCast_zmod_eq_zero_iff_dvd]
  rw [zero,zero_mul,add_zero]

private noncomputable def choices (k : ℕ) : Finset (ℤ×ℤ) :=
  {((2:ℤ)^k,0),(-(2:ℤ)^k,0),(0,(2:ℤ)^k),(0,-(2:ℤ)^k)}

private noncomputable def pools : ℕ→Finset (ℤ×ℤ) × Finset (ℤ×ℤ)
  | 0 => ({(0,0)},{(0,0)})
  | k+1 => let s := pools k
           (s.1 ∪ (s.2 ×ˢ choices k).image (fun z => z.1+z.2),s.1)

private def counts : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | k+1 => let s := counts k
           (s.1+4*s.2,s.1)

private theorem choices_size (k : ℕ) : (choices k).card≤4 := by
  unfold choices
  exact (card_insert_le ..).trans ((Nat.add_le_add_right (card_insert_le ..) 1).trans
    ((Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le ..) 1) 1).trans_eq (by simp)))

private theorem pools_size (k : ℕ) :
    (pools k).1.card≤(counts k).1 ∧ (pools k).2.card≤(counts k).2 := by
  induction k with
  | zero => simp [pools,counts]
  | succ k ih =>
    refine ⟨(card_union_le ..).trans (Nat.add_le_add ih.1 (card_image_le.trans ?_)),ih.1⟩
    rw [card_product,Nat.mul_comm 4]
    exact Nat.mul_le_mul ih.2 (choices_size _)

private noncomputable def pair (n : ℕ) (f : ℕ→Bool) (k : ℕ) : ℤ×ℤ :=
  (prefixSum n f k,-prefixSum n (fun i=> !f i) k)

private theorem next (n : ℕ) (f : ℕ→Bool) (k : ℕ) : pair n f (k+1)=pair n f k+
    (if f k then (partialDigit n k,0) else (0,-partialDigit n k)) := by
  cases h : f k <;> ext <;> simp [pair,prefixSum,sum_range_succ,h]
  ring

private theorem empty_digit {n k : ℕ} (h : digit n k=0) : partialDigit n k=0 := by
  simp [partialDigit,h,PrimeFactors.SignedMaskEncoding.signedTrit]

private theorem pair_in (n : ℕ) (f : ℕ→Bool) (k : ℕ) :
    pair n f k∈(pools k).1 ∧ (digit n k≠0 → pair n f k∈(pools k).2) := by
  induction k with
  | zero => simp [pair,prefixSum,pools]
  | succ k ih =>
    have zeroStep (zero : digit n k=0) : pair n f (k+1)=pair n f k := by
      rw [next,empty_digit zero]; cases f k <;> simp
    constructor
    · by_cases zero : digit n k=0
      · rw [zeroStep zero]
        exact mem_union_left _ ih.1
      · rw [next]
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨(_, _),mem_product.mpr ⟨ih.2 zero,?_⟩,rfl⟩
        change (if f k then (partialDigit n k,0) else (0,-partialDigit n k))∈choices k
        rcases (show digit n k=1 ∨ digit n k=2 by omega) with val|val <;>
          cases h : f k <;> simp [choices,partialDigit,PrimeFactors.SignedMaskEncoding.signedTrit,val]
    · intro live
      by_cases zero : digit n k=0
      · rw [zeroStep zero]
        exact ih.1
      · obtain ⟨x,hx,ex⟩ := PrimeFactors.SignedMaskEncoding.trit_present _ zero
        obtain ⟨y,hy,ey⟩ := PrimeFactors.SignedMaskEncoding.trit_present _ live
        exact False.elim (PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 hx hy (by omega))

private noncomputable def rootSet (d : ZMod M) : Finset ℕ :=
  (univ.filter (fun x : ZMod M => x^2=d)).image ZMod.val

private theorem root_size (d : ZMod M) : (rootSet d).card≤DyadicSumPeak.roots 1024 d := by
  apply card_image_le.trans_eq
  simp only [DyadicSumPeak.roots,Nat.card_eq_fintype_card,Fintype.card_subtype]

private theorem root_member {x : ℕ} {d : ZMod M} (small : x<M) (sq : (x:ZMod M)^2=d) :
    x∈rootSet d := mem_image.mpr ⟨(x:ZMod M),mem_filter.mpr ⟨mem_univ _,sq⟩,
      (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt small)⟩

private theorem root_eq {x : ℕ} {d : ZMod M} (h : x∈rootSet d) : (x:ZMod M)^2=d := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  rw [ZMod.natCast_zmod_val]
  exact (mem_filter.mp hu).2

private theorem odd_cost {x : ℕ} (odd : Odd x) : DyadicSumPeak.roots 1024 ((x:ZMod M)^2)=4 := by
  simpa only [pow_zero,one_mul,show ¬1024≤2*(0+1) by decide,if_false] using
    PrimeFactors.DyadicPairSumWeight.gap_roots 1024 0 x odd

private theorem small_cost {x : ℕ} (ordinary : ¬2^J∣x) :
    DyadicSumPeak.roots 1024 ((x:ZMod M)^2)≤2^(J+1) := by
  have nz : x≠0 := by intro h; exact ordinary (h ▸ dvd_zero _)
  obtain ⟨t,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have short : t<J := by
    by_contra! h
    exact ordinary (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _)
  change t<328 at short
  rw [PrimeFactors.DyadicPairSumWeight.gap_roots _ _ _ odd,if_neg (by omega)]
  exact Nat.pow_le_pow_right (by decide) (show t+2≤328+1 by omega)

private noncomputable def ordinary (c : ℤ×ℤ) := (rootSet (c.1:ZMod M) ×ˢ rootSet (c.2:ZMod M)).filter
  (fun z => (Odd z.1 ∨ Odd z.2) ∧ ¬2^J∣z.1 ∧ ¬2^J∣z.2)

attribute [local irreducible] rootSet Finset.univ

private theorem ordinary_size (c : ℤ×ℤ) : (ordinary c).card≤4*2^(J+1) := by
  rcases (ordinary c).eq_empty_or_nonempty with empty|⟨z,mem⟩
  · simp [empty]
  · rw [ordinary,mem_filter,mem_product] at mem
    obtain ⟨⟨ma,mb⟩,parity,left,right⟩ := mem
    have cap := (card_le_card (filter_subset _ _ : ordinary c⊆_)).trans_eq (card_product ..)
    have full : (ordinary c).card≤DyadicSumPeak.roots 1024 (c.1:ZMod M)*DyadicSumPeak.roots 1024 (c.2:ZMod M) :=
      cap.trans (Nat.mul_le_mul (root_size _) (root_size _))
    rw [←root_eq ma,←root_eq mb] at full
    rcases parity with a|b
    · rw [odd_cost a] at full
      exact full.trans (Nat.mul_le_mul_left _ (small_cost right))
    · rw [odd_cost b,Nat.mul_comm] at full
      exact full.trans (Nat.mul_le_mul_left _ (small_cost left))

private noncomputable def multiples := (range (2^(1024-J))).image fun i : ℕ => 2^J*i
private noncomputable def exceptional := (multiples ×ˢ range M) ∪ (range M ×ˢ multiples)

attribute [local irreducible] Finset.range

private theorem multiple {x : ℕ} (small : x<M) (dvd : 2^J∣x) : x∈multiples := by
  obtain ⟨y,rfl⟩ := dvd
  exact mem_image.mpr ⟨y,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (by
    simpa only [←pow_add] using (show 2^J*y<2^J*2^(1024-J) from small) )),rfl⟩

private theorem exceptional_size : exceptional.card≤2*(2^(1024-J)*M) := by
  have m : multiples.card≤2^(1024-J) := card_image_le.trans_eq (card_range _)
  have size := card_union_le (multiples ×ˢ range M) (range M ×ˢ multiples)
  rw [card_product,card_product,card_range,Nat.mul_comm M] at size
  exact size.trans ((Nat.add_le_add (Nat.mul_le_mul_right _ m) (Nat.mul_le_mul_right _ m)).trans_eq
    (by ring))

attribute [local irreducible] eligible MixedPrefixSample.ordered MixedPrefixSample.primes

private def coords (z : ℕ×ℕ) : ℕ×ℕ := ((z.1+z.2)/2,(z.2-z.1)/2)

private theorem coords_spec {z : ℕ×ℕ} (mem : z∈eligible) :
    (coords z).1<M ∧ (coords z).2<M ∧ (Odd (coords z).1 ∨ Odd (coords z).2) ∧
    (coords z).1-(coords z).2=z.1 ∧ (coords z).1+(coords z).2=z.2 := by
  obtain ⟨pp,pq,lt,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) mem
  have big : 2<X := by decide +kernel
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have qo := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
  have endp : z.2<M := hi
  simp only [coords,Nat.odd_iff]; omega

/-- Either mask may be named first: the witness here names the mask having
the positive midpoint square. There is no restriction on its support. -/
def Partition (p q : ℕ) : Prop := ∃ f : ℕ→Bool,
  selected f (p*q)=(((p+q)/2:ℕ):ℤ)^2 ∧ selected (fun i=> !f i) (p*q) = -(((q-p)/2:ℕ):ℤ)^2

noncomputable def hits := eligible.filter fun z => Partition z.1 z.2

private noncomputable def menu := (pools 1024).1.biUnion ordinary

attribute [local irreducible] pools menu ordinary hits

private theorem in_menu {z : ℕ×ℕ} (mem : z∈hits) : coords z ∈ menu ∪ exceptional := by
  rw [hits,mem_filter] at mem
  obtain ⟨ok,⟨f,high,low⟩⟩ := mem
  obtain ⟨sa,sb,odd,_,_⟩ := coords_spec ok
  by_cases a : 2^J∣(coords z).1
  · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨multiple sa a,mem_range.mpr sb⟩))
  by_cases b : 2^J∣(coords z).2
  · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨mem_range.mpr sa,multiple sb b⟩))
  apply mem_union_left
  rw [menu,mem_biUnion]
  let n := z.1*z.2
  refine ⟨pair n f 1024,(pair_in n f 1024).1,?_⟩
  rw [ordinary,mem_filter,mem_product]
  refine ⟨⟨root_member sa ?_,root_member sb ?_⟩,odd,a,b⟩
  · have eq := residue f n
    change (↑(selected f (z.1*z.2)):ZMod M)=_ at eq
    rw [high,Int.cast_pow,Int.cast_natCast] at eq
    exact eq
  · have eq := residue (fun i=> !f i) n
    change (↑(selected _ (z.1*z.2)):ZMod M)=_ at eq
    rw [low,Int.cast_neg,Int.cast_pow,Int.cast_natCast] at eq
    change _=((-prefixSum n (fun i=> !f i) 1024:ℤ):ZMod M)
    push_cast
    exact neg_eq_iff_eq_neg.mp eq

/-- Fewer than one in 2^299 eligible ordered prime pairs admits *any*
complementary signed-word partition into the two prescribed squares. -/
theorem fraction : 2^299*hits.card<eligible.card := by
  have size : hits.card≤((counts 1024).1*(4*2^(J+1))+2*(2^(1024-J)*M)) := by
    have inject : Set.InjOn coords hits := by
      intro u hu v hv eq
      rw [hits,mem_coe,mem_filter] at hu hv
      obtain ⟨_,_,_,lu,ru⟩ := coords_spec hu.1
      obtain ⟨_,_,_,lv,rv⟩ := coords_spec hv.1
      rw [eq] at lu ru
      exact Prod.ext (lu.symm.trans lv) (ru.symm.trans rv)
    have bound := card_le_card_of_injOn coords (fun z hz=>in_menu hz) inject
    have main : menu.card≤(counts 1024).1*(4*2^(J+1)) := by
      rw [menu]
      exact (card_biUnion_le_card_mul _ _ _ fun c _ => ordinary_size c).trans
        (Nat.mul_le_mul_right _ (pools_size _).1)
    exact bound.trans ((card_union_le ..).trans (Nat.add_le_add main exceptional_size))
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt
    ((by decide +kernel : 21000000*(2^299*((counts 1024).1*(4*2^(J+1))+
      2*(2^(1024-J)*M)))≤2^2046).trans_lt ChebyshevPrimeSample.eligible_count)

end PrimeFactors.SignedBandFermatPopulation
