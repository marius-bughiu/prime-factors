import PrimeFactors.OddPrimePrefixRecovery
import PrimeFactors.OddGridProfileMultiplicity
import Mathlib.Data.Sym.Card

/-! # Population covered by consecutive early odd-grid parities

A folded factor representative below half the modulus can cross only the
proper Farey breakpoints with denominator at most the last numerator K.
Its cell therefore fixes every one of the first K floors. -/

namespace PrimeFactors.EarlyOddGridPopulation

open Finset OddPrefixShiftKernel
open private PrimeFactors.OddGridProfileMultiplicity.skew from PrimeFactors.OddGridProfileMultiplicity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- The sum of the first K floors also determines their entire vector,
since the vectors are ordered coordinatewise as x increases. -/
theorem sum_determines (K d x y : ℕ)
    (same : (∑i∈range K,(i+1)*x/d)=∑i∈range K,(i+1)*y/d) :
    ∀i<K,(i+1)*x/d=(i+1)*y/d := by
  have ordered {u v : ℕ} (le : u≤v)
      (eq : (∑i∈range K,(i+1)*u/d)=∑i∈range K,(i+1)*v/d) :
      ∀i<K,(i+1)*u/d=(i+1)*v/d := by
    have cols:= (sum_eq_sum_iff_of_le (s:=range K)
      (f:=fun i=>(i+1)*u/d) (g:=fun i=>(i+1)*v/d)
      (fun i _=>Nat.div_le_div_right (Nat.mul_le_mul_left (i+1) le))).mp eq
    exact fun i hi=>cols i (mem_range.mpr hi)
  rcases le_total x y with h|h
  · exact ordered h same
  · exact fun i hi=>(ordered h same.symm i hi).symm

theorem sum_bound {K d x : ℕ} (small : x<d) :
    (∑i∈range K,(i+1)*x/d)≤K*(K-1)/2 := by
  rw [←sum_range_id]
  refine sum_le_sum fun i _=>?_
  have hi : (i+1)*x/d < i+1:=(Nat.div_lt_iff_lt_mul (by omega)).mpr
    (Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos i))
  omega

/-- All distinct fractions m/j strictly between zero and one half with
1 ≤ j ≤ K. Finset union identifies equal fractions with different denominators. -/
noncomputable def cuts (K : ℕ) : Finset ℚ :=
  (range K).biUnion fun i=>(range (i/2)).image fun t=>((t+1:ℕ):ℚ)/(i+1:ℕ)

noncomputable def cells (K : ℕ) := (cuts K).card+1

private noncomputable def lowerCuts (K d x : ℕ) :=
  (cuts K).filter (·≤(x:ℚ)/d)

private noncomputable def rank (K d x : ℕ) : Fin (cells K) :=
  ⟨(lowerCuts K d x).card,Nat.lt_succ_of_le (card_filter_le _ _)⟩

private theorem frac_le {m j x d : ℕ} (jp : 0<j) (dp : 0<d) :
    (m:ℚ)/j≤(x:ℚ)/d ↔ m≤j*x/d := by
  rw [div_le_div_iff₀ (by exact_mod_cast jp) (by exact_mod_cast dp),Nat.le_div_iff_mul_le dp,Nat.mul_comm j x]
  exact_mod_cast Iff.rfl

private theorem rank_le {K d x y : ℕ} (dp : 0<d) (ord : x≤y) (yh : 2*y<d)
    (same : rank K d x=rank K d y) (i : Fin K) : (i.val+1)*x/d=(i.val+1)*y/d := by
  have sub : lowerCuts K d x⊆lowerCuts K d y:=by
    intro f hi
    have both:=mem_filter.mp hi
    exact mem_filter.mpr ⟨both.1,both.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast ord) (by positivity))⟩
  have eq:=eq_of_subset_of_card_le sub (le_of_eq (congrArg Fin.val same).symm)
  let j:=i.val+1
  let m:=j*x/d+1
  have mono : j*x/d≤j*y/d:=Nat.div_le_div_right (Nat.mul_le_mul_left j ord)
  by_contra neq
  have fromY : m≤j*y/d:=by change j*x/d≠j*y/d at neq; change j*x/d+1≤j*y/d; omega
  have prod:= (Nat.le_div_iff_mul_le dp).mp fromY
  have small : 2*m<j:=by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      (2*m)*d ≤ 2*(j*y) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ prod
      _ = j*(2*y) := by ring
      _ < j*d := Nat.mul_lt_mul_of_pos_left yh (by dsimp [j]; omega)
  have mp : 0 < m := Nat.zero_lt_succ _
  have bound : m-1 < i.val/2 := by
    have small' : 2*m < i.val+1 := small
    omega
  have cut : (m:ℚ)/j∈cuts K:=by
    unfold cuts
    apply mem_biUnion.mpr
    refine ⟨i.val,mem_range.mpr i.isLt,mem_image.mpr ⟨m-1,mem_range.mpr bound,?_⟩⟩
    change ((m-1+1:ℕ):ℚ)/((i.val+1:ℕ):ℚ)=(m:ℚ)/j
    rw [Nat.sub_add_cancel mp]
  have belongs : (m:ℚ)/j∈lowerCuts K d y:=mem_filter.mpr ⟨cut,(frac_le (by dsimp [j]; omega) dp).mpr fromY⟩
  rw [←eq] at belongs
  have bad:=(frac_le (by dsimp [j]; omega) dp).mp (mem_filter.mp belongs).2
  change j*x/d+1≤j*x/d at bad; omega

private theorem same_floors {K d x y : ℕ} (dp : 0<d) (xh : 2*x<d) (yh : 2*y<d)
    (same : rank K d x=rank K d y) (i : Fin K) : (i.val+1)*x/d=(i.val+1)*y/d := by
  rcases le_total x y with h|h
  · exact rank_le dp h yh same i
  · exact (rank_le dp h xh same.symm i).symm

/-- A universal polynomial envelope; the exact count removes repeated
fractions before constructing the cells. -/
theorem cells_bound (K : ℕ) : cells K≤1+K*(K-1)/4 := by
  have card : (cuts K).card≤∑ i∈range K,i/2:=by
    apply card_biUnion_le.trans
    exact sum_le_sum (fun i _=>card_image_le.trans (card_range (i/2)).le)
  have twice : (∑ i∈range K,i/2)*2≤∑ i∈range K,i:=by
    rw [sum_mul]
    exact sum_le_sum (fun i _=>Nat.div_mul_le_self i 2)
  have tri:=sum_range_id_mul_two K
  unfold cells; omega

open scoped Classical in
private noncomputable def floorAt (K d : ℕ) (c : Fin (cells K)) (i : Fin K) : Bit :=
  if h : ∃x,2*x<d ∧ rank K d x=c then (((i.val+1)*h.choose/d:ℕ):Bit) else 0

private theorem floorAt_rank {K d x : ℕ} (dp : 0<d) (xh : 2*x<d) (i : Fin K) :
    floorAt K d (rank K d x) i=(((i.val+1)*x/d:ℕ):Bit) := by
  have ex : ∃y,2*y<d ∧ rank K d y=rank K d x:=⟨x,xh,rfl⟩
  rw [floorAt,dif_pos ex,same_floors dp ex.choose_spec.1 xh ex.choose_spec.2 i]

abbrev U (d : ℕ) := (ZMod d)ˣ

private noncomputable def folded {d : ℕ} (a : U d) : U d :=
  if 2*a.val.val<d then a else -a

private noncomputable def signBit {d : ℕ} (a : U d) : Bit :=
  if 2*a.val.val<d then 0 else 1

private theorem below {d : ℕ} [Fact d.Prime] (odd : Odd d) (a : U d) :
    2*(folded a).val.val<d := by
  have nz : NeZero a.val:=⟨a.ne_zero⟩
  have small:=a.val.val_lt
  have parity:=Nat.odd_iff.mp odd
  unfold folded
  split_ifs with low
  · exact low
  · rw [Units.val_neg,ZMod.val_neg_of_ne_zero]; omega

private theorem half_column {d : ℕ} [Fact d.Prime] (odd : Odd d) (a : U d) {j : ℕ} (jp : 0<j) (jl : j<d) :
    column a (j:ZMod d) = signBit a + column (folded a) (j:ZMod d) := by
  have nz : (j:ZMod d)≠0:=by
    intro z; have eq:=congrArg ZMod.val z
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt jl,ZMod.val_zero] at eq; omega
  unfold folded signBit
  split_ifs
  · simp
  · have eq:=PrimeFactors.OddGridProfileMultiplicity.skew odd a (j:ZMod d)
    rw [if_neg nz] at eq
    simpa only [CharTwo.sub_eq_add] using eq_sub_of_add_eq eq

private theorem column_floor {d : ℕ} [Fact d.Prime] (odd : Odd d) (a : U d) (j : ℕ) :
    column a (j:ZMod d) = (j:Bit)*(a.val.val:Bit)+((j*a.val.val/d:ℕ):Bit) := by
  have repr : ((j:ZMod d)*a.val).val=j*a.val.val%d:=by
    nth_rw 1 [←ZMod.natCast_zmod_val a.val]; rw [←Nat.cast_mul,ZMod.val_natCast]
  change (((j:ZMod d)*a.val).val:Bit)=_
  rw [repr]
  have en:=congrArg (Nat.cast : ℕ→Bit) (Nat.mod_add_div (j*a.val.val) d)
  have one : (d:Bit)=1:=(ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
  simp only [Nat.cast_add,Nat.cast_mul,one,one_mul] at en
  simpa only [CharTwo.sub_eq_add] using eq_sub_of_add_eq en

abbrev Word (K : ℕ) := Fin K → Bit
private abbrev Code (K : ℕ) := Bit × Bit × Sym2 (Fin (cells K))

/-- The factor-dependent part of the consecutive word for the public unit
product r. The second ending is fixed by the ordered first ending a. -/
noncomputable def word {d : ℕ} (K : ℕ) (r a : U d) : Word K :=
  fun i=>column a ((i.val+1:ℕ):ZMod d)+column (r/a) ((i.val+1:ℕ):ZMod d)

private noncomputable def encode {d : ℕ} (K : ℕ) (a b : U d) : Code K :=
  let x:=(folded a).val.val
  let y:=(folded b).val.val
  (signBit a+signBit b,(x:Bit)+(y:Bit),s(rank K d x, rank K d y))

private noncomputable def render (K d : ℕ) (z : Code K) : Word K := fun i=>
  z.1+((i.val+1:ℕ):Bit)*z.2.1+
    Sym2.lift ⟨fun x y=>floorAt K d x i+floorAt K d y i,fun _ _=>add_comm ..⟩ z.2.2

private theorem rendered {d K : ℕ} [Fact d.Prime] (odd : Odd d) (short : K<d) (r a : U d) :
    word K r a=render K d (encode K a (r/a)) := by
  funext i
  have jp : 0 < i.val + 1:=Nat.succ_pos _
  have jl : i.val+1<d:=by have:=i.isLt; omega
  have dp:=(Fact.out : d.Prime).pos
  simp only [word,render,encode,Sym2.lift_mk,floorAt_rank dp (below odd a),
    floorAt_rank dp (below odd (r/a))]
  rw [half_column odd a jp jl,half_column odd (r/a) jp jl,column_floor odd,column_floor odd]
  ring

private theorem code_size (K : ℕ) : Fintype.card (Code K)=4*(cells K+1).choose 2 := by
  simp only [Code,Fintype.card_prod,ZMod.card,Sym2.card,Fintype.card_fin]; ring

/-- At every fixed product, all words from consecutively early sites fit in
four times an unordered pair of half-Farey cells. -/
theorem word_bound {d K : ℕ} [Fact d.Prime] (odd : Odd d) (short : K<d) (r : U d) :
    (univ.image (word K r)).card≤4*(cells K+1).choose 2 := by
  classical
  have sub : univ.image (word K r) ⊆ univ.image (render K d):=by
    intro w hw
    obtain ⟨a,_,rfl⟩:=mem_image.mp hw
    exact mem_image.mpr ⟨_,mem_univ _,(rendered odd short r a).symm⟩
  exact (card_le_card sub).trans (card_image_le.trans (card_univ.trans (code_size K)).le)

/-- Ordered first endings guessed correctly by an arbitrary list rule on
the K supplied bits. The rule is already allowed to depend on the public r. -/
noncomputable def hits {d K : ℕ} [NeZero d] (r : U d) (guesses : Word K→Finset (U d)) : Finset (U d) :=
  univ.filter fun a=>a∈guesses (word K r a)

theorem guess_bound {d K g : ℕ} [Fact d.Prime] (odd : Odd d) (short : K<d) (r : U d)
    (guesses : Word K→Finset (U d)) (cap : ∀w,(guesses w).card≤g) :
    (hits r guesses).card≤g*(4*(cells K+1).choose 2) := by
  classical
  let words:=univ.image (word K r)
  have sub : hits r guesses⊆words.biUnion guesses:=by
    intro a ha
    change a∈univ.filter (fun x=>x∈guesses (word K r x)) at ha
    exact mem_biUnion.mpr ⟨word K r a,mem_image.mpr ⟨a,mem_univ _,rfl⟩,(mem_filter.mp ha).2⟩
  calc
    _ ≤ (words.biUnion guesses).card := card_le_card sub
    _ ≤ words.card*g := card_biUnion_le_card_mul _ _ _ (fun w _=>cap w)
    _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left g (word_bound odd short r)

/-- The folded polynomial envelope is available without computing any
rational set. In particular four guesses cover O(K^4) first endings. -/
theorem polynomial {d K g : ℕ} [Fact d.Prime] (odd : Odd d) (short : K<d) (r : U d)
    (guesses : Word K→Finset (U d)) (cap : ∀w,(guesses w).card≤g) :
    (hits r guesses).card≤g*(4*(2+K*(K-1)/4).choose 2) := by
  apply (guess_bound odd short r guesses cap).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  exact Nat.choose_le_choose 2 (by have bound:=cells_bound K; omega)

/-- Restore the two public floor terms for the supplied product remainder
R modulo 2d. This is just an additive shift of the observed word. -/
noncomputable def addPublic (d K R : ℕ) (w : Word K) : Word K := fun i=>
  w i + (((i.val+1)*R/d:ℕ):Bit) + (((i.val+1)/d:ℕ):Bit)

noncomputable def measurements (d K N : ℕ) : Word K := fun i=>
  (JacobiEighthParity.characterSum N ((i.val+1)*N/d):Bit)

theorem actual {d K R p q : ℕ} [Fact d.Prime] (odd : Odd d) (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : Odd p) (qo : Odd q) (pc : p.Coprime d) (qc : q.Coprime d)
    (prod : p*q≡R [MOD d*2]) :
    let a:=ZMod.unitOfCoprime p pc
    let b:=ZMod.unitOfCoprime q qc
    measurements d K (p*q)=addPublic d K R (word K (a*b) a) := by
  funext i
  let j:=i.val+1
  let a:=ZMod.unitOfCoprime p pc
  let b:=ZMod.unitOfCoprime q qc
  have colA:=OddPrimePrefixRecovery.floor_column odd po pc j
  have colB:=OddPrimePrefixRecovery.floor_column odd qo qc j
  change (JacobiEighthParity.characterSum (p*q) (j*(p*q)/d):Bit)=
    column a (j:ZMod d)+column (a*b/a) (j:ZMod d)+((j*R/d:ℕ):Bit)+((j/d:ℕ):Bit)
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j,mul_div_cancel_left]
  change column a (j:ZMod d)+((j*p/d:ℕ):Bit)=(j:Bit) at colA
  change column b (j:ZMod d)+((j*q/d:ℕ):Bit)=(j:Bit) at colB
  have twice : (j:Bit)+(j:Bit)=0:=by rw [←two_mul,show (2:Bit)=0 from by decide,zero_mul]
  linear_combination -colA - colB - twice

/-- A rule on actual inclusive parities has the same upper bound when
the complete public product remainder is fixed. -/
theorem measured_bound {d K g : ℕ} [Fact d.Prime] (odd : Odd d) (short : K<d) (R : ℕ) (r : U d)
    (guesses : Word K→Finset (U d)) (cap : ∀w,(guesses w).card≤g) :
    (hits r (fun w=>guesses (addPublic d K R w))).card≤g*(4*(cells K+1).choose 2) :=
  guess_bound odd short r _ (fun _=>cap _)

/-- Every ordered unit row is attained by distinct odd primes as large as
desired with the specified odd product remainder modulo twice the grid. -/
theorem realize {d : ℕ} [Fact d.Prime] (odd : Odd d) (r a : U d) {R : ℕ} (ro : Odd R)
    (public : (R:ZMod d)=r) (B : ℕ) :
    ∃p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      (p:ZMod d)=a ∧ (q:ZMod d)=((r/a:U d):ZMod d) ∧ p*q≡R [MOD d*2] := by
  obtain ⟨p,hp,pp,pa⟩:=Nat.forall_exists_prime_gt_and_eq_mod a.isUnit (max B 2)
  obtain ⟨q,hq,qp,qb⟩:=Nat.forall_exists_prime_gt_and_eq_mod (r/a).isUnit p
  have large : 2<p:=lt_of_le_of_lt (le_max_right ..) hp
  have po:=pp.odd_of_ne_two (by omega)
  have qo:=qp.odd_of_ne_two (by omega)
  refine ⟨p,q,lt_of_le_of_lt (le_max_left ..) hp,hq,pp,qp,po,qo,pa,qb,?_⟩
  apply (Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_right).mp
  refine ⟨(ZMod.natCast_eq_natCast_iff ..).mp ?_,(Nat.odd_iff.mp (po.mul qo)).trans (Nat.odd_iff.mp ro).symm⟩
  rw [Nat.cast_mul,pa,qb,public,←Units.val_mul,mul_comm a,div_mul_cancel]

/-- Sixteen initial positions have exactly forty folded cells. -/
theorem cells_sixteen : cells 16=40 := by decide +kernel

/-- In every public unit product class at 65,537 this four-entry rule
covers at most 13,120 of the 65,536 ordered first endings. -/
theorem example_65537 (R : ℕ) (r : U 65537) (guesses : Word 16→Finset (U 65537))
    (cap : ∀w,(guesses w).card≤4) :
    (hits r (fun w=>guesses (addPublic 65537 16 R w))).card≤13120 ∧
      Fintype.card (U 65537)=65536 := by
  haveI : Fact (Nat.Prime 65537):=⟨by norm_num⟩
  constructor
  · have eq:=measured_bound (by decide : Odd 65537) (by decide : 16<65537) R r guesses cap
    rw [cells_sixteen] at eq
    exact eq
  · rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : Nat.Prime 65537)]

end PrimeFactors.EarlyOddGridPopulation
