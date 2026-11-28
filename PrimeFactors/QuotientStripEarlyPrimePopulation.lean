import PrimeFactors.QuotientStripEarlyCoverage
import PrimeFactors.QuotientStripEarlyPrimeIntervals
import PrimeFactors.QuotientStripSlopePopulation

/-!
# Eligible prime ratios inside the fixed rational-center bins

The local interval-prime premise supplies actual primes in explicit intervals.
Each smaller prime and rational direction contributes a disjoint set of larger
primes. The finite population counts smaller-prime-first pairs once each.
-/

namespace PrimeFactors.QuotientStripEarlyPrimePopulation
open Finset QuotientStripEarlyCoverage QuotientStripEarlyPrimeIntervals QuotientStripSlopePopulation
open InteriorBatchPopulation (Counts U)
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] directions rows anchors partners

abbrev order : ℕ := 11*2^61
noncomputable abbrev radius : ℝ := 3/2^481

/-- Eligible sorted prime pairs whose ratio lies in the actual fixed union. -/
noncomputable def hits : Finset (ℕ×ℕ) := MixedPrefixSample.eligible.filter fun t =>
  (t.2:ℝ)/t.1∈QuotientStripPeakCoverage.region (rows order) (left radius) (right radius)

theorem mem_hits {t : ℕ×ℕ} : t∈hits ↔ t∈MixedPrefixSample.eligible ∧
    ∃ z∈rows order, (t.2:ℝ)/t.1∈Set.Icc (left radius z) (right radius z) := by
  simp only [hits,mem_filter,QuotientStripPeakCoverage.region,Set.mem_iUnion,exists_prop]

private noncomputable def D := directions (2^61)
private theorem dir_spec {d : ℕ×ℕ} (dm : d∈D) : 0<d.1 ∧ 7≤d.2 ∧ d.1≤9*2^61 ∧
    d.2≤7*2^61 ∧ 5*d.2<4*d.1 ∧ 3*d.1≤4*d.2 ∧ d.1.Coprime d.2 :=
  properties (B:=2^61) (z:=d) dm
attribute [local irreducible] D
private def index (d : ℕ×ℕ) : ℕ×ℕ := (d.1-d.2,d.2)

private theorem included {d : ℕ×ℕ} (mem : d∈D) : index d∈rows order := by
  obtain ⟨_,dp,_,db,lower,upper,co⟩ := dir_spec mem
  apply mem_rows.mpr
  have ord : d.2≤d.1 := by omega
  exact ⟨by dsimp [index]; omega,by dsimp [index]; omega,
    db.trans (by decide +kernel), (Nat.coprime_sub_self_left ord).mpr co⟩

private theorem index_unique {d e : ℕ×ℕ} (hr : 5*d.2<4*d.1) (ht : 5*e.2<4*e.1)
    (same : index d=index e) : d=e := by
  have den := congrArg Prod.snd same
  have num := congrArg Prod.fst same
  change d.2=e.2 at den
  change d.1-d.2=e.1-e.2 at num
  exact Prod.ext (by omega) den

/-- Bounds for all integer partners in the closed window; primality enters
only when establishing membership of the eligible sample. -/
private theorem product_bounds {p q : ℕ} {d : ℕ×ℕ} (mem : d∈D)
    (hq : q∈partners p d.1 d.2) :
    5*p≤4*q ∧ 3*q<4*p+3*(2^542+1) ∧
    p*d.1≤q*d.2 ∧ q*d.2<p*d.1+(2^542+1)*d.2 := by
  obtain ⟨_,dp,_,_,l,h,_⟩ := dir_spec mem
  obtain ⟨ql,qh⟩ := mem_Icc.mp (partner_mem.mp hq).1
  have bp : 0<d.2 := by omega
  obtain ⟨mn,mx⟩ := start_bounds (p:=p) (a:=d.1) bp
  have bottom := mn.trans (Nat.mul_le_mul_right d.2 ql)
  have top : q*d.2<p*d.1+(2^542+1)*d.2 := by
    nlinarith only [Nat.mul_le_mul_right d.2 qh,mx]
  have low : 5*p*d.2≤4*q*d.2 := by nlinarith only [Nat.mul_le_mul_left p l.le,bottom]
  have high : 3*q*d.2<(4*p+3*(2^542+1))*d.2 := by nlinarith only [Nat.mul_le_mul_left p h,top]
  exact ⟨Nat.le_of_mul_le_mul_right low bp,Nat.lt_of_mul_lt_mul_right high,bottom,top⟩

private theorem eligible_intro {p q : ℕ} (ord : p<q) (size : 2*MixedPrefixSample.X^2≤p*q)
    (p0 : MixedPrefixSample.X≤p) (qtop : q<2*MixedPrefixSample.X) (pp : p.Prime) (qp : q.Prime) :
    (p,q)∈MixedPrefixSample.eligible := by
  simp only [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter,
    MixedPrefixSample.mem_ordered,MixedPrefixSample.primes,mem_Ico,and_true]
  exact ⟨⟨⟨⟨p0,ord.trans qtop⟩,pp⟩,⟨⟨p0.trans ord.le,qtop⟩,qp⟩,ord.ne,size⟩,ord⟩

attribute [local irreducible] MixedPrefixSample.eligible hits

private theorem eligible_pair {p q : ℕ} {d : ℕ×ℕ} (hp : p∈anchors) (mem : d∈D)
    (hq : q∈partners p d.1 d.2) : (p,q)∈MixedPrefixSample.eligible := by
  have bounds : 11*(U/16)≤p ∧ p≤23*(U/32) := mem_Icc.mp (anchor_mem.mp hp).1
  obtain ⟨pl,ph⟩ := bounds
  have ⟨low,high,_,_⟩ := product_bounds mem hq
  have p0 : MixedPrefixSample.X≤p := (by decide +kernel : MixedPrefixSample.X≤11*(U/16)).trans pl
  have q0 : 13*(U/16)≤q := by
    have base : 4*(13*(U/16))≤5*(11*(U/16)) := by decide +kernel
    omega
  have qtop : q<2*MixedPrefixSample.X := by
    have limit : 4*(23*(U/32))+3*(2^542+1)≤3*(2*MixedPrefixSample.X) := by decide +kernel
    omega
  have pp : p<q := by
    have ns : 0<11*(U/16) := by decide +kernel
    omega
  have size := (by decide +kernel : 2*MixedPrefixSample.X^2≤(11*(U/16))*(13*(U/16))).trans
    (Nat.mul_le_mul pl q0)
  exact eligible_intro pp size p0 qtop (anchor_mem.mp hp).2 (partner_mem.mp hq).2

private theorem ratio_inside {p q : ℕ} {d : ℕ×ℕ} (hp : p∈anchors) (mem : d∈D)
    (hq : q∈partners p d.1 d.2) :
    (q:ℝ)/p∈Set.Icc (left radius (index d)) (right radius (index d)) := by
  obtain ⟨pl,_⟩ := mem_Icc.mp (anchor_mem.mp hp).1
  obtain ⟨_,bp,_,_,lower,_,_⟩ := dir_spec mem
  obtain ⟨_,_,lo,hi⟩ := product_bounds mem hq
  have dp : 0<d.2 := by omega
  have pp : 0<p := (by decide +kernel : 0<11*(U/16)).trans_le pl
  have P : (0:ℝ)<p := by exact_mod_cast pp
  have bpos : (0:ℝ)<d.2 := by exact_mod_cast dp
  have l : (d.1:ℝ)/d.2≤(q:ℝ)/p := (div_le_div_iff₀ bpos P).mpr (by exact_mod_cast (show d.1*p≤q*d.2 by simpa [Nat.mul_comm] using lo))
  have typehi : (q:ℝ)*d.2 < (p:ℝ)*d.1+((2:ℝ)^542+1)*d.2 := by exact_mod_cast hi
  have rad : (2:ℝ)^542+1≤radius*p := by
    have fact : (2:ℝ)^542+1≤radius*((11*(U/16):ℕ):ℝ) := by norm_num [radius,U]
    exact fact.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast pl) (by positivity))
  have rhs : (q:ℝ)/p≤(d.1:ℝ)/d.2+radius := by
    apply (div_le_iff₀ P).mpr
    apply le_of_mul_le_mul_right (a:=(d.2:ℝ)) _ bpos
    have id : ((d.1:ℝ)/d.2+radius)*p*d.2=(p:ℝ)*d.1+radius*p*d.2 := by field_simp; ring
    rw [id]; linarith only [typehi,mul_le_mul_of_nonneg_right rad bpos.le]
  have cen : center (index d)=(d.1:ℝ)/d.2 := by
    have sub := Nat.cast_sub (R:=ℝ) (show d.2≤d.1 by omega)
    simp only [center,index,sub]; field_simp
  change center (index d)-radius≤(q:ℝ)/p ∧ (q:ℝ)/p≤center (index d)+radius
  rw [cen]; exact ⟨by linarith only [l,show 0≤radius by positivity],rhs⟩

private noncomputable def larger (p : ℕ) := D.biUnion fun d => partners p d.1 d.2

private theorem unique_bin {p q : ℕ} (hp : p∈anchors) {d e : ℕ×ℕ}
    (dm : d∈D) (em : e∈D) (qd : q∈partners p d.1 d.2) (qe : q∈partners p e.1 e.2) : d=e := by
  by_contra diff
  have bins := QuotientStripEarlyCoverage.disjoint (B:=order) (r:=radius)
    (by positivity) (by norm_num [order,radius]) (Finset.mem_coe.mpr (included dm))
    (Finset.mem_coe.mpr (included em))
    (fun same => diff (index_unique (dir_spec dm).2.2.2.2.1 (dir_spec em).2.2.2.2.1 same))
  exact (Set.disjoint_left.mp bins) (ratio_inside hp dm qd) (ratio_inside hp em qe)

private theorem dir_size : 2^121≤D.card := by
  have sz := size (B:=2^61) (by decide +kernel)
  rw [D]; omega

private theorem union_lower {ι β : Type*} [DecidableEq β] (S : Finset ι) (A : ι→Finset β)
    (k : ℕ) (counts : ∀ i∈S, k≤(A i).card)
    (unique : ∀ i∈S, ∀ j∈S, ∀ t∈A i, t∈A j → i=j) : S.card*k≤(S.biUnion A).card := by
  have sep : (↑S : Set ι).PairwiseDisjoint A := by
    intro i im j jm ne
    exact Finset.disjoint_left.mpr (fun t tm um => ne (unique i im j jm t tm um))
  rw [card_biUnion sep]
  calc _ = ∑ _i∈S,k := by simp
       _ ≤ _ := sum_le_sum counts

private theorem many_partners (C : Counts) {p : ℕ} (hp : p∈anchors) :
    2^121*2^532≤(larger p).card := by
  apply (Nat.mul_le_mul_right (2^532) dir_size).trans
  rw [larger]
  apply union_lower
  · intro d dm
    obtain ⟨_,dp,_,_,low,high,_⟩ := dir_spec dm
    exact (partner_count C hp (by omega) low.le high).le
  · intro d dm e em q qd qe
    exact unique_bin hp dm em qd qe

/-- Independent first-coordinate fibers can be counted in any ambient pair set. -/
private theorem counted_pairs (P : Finset ℕ) (Q : ℕ→Finset ℕ) (T : Finset (ℕ×ℕ)) (k : ℕ)
    (counts : ∀ p∈P, k≤(Q p).card) (all : ∀ p∈P, ∀ q∈Q p, (p,q)∈T) :
    P.card*k≤T.card := by
  let atFirst (p : ℕ) := (Q p).image (fun q => (p,q))
  have size := union_lower P atFirst k (fun p hp => by
    dsimp only [atFirst]
    rw [card_image_of_injective _ (show Function.Injective (fun q : ℕ => (p,q)) from
      fun _ _ eqn => congrArg Prod.snd eqn)]
    exact counts p hp) (fun _ _ _ _ t tm um => by
      obtain ⟨_,_,rfl⟩ := mem_image.mp tm
      obtain ⟨_,_,eqn⟩ := mem_image.mp um
      exact (congrArg Prod.fst eqn).symm)
  apply size.trans (card_le_card ?_)
  intro t tm
  obtain ⟨p,hp,inc⟩ := mem_biUnion.mp tm
  obtain ⟨q,hm,rfl⟩ := mem_image.mp inc
  exact all p hp q hm

/-- With the explicit local interval-prime premise, more than `2^1662` distinct
eligible prime pairs have ratios in this fixed family. The full eligible
population is less than `2^366` times this count. -/
theorem population (C : Counts) : 2^1662<hits.card ∧ MixedPrefixSample.eligible.card<2^366*hits.card := by
  have count := counted_pairs anchors larger hits (2^121*2^532)
    (fun _ hp => many_partners C hp) (fun p hp q hm => by
      rw [larger,mem_biUnion] at hm
      obtain ⟨d,dm,hq⟩ := hm
      exact mem_hits.mpr ⟨eligible_pair hp dm hq,index d,included dm,ratio_inside hp dm hq⟩)
  have many : 2^1662<hits.card := by
    calc 2^1662 = 2^1009*(2^121*2^532) := by decide +kernel
         _ < anchors.card*(2^121*2^532) := Nat.mul_lt_mul_of_pos_right (anchor_count C) (by positivity)
         _ ≤ _ := count
  refine ⟨many,(eligible_upper C).trans_lt ?_⟩
  rw [show (2:ℕ)^2028=2^366*2^1662 by decide +kernel]
  exact Nat.mul_lt_mul_of_pos_left many (by positivity)

end PrimeFactors.QuotientStripEarlyPrimePopulation
