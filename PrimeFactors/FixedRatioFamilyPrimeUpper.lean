import PrimeFactors.FixedRatioFamilySieve
import PrimeFactors.FixedRatioBandPopulationShare

/-!
# Prime-pair incidence for the fixed early ratio family

Divide the centers from 1 to 2 into eight equal intervals. The product-width
condition confines the smaller prime to a different interval for each group.
Table 14 counts those smaller primes. The fixed ratio radius bounds the
larger-prime interval, where Brun–Titchmarsh bounds the number of partners.
The two published unconditional estimates enter as explicit premises.

* [Broadbent et al., Theorem 1 and Table 14](https://arxiv.org/pdf/2002.11068v2#page=31)
* [Montgomery and Vaughan, Theorem 2](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=3)
-/
namespace PrimeFactors.FixedRatioFamilyPrimeUpper
open Finset MixedPrefixSample QuotientStripEarlyCoverage
open QuotientStripEarlyPrimePopulation (hits mem_hits order radius)
open FixedRatioBandPopulationShare (RangeTable)
open FixedRatioBandUnconditionalIntervals (segment mem_segment)
open InteriorBatchPopulation (U)
open scoped Classical
open private cells prime_data from PrimeFactors.FixedRatioBandPopulationShare
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] hits eligible sample primes rows FixedRatioBandUnconditionalIntervals.segment

private abbrev tick : ℕ := 2^1014
private def lower : Fin 8 → ℕ := ![681,646,616,590,567,546,527,512]
private def upper : Fin 8 → ℕ := ![1024,912,821,746,684,632,587,548]
private abbrev length : ℕ := 6*2^543+1
private abbrev rowBudget : ℕ := 2*length/375
private abbrev sectorBudget : ℕ := order*(order+1)/16+2*(order+1)
private noncomputable def pool (i : Fin 8) := segment (lower i*tick:ℕ) (upper i*tick:ℕ)
private def sector (z : ℕ×ℕ) := 8*z.1/z.2
private noncomputable def group (i : Fin 8) := (rows order).filter fun z => sector z=i
private noncomputable def rowPairs (z : ℕ×ℕ) := eligible.filter fun t =>
  (t.2:ℝ)/t.1∈Set.Icc (left radius z) (right radius z)

attribute [local irreducible] group rowPairs pool

private theorem tab : ∀ i : Fin 8, 512≤lower i ∧ lower i<upper i ∧ upper i≤1024 ∧
    (lower i=512 ∨ 2*(lower i)^2*(1153+128*i.val)<1024^3) ∧
    (upper i=1024 ∨ 1024^2≤upper i*(1023+128*i.val)) := by decide +kernel

private theorem sum_cap (B : ℕ) : (∑ b∈range (B+1), (b+16))=(B+1)*B/2+(B+1)*16 := by
  simp [sum_add_distrib,sum_range_id]

private theorem group_count (i : Fin 8) : (group i).card≤sectorBudget := by
  let F (b : ℕ) := (Icc (i.val*b/8) (i.val*b/8+b/8+1)).image fun u => (u,b)
  have sub : group i⊆(range (order+1)).biUnion F := by
    rintro ⟨a,b⟩ inc
    rw [group,mem_filter] at inc
    rw [mem_biUnion]
    have zi := inc.2
    have bound : b≤order := (row_spec inc.1).2.2.1
    have zr := inc.1
    change 8*a/b=i.val at zi
    have bp : 0<b := (row_spec zr).1.trans (row_spec zr).2.1
    have left : i.val*b≤8*a := (Nat.le_div_iff_mul_le bp).mp zi.ge
    have right : 8*a<(i.val+1)*b := (Nat.div_lt_iff_lt_mul bp).mp (by omega)
    rw [Nat.add_mul,one_mul] at right
    refine ⟨b,mem_range.mpr (by omega),?_⟩
    exact mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,by omega⟩)
  have each (b : ℕ) : 8*(F b).card≤b+16 := by
    have c : (F b).card≤b/8+2 := card_image_le.trans_eq (by rw [Nat.card_Icc]; omega)
    omega
  have all := (card_le_card sub).trans card_biUnion_le
  have eight : 8*(group i).card≤ ∑ b∈range (order+1), (b+16) := calc
    _ ≤ 8*∑ b∈range (order+1),(F b).card := Nat.mul_le_mul_left _ all
    _ = _ := by rw [mul_sum]
    _ ≤ _ := sum_le_sum fun b _ => each b
  rw [sum_cap] at eight
  have scaled : 8*sectorBudget=((order+1)*order/2)+(order+1)*16 := by decide +kernel
  omega

private theorem index_mem {z : ℕ×ℕ} (zm : z∈rows order) : sector z<8 := by
  obtain ⟨pos,lt,_,_⟩ := row_spec zm
  exact (Nat.div_lt_iff_lt_mul (pos.trans lt)).mpr (Nat.mul_lt_mul_of_pos_left lt (by decide))

private theorem geometry {i : Fin 8} {z : ℕ×ℕ} (zm : z∈group i) {p q : ℕ} (inc : (p,q)∈rowPairs z) :
    p∈pool i ∧ q∈primes := by
  rw [group,mem_filter] at zm
  obtain ⟨zr,zi⟩ := zm
  rw [rowPairs,mem_filter] at inc
  obtain ⟨e,lo,hi⟩ := inc
  rw [eligible,sample,mem_filter] at e
  obtain ⟨pm,qm,_,cut,_⟩ := mem_ordered.mp e.1
  obtain ⟨pp,pl,ph⟩ := prime_data pm
  obtain ⟨_,_,qh⟩ := prime_data qm
  obtain ⟨zb,lt,_,_⟩ := row_spec zr
  have bp := zb.trans lt
  change 8*z.1/z.2=i.val at zi
  have a : i.val*z.2≤8*z.1 := (Nat.le_div_iff_mul_le bp).mp zi.ge
  have b : 8*z.1<(i.val+1)*z.2 := (Nat.div_lt_iff_lt_mul bp).mp (by omega)
  have positive : 0<(z.2:ℝ) := by exact_mod_cast bp
  have lowerC : (i.val:ℝ)/8 ≤ (z.1:ℝ)/z.2 := (le_div_iff₀ positive).mpr (by
    have h : (i.val:ℝ)*z.2 ≤ 8*z.1 := by exact_mod_cast a
    linarith only [h])
  have upperC : (z.1:ℝ)/z.2 ≤ ((i.val:ℝ)+1)/8 := (div_le_iff₀ positive).mpr (by
    have h : 8*(z.1:ℝ)<(i.val+1:ℝ)*z.2 := by exact_mod_cast b
    linarith only [h])
  have rp : 0<(p:ℝ) := by exact_mod_cast pp.pos
  change 1+(z.1:ℝ)/z.2-radius ≤ (q:ℝ)/p at lo
  change (q:ℝ)/p≤1+(z.1:ℝ)/z.2+radius at hi
  have lc : (1023+128*(i.val:ℝ))/1024≤(q:ℝ)/p := by dsimp only [radius] at lo; linarith only [lowerC,lo]
  have uc : (q:ℝ)/p≤(1153+128*(i.val:ℝ))/1024 := by dsimp only [radius] at hi; linarith only [upperC,hi]
  obtain ⟨lowOr,highOr⟩ := (tab i).2.2.2
  have low : lower i*tick<p := by
    rcases lowOr with base|bound
    · rwa [base,show 512*tick=X by decide +kernel]
    · by_contra! fail
      have pp' : (p:ℝ)^2 ≤ ((lower i*tick:ℕ):ℝ)^2 := by
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr fail) 2
      have row := mul_le_mul_of_nonneg_right ((div_le_iff₀ rp).mp uc) rp.le
      have lim := mul_le_mul_of_nonneg_left pp' (by positivity : (0:ℝ)≤(1153+128*i.val)/1024)
      have width : (2:ℝ)*X^2≤(p:ℝ)*q := by exact_mod_cast cut
      have inter : (2:ℝ)*X^2≤((1153+128*i.val)/1024)*((lower i*tick:ℕ):ℝ)^2 := by nlinarith only [row,lim,width]
      have strict : 2*(lower i:ℝ)^2*(1153+128*i.val)<1024^3 := by exact_mod_cast bound
      simp only [tick,X,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at inter
      nlinarith only [inter,strict]
  have high : p≤upper i*tick := by
    rcases highOr with al|bound
    · rw [al,show 1024*tick=U by decide +kernel]; exact ph
    · by_contra! fail
      have f : ((upper i*tick:ℕ):ℝ)<p := by exact_mod_cast fail
      have z := mul_lt_mul_of_pos_left f (by positivity : (0:ℝ)<(1023+128*i.val)/1024)
      have lh := (le_div_iff₀ rp).mp lc
      have endp : (q:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast qh
      have start : (1024:ℝ)^2≤upper i*(1023+128*(i.val:ℝ)) := by exact_mod_cast bound
      simp only [tick,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at z
      nlinarith only [z,lh,endp,start]
  rw [pool]
  exact ⟨mem_segment.mpr ⟨pp,ph,by exact_mod_cast low,by exact_mod_cast high⟩,qm⟩

private theorem partner_count (bt : WeightedCrowdingEstimates.BrunTitchmarsh) {p : ℕ}
    (pm : p∈primes) (c : ℝ) (S : Finset ℕ)
    (members : ∀ q∈S, q∈primes ∧ (q:ℝ)/p∈Set.Icc (c-radius) (c+radius)) :
    S.card≤rowBudget := by
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · simp [empty]
  let a := S.min' nonempty
  let b := S.max' nonempty
  have am := min'_mem S nonempty
  have bm := max'_mem S nonempty
  obtain ⟨qm,lo,_⟩ := members a am
  obtain ⟨_,_,hi⟩ := members b bm
  obtain ⟨pp,_,pc⟩ := prime_data pm
  obtain ⟨_,big,_⟩ := prime_data qm
  have rp : (0:ℝ)<p := by exact_mod_cast pp.pos
  have pc' : (p:ℝ)≤(2:ℝ)^1024 := by exact_mod_cast pc
  have width : b+1≤a+length := by
    have l := (le_div_iff₀ rp).mp lo
    have h := (div_le_iff₀ rp).mp hi
    have w : (b:ℝ)+1≤a+(6*2^543+1:ℝ) := by dsimp only [radius] at l h; linarith only [pc',l,h]
    exact_mod_cast w
  let start := a-1
  have np : 0<start := by dsimp only [start]; have := (by decide +kernel : 2≤X).trans big.le; omega
  have subset : S⊆(Ioc start (start+length)).filter Nat.Prime := by
    intro q qm
    have l : a≤q := min'_le _ _ qm
    have h : q≤b := le_max' _ _ qm
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by dsimp only [start]; omega),(prime_data (members q qm).1).1⟩
  have B := bt start length np (by decide +kernel)
  have count := WeightedCrowdingEstimates.count_eq start (start+length) (Nat.le_add_right ..)
  rw [←count,Nat.cast_add,add_sub_cancel_left] at B
  have lg : (375:ℝ)≤Real.log length := by
    have lim : (2:ℝ)^543≤length := by norm_num [length]
    apply le_trans _ (Real.log_le_log (by positivity) lim)
    rw [Real.log_pow]
    norm_num1
    linarith only [Real.log_two_gt_d9]
  have denom := (lt_div_iff₀ (by linarith only [lg] : (0:ℝ)<Real.log length)).mp B
  have rate := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (((Ioc start (start+length)).filter Nat.Prime).card) : _≤_)
  have c : (375:ℝ)*S.card≤2*(length:ℝ) := by
    have sc : (S.card:ℝ)≤((Ioc start (start+length)).filter Nat.Prime).card := by exact_mod_cast card_le_card subset
    linarith only [sc,rate,denom]
  exact (Nat.le_div_iff_mul_le (by decide : 0<375)).mpr (by exact_mod_cast (by linarith only [c] : (S.card:ℝ)*375≤2*length))

private theorem one_row (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh)
    {i : Fin 8} {z : ℕ×ℕ} (zm : z∈group i) :
    (rowPairs z).card≤((upper i-lower i)*tick/708)*rowBudget := by
  let Q (p : ℕ) := primes.filter fun q : ℕ => (q:ℝ)/p∈Set.Icc (left radius z) (right radius z)
  let choices p := (Q p).image (fun q : ℕ => (p,q))
  have covered : rowPairs z⊆(pool i).biUnion choices := by
    rintro ⟨p,q⟩ hit
    obtain ⟨inc,qm⟩ := geometry zm hit
    rw [rowPairs,mem_filter] at hit
    exact mem_biUnion.mpr ⟨p,inc,mem_image_of_mem _ (mem_filter.mpr ⟨qm,hit.2⟩ : q∈Q p)⟩
  have per (p : ℕ) (pm : p∈pool i) : (choices p).card≤rowBudget := by
    obtain ⟨pp,pc,pl,ph⟩ := mem_segment.mp (by simpa only [pool] using pm)
    have small : X≤lower i*tick := (by decide +kernel : X=512*tick).trans_le
      (Nat.mul_le_mul_right _ (tab i).1)
    have lo : lower i*tick<p := by exact_mod_cast pl
    by_cases top : p=U
    · rw [top] at pp
      exact False.elim (Nat.Prime.not_prime_pow (x:=2) (by decide : 2≤1024) pp)
    have hi : p<2*X := (lt_of_le_of_ne pc top).trans_eq (by decide +kernel)
    have prime : p∈primes := by rw [primes,mem_filter,mem_Ico]; exact ⟨⟨small.trans lo.le,hi⟩,pp⟩
    exact card_image_le.trans (partner_count bt prime (center z) (Q p) (fun _ qm => mem_filter.mp qm))
  have count := (card_le_card covered).trans (card_biUnion_le_card_mul _ _ _ per)
  apply count.trans (Nat.mul_le_mul_right _ ?_)
  rw [pool]
  exact (cells A (tab i).1 (tab i).2.1 (tab i).2.2.1).2

private def cost (i : Fin 8) : ℕ := sectorBudget*(((upper i-lower i)*tick/708)*rowBudget)

private theorem total (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    hits.card≤∑ i:Fin 8,cost i := by
  let G (i : Fin 8) := (group i).biUnion rowPairs
  have covered : hits⊆univ.biUnion G := by
    rintro ⟨p,q⟩ hit
    obtain ⟨el,z,zm,inside⟩ := mem_hits.mp hit
    let i : Fin 8 := ⟨sector z,index_mem zm⟩
    have im : z∈group i := by rw [group,mem_filter]; exact ⟨zm,rfl⟩
    have rm : (p,q)∈rowPairs z := by rw [rowPairs,mem_filter]; exact ⟨el,inside⟩
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨z,im,rm⟩⟩
  apply ((card_le_card covered).trans card_biUnion_le).trans
  apply sum_le_sum
  intro i _
  have c := card_biUnion_le_card_mul (group i) rowPairs _ (fun _ hm => one_row A bt hm)
  exact c.trans (Nat.mul_le_mul_right _ (group_count i))

/-- The fixed direct family has slack for the independently bounded reflected halo. -/
theorem direct_slack (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    8*(2^347*hits.card)<7*eligible.card := by
  have small : 8*(2^347*(∑ i:Fin 8,cost i))<7*2^2025 := by decide +kernel
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (total A bt))).trans_lt
    (small.trans_le (Nat.mul_le_mul_left _ (FixedRatioBandPopulationShare.eligible_size A).1.le))

/-- Frequency for both direct coverage and genuine oriented sums, counting
sorted 1,024-bit primes with a 2,048-bit product. -/
theorem frequency (A : RangeTable) (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    2^347*hits.card<eligible.card ∧ 2^347*QuotientStripReflectionHalo.genuine.card<eligible.card := by
  let G := QuotientStripReflectionHalo.genuine
  have direct := direct_slack A bt
  have covered : G⊆hits ∪ (G \ hits) := by intro z hz; by_cases h : z∈hits <;> simp [h,hz]
  have total := (card_le_card covered).trans (card_union_le ..)
  have extra : 2^814*(G \ hits).card<eligible.card := QuotientStripReflectionHalo.genuine_excess
  have halo := (Nat.mul_le_mul_right (G \ hits).card (by decide +kernel : 8*2^347≤2^814)).trans_lt extra
  change _ ∧ 2^347*G.card<eligible.card
  omega

end PrimeFactors.FixedRatioFamilyPrimeUpper
