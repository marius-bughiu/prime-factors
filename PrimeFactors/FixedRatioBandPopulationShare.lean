import PrimeFactors.FixedRatioBandUnconditionalIntervals

/-!
# Frequency of the fixed 3:2 bands from unconditional theta estimates

The analytic input is Table 14 of Broadbent, Kadiri, Lumley, Ng and Wilk
throughout the 1,024-bit interval. The bounds count sorted prime pairs
whose product has 2,048 bits.
-/
namespace PrimeFactors.FixedRatioBandPopulationShare
open Finset MixedPrefixSample FixedRatioBandUnconditionalIntervals
open QuotientStripFixedRationalPrimeBand (hits radius mem_hits)
open InteriorBatchPopulation (U)
open scoped Classical
set_option exponentiation.threshold 4096
attribute [local irreducible] primes eligible sample ordered FixedRatioBandUnconditionalIntervals.segment hits

/-- The unconditional Table 14 estimate on the factor range, with the same
theta function and constants as the fixed-band incidence lower bound. -/
def RangeTable : Prop :=
  ∀ x : ℝ, (2:ℝ)^1023 ≤ x → x ≤ (2:ℝ)^1024 → Table14At x

private noncomputable abbrev eps : ℝ := 2/10^12
private abbrev tick : ℕ := 2^1014
private noncomputable abbrev cell (i j : ℕ) := segment (i*tick : ℕ) (j*tick : ℕ)
private abbrev low (i j : ℕ) := (j-i)*tick/711
private abbrev high (i j : ℕ) := (j-i)*tick/708

/-- Each prime above 2^1023 contributes at least 709 to theta. -/
theorem segment_upper (A : RangeTable) {x y : ℝ} (xl : (2:ℝ)^1023 ≤ x) (ord : x ≤ y)
    (yu : y ≤ (2:ℝ)^1024) :
    709*((segment x y).card:ℝ)<(1+eps)*y-(1-eps)*x := by
  have pos : (0:ℝ)<2^1023 := by positivity
  have lg := Real.log_two_gt_d9
  have charge : (709:ℝ) ≤ Real.log ((2:ℝ)^1023) := by rw [Real.log_pow]; norm_num1; linarith only [lg]
  have total : 709*((segment x y).card:ℝ) ≤ ∑ q∈segment x y,Real.log q := calc
    _ = ∑ _q∈segment x y, (709:ℝ) := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun q qm => charge.trans (Real.log_le_log pos (xl.trans (segment_spec qm).2.1.le))
  have l := (A x xl (ord.trans yu)).1
  have h := (A y (xl.trans ord) yu).2
  change (1-19765/10^16)*x<theta x at l
  change theta y<(1+19764/10^16)*y at h
  dsimp only [eps]
  linarith only [pos,xl,ord,l,h,total,sum_segment ord]

private theorem cells (A : RangeTable) {i j : ℕ} (lo : 512 ≤ i) (lt : i<j) (hi : j ≤ 1024) :
    low i j ≤ (cell i j).card ∧ (cell i j).card ≤ high i j := by
  have start : (2:ℝ)^1023 ≤ ((i*tick:ℕ):ℝ) := by
    exact_mod_cast (by decide +kernel : 2^1023=512*tick).trans_le (Nat.mul_le_mul_right _ lo)
  have stop : ((j*tick:ℕ):ℝ) ≤ (2:ℝ)^1024 := by
    exact_mod_cast (Nat.mul_le_mul_right tick hi).trans (by decide +kernel : 1024*tick ≤ 2^1024)
  have order : ((i*tick:ℕ):ℝ)+(tick:ℝ) ≤ ((j*tick:ℕ):ℝ) := by
    exact_mod_cast (show i*tick+tick ≤ j*tick by simpa [Nat.succ_mul] using Nat.mul_le_mul_right tick lt)
  have ord : ((i*tick:ℕ):ℝ) ≤ ((j*tick:ℕ):ℝ) := by linarith only [order,(Nat.cast_nonneg tick : (0:ℝ) ≤ tick)]
  have lower := interval_count_of_bounds ((by positivity : (0:ℝ)<2^1023).trans_le start) ord
    (by exact_mod_cast stop) (A _ start (ord.trans stop)) (A _ (start.trans ord) stop)
  have upper := segment_upper A start ord stop
  have cast : (((j-i)*tick:ℕ):ℝ)=((j*tick:ℕ):ℝ)-((i*tick:ℕ):ℝ) := by
    rw [Nat.sub_mul,Nat.cast_sub (Nat.mul_le_mul_right tick lt.le)]
  have lowR : (((j-i)*tick:ℕ):ℝ) ≤ 711*((cell i j).card:ℝ) := by
    rw [cast]; dsimp only [cell,eps,tick] at *; push_cast at *; linarith only [start,stop,order,lower]
  have highR : 708*((cell i j).card:ℝ) ≤ (((j-i)*tick:ℕ):ℝ) := by
    rw [cast]; dsimp only [cell,eps,tick] at *; push_cast at *; linarith only [start,stop,order,upper]
  exact ⟨Nat.div_le_of_le_mul (by exact_mod_cast lowR),
    (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm _ 708] using
      (show 708*(cell i j).card ≤ (j-i)*tick by exact_mod_cast highR))⟩

private theorem cell_data {i j p : ℕ} (m : p∈cell i j) (lo : 512 ≤ i) (hi : j ≤ 1024) :
    p∈primes ∧ i*tick<p ∧ p ≤ j*tick := by
  obtain ⟨pp,_,pl,ph⟩ := mem_segment.mp m
  have a : i*tick<p := by exact_mod_cast pl
  have b : p ≤ j*tick := by exact_mod_cast ph
  have lower : X ≤ p := (by decide +kernel : X=512*tick) ▸ (Nat.mul_le_mul_right tick lo).trans a.le
  have top := b.trans (Nat.mul_le_mul_right tick hi)
  have ne : p≠2^1024 := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 1024) (h ▸ pp)
  have upper : p<2*X := (by decide +kernel : 2*X=2^1024) ▸
    lt_of_le_of_ne (top.trans (by decide +kernel : 1024*tick ≤ 2^1024)) ne
  rw [primes]
  exact ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨lower,upper⟩,pp⟩,a,b⟩

private theorem prime_data {p : ℕ} (pm : p∈primes) : p.Prime ∧ X<p ∧ p ≤ U := by
  rw [primes,mem_filter,mem_Ico] at pm
  have ne : p≠X := fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 1023) (h ▸ pm.2)
  exact ⟨pm.2,lt_of_le_of_ne pm.1.1 ne.symm,pm.1.2.le.trans (by decide +kernel)⟩

/-- Two coordinates in the upper square, and the two orderings of a
disjoint rectangle below that square, are all eligible. -/
private theorem denominator_lower (A : RangeTable) : 2^2025<eligible.card := by
  let H := cell 725 1024
  let L := cell 608 725
  let R := cell 864 1024
  have hH {p : ℕ} (pm : p∈H) := cell_data pm (by decide) (by decide)
  have hL {p : ℕ} (pm : p∈L) := cell_data pm (by decide) (by decide)
  have hR {p : ℕ} (pm : p∈R) := cell_data pm (by decide) (by decide)
  have cover : H.offDiag ∪ (L ×ˢ R) ∪ (R ×ˢ L) ⊆ ordered (fun _ => True) := by
    rintro ⟨p,q⟩ hm
    rcases mem_union.mp hm with old|rl
    · rcases mem_union.mp old with hh|lr
      · obtain ⟨pm,qm,ne⟩ := mem_offDiag.mp hh
        exact mem_ordered.mpr ⟨(hH pm).1,(hH qm).1,ne,
          (by decide +kernel : 2*X^2 ≤ (725*tick)^2).trans
            (by simpa [sq] using Nat.mul_le_mul (hH pm).2.1.le (hH qm).2.1.le),trivial⟩
      · obtain ⟨pm,qm⟩ := mem_product.mp lr
        exact mem_ordered.mpr ⟨(hL pm).1,(hR qm).1,by have := (hL pm).2.2; have := (hR qm).2.1; omega,
          (by decide +kernel : 2*X^2 ≤ 608*tick*(864*tick)).trans
            (Nat.mul_le_mul (hL pm).2.1.le (hR qm).2.1.le),trivial⟩
    · obtain ⟨pm,qm⟩ := mem_product.mp rl
      exact mem_ordered.mpr ⟨(hR pm).1,(hL qm).1,by have := (hL qm).2.2; have := (hR pm).2.1; omega,
        (by decide +kernel : 2*X^2 ≤ 864*tick*(608*tick)).trans
          (Nat.mul_le_mul (hR pm).2.1.le (hL qm).2.1.le),trivial⟩
  have disjoint₁ : Disjoint H.offDiag (L ×ˢ R) := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ hh lr
    exact (not_lt_of_ge (hL (mem_product.mp lr).1).2.2) (hH (mem_offDiag.mp hh).1).2.1
  have disjoint₂ : Disjoint (H.offDiag ∪ (L ×ˢ R)) (R ×ˢ L) := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ old rl
    have top := (hL (mem_product.mp rl).2).2.2
    rcases mem_union.mp old with hh|lr
    · exact (not_lt_of_ge top) (hH (mem_offDiag.mp hh).2.1).2.1
    · have := (hR (mem_product.mp lr).2).2.1
      omega
  have mass := card_le_card cover
  rw [card_union_of_disjoint disjoint₂,card_union_of_disjoint disjoint₁,offDiag_card,
    card_product,card_product,two_orders,←eligible,←Nat.mul_sub_one] at mass
  have a := (cells (i:=725) (j:=1024) A (by decide) (by decide) (by decide)).1
  have b := (cells (i:=608) (j:=725) A (by decide) (by decide) (by decide)).1
  have c := (cells (i:=864) (j:=1024) A (by decide) (by decide) (by decide)).1
  have min := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul a (Nat.sub_le_sub_right a 1))
    (Nat.mul_le_mul b c)) (Nat.mul_le_mul c b)
  have sufficient : 2*2^2025<low 725 1024*(low 725 1024-1)+low 608 725*low 864 1024+
      low 864 1024*low 608 725 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left (sufficient.trans_le (min.trans mass))

/-- Both orderings of every eligible pair lie in the full prime square.
The square with both primes below 5U/8 is disjoint from those orderings. -/
private theorem denominator_upper (A : RangeTable) : eligible.card<2^2026 := by
  let B := cell 512 640
  let P := cell 512 1024
  have sub {p : ℕ} (pm : p∈primes) : p∈P := by
    obtain ⟨pr,pl,ph⟩ := prime_data pm
    exact mem_segment.mpr ⟨pr,ph,by exact_mod_cast (show 512*tick<p from pl),
      by exact_mod_cast (show p ≤ 1024*tick from ph)⟩
  have total : ordered (fun _ => True) ∪ (B ×ˢ B) ⊆ P ×ˢ P := by
    rintro ⟨p,q⟩ m
    rcases mem_union.mp m with ordered|bb
    · obtain ⟨pm,qm,_⟩ := mem_ordered.mp ordered
      exact mem_product.mpr ⟨sub pm,sub qm⟩
    · obtain ⟨pm,qm⟩ := mem_product.mp bb
      exact mem_product.mpr ⟨sub (cell_data pm (by decide) (by decide)).1,
        sub (cell_data qm (by decide) (by decide)).1⟩
  have disjoint : Disjoint (ordered (fun _ => True)) (B ×ˢ B) := by
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ hm bb
    obtain ⟨pm,qm⟩ := mem_product.mp bb
    have size := Nat.mul_le_mul (cell_data pm (by decide) (by decide)).2.2
      (cell_data qm (by decide) (by decide)).2.2
    exact (not_lt_of_ge (mem_ordered.mp hm).2.2.2.1) (size.trans_lt (by decide +kernel))
  have mass := card_le_card total
  rw [card_union_of_disjoint disjoint,two_orders,←eligible,card_product,card_product] at mass
  have h₁ := (cells (i:=512) (j:=640) A (by decide) (by decide) (by decide)).1
  have h₂ := (cells (i:=512) (j:=1024) A (by decide) (by decide) (by decide)).2
  have upper := (Nat.add_le_add_left (Nat.mul_le_mul h₁ h₁) _).trans (mass.trans (Nat.mul_le_mul h₂ h₂))
  have arithmetic : high 512 1024*high 512 1024 < 2*2^2026+low 512 640*low 512 640 := by decide +kernel
  omega

/-- Absolute size of the common denominator under the single published
estimate used for the ratio bands. -/
theorem eligible_size (A : RangeTable) : 2^2025<eligible.card ∧ eligible.card<2^2026 :=
  ⟨denominator_lower A,denominator_upper A⟩

private theorem factor_box {p q w : ℕ} (hit : (p,q)∈hits w) (small : radius w ≤ 1/1024) :
    p∈cell 588 684 ∧ q∈primes := by
  obtain ⟨el,lo,hi⟩ := mem_hits.mp hit
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,cut,_⟩ := mem_ordered.mp el.1
  obtain ⟨pp,_,ph⟩ := prime_data pm
  have pp' : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have lower := (le_div_iff₀ pp').mp lo
  have upper := (div_le_iff₀ pp').mp hi
  have tiny := mul_le_mul_of_nonneg_right small pp'.le
  have qcap : (q:ℝ) ≤ (2:ℝ)^1024 := by exact_mod_cast (prime_data qm).2.2
  have right : (p:ℝ) ≤ 684*((2:ℝ)^1014) := by linarith only [lower,tiny,qcap]
  have area : (2:ℝ)^2047 ≤ (p:ℝ)*q := by exact_mod_cast (show 2^2047 ≤ p*q from cut)
  have left : 588*((2:ℝ)^1014)<p := by
    by_contra! bad
    have qbound : (q:ℝ) ≤ 888*2^1014 := by linarith only [upper,tiny,bad]
    have prod := mul_le_mul bad qbound (Nat.cast_nonneg q) (by positivity)
    have ne : ¬(2:ℝ)^2047 ≤ (588*2^1014)*(888*2^1014) := by norm_num
    exact ne (area.trans prod)
  exact ⟨mem_segment.mpr ⟨pp,ph,by exact_mod_cast left,by exact_mod_cast right⟩,qm⟩

private noncomputable abbrev row (p w : ℕ) := primes.filter fun q : ℕ =>
  (q:ℝ)/p∈Set.Icc (3/2-radius w) (3/2+radius w)

private theorem row_price (A : RangeTable) {w e p : ℕ} (he : e=33 ∨ e=38)
    (rwgt : radius w=1/(2:ℝ)^e) (pm : p∈cell 588 684) :
    286*2^e*(row p w).card ≤ U := by
  rcases (row p w).eq_empty_or_nonempty with empty|has
  · simp [empty]
  obtain ⟨pp,pl,ph⟩ := cell_data pm (by decide) (by decide)
  have pp' : (0:ℝ)<p := by exact_mod_cast (prime_data pp).1.pos
  have pl' : 588*((2:ℝ)^1014)<p := by exact_mod_cast pl
  have ph' : (p:ℝ) ≤ 684*((2:ℝ)^1014) := by exact_mod_cast ph
  let x := (3/2-radius w)*(p:ℝ)-1
  let y := min ((2:ℝ)^1024) ((3/2+radius w)*(p:ℝ))
  have sub : row p w ⊆ segment x y := by
    intro q qm
    obtain ⟨prime,lo,hi⟩ := mem_filter.mp qm
    obtain ⟨pr,_,top⟩ := prime_data prime
    exact mem_segment.mpr ⟨pr,top,by
      have := (le_div_iff₀ pp').mp lo
      dsimp [x]; linarith only [this],
      le_min (by exact_mod_cast top) ((div_le_iff₀ pp').mp hi)⟩
  have small : radius w ≤ 1/1024 := by rcases he with rfl|rfl <;> rw [rwgt] <;> norm_num
  have smallp := mul_le_mul_of_nonneg_right small pp'.le
  have start : (2:ℝ)^1023 ≤ x := by dsimp [x]; linarith only [pl',smallp]
  have ord : x ≤ y := by
    obtain ⟨q,qm⟩ := has
    exact (segment_spec (sub qm)).2.1.le.trans (segment_spec (sub qm)).2.2
  have top : y ≤ (2:ℝ)^1024 := min_le_left ..
  have weight := segment_upper A start ord top
  have card : ((row p w).card:ℝ) ≤ (segment x y).card := by exact_mod_cast card_le_card sub
  have gap : y-x ≤ 2*radius w*p+1 := by
    have b : y ≤ (3/2+radius w)*(p:ℝ) := min_le_right ..
    dsimp only [x]; linarith only [b]
  have xu := ord.trans top
  suffices 286*(2:ℝ)^e*((row p w).card:ℝ) ≤ (2:ℝ)^1024 by exact_mod_cast this
  rcases he with rfl|rfl <;> rw [rwgt] at gap <;> dsimp only [eps] at weight <;>
    linarith only [weight,card,gap,top,xu,ph']

private theorem total_price (A : RangeTable) {w e : ℕ} (he : e=33 ∨ e=38)
    (rwgt : radius w=1/(2:ℝ)^e) :
    (hits w).card ≤ high 588 684*(U/(286*2^e)) := by
  let P := cell 588 684
  have small : radius w ≤ 1/1024 := by rcases he with rfl|rfl <;> rw [rwgt] <;> norm_num
  have cover : hits w ⊆ P.biUnion (fun p => (row p w).image fun q => (p,q)) := by
    rintro ⟨p,q⟩ hm
    obtain ⟨pm,qm⟩ := factor_box hm small
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_filter.mpr ⟨qm,(mem_hits.mp hm).2⟩ : q∈row p w)⟩
  have each (p : ℕ) (pm : p∈P) : (row p w).card ≤ U/(286*2^e) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa only [Nat.mul_comm _ (286*2^e)] using row_price A he rwgt pm)
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ _ (fun p pm => card_image_le.trans (each p pm))).trans
    (Nat.mul_le_mul_right _ (cells (i:=588) (j:=684) A (by decide) (by decide) (by decide)).2))

/-- For a uniformly selected eligible pair, the smaller band's share is
strictly between 2⁻⁴³ and 2⁻³⁶, and the larger band's share is strictly
between 2⁻³⁶ and 2⁻³¹. -/
theorem frequency (A : RangeTable) :
    (eligible.card<2^43*(hits (2^467)).card ∧ 2^36*(hits (2^467)).card<eligible.card) ∧
    (eligible.card<2^36*(hits (2^472)).card ∧ 2^31*(hits (2^472)).card<eligible.card) := by
  obtain ⟨narrow,wide⟩ := population (table14_of_range A)
  obtain ⟨denLow,denHigh⟩ := eligible_size A
  have n := total_price A (Or.inr rfl : 38=33 ∨ 38=38)
    (show radius (2^467)=1/(2:ℝ)^38 by norm_num [radius])
  have w := total_price A (Or.inl rfl : 33=33 ∨ 33=38)
    (show radius (2^472)=1/(2:ℝ)^33 by norm_num [radius])
  refine ⟨⟨denHigh.trans_le ?_,(Nat.mul_le_mul_left (2^36) n).trans_lt ?_⟩,
    ⟨denHigh.trans_le ?_,(Nat.mul_le_mul_left (2^31) w).trans_lt ?_⟩⟩
  · exact (by decide +kernel : 2^2026=2^43*2^1983).trans_le (Nat.mul_le_mul_left _ narrow.le)
  · exact (by decide +kernel : 2^36*(high 588 684*(U/(286*2^38))) ≤ 2^2025).trans_lt denLow
  · exact (by decide +kernel : 2^2026=2^36*2^1990).trans_le (Nat.mul_le_mul_left _ wide.le)
  · exact (by decide +kernel : 2^31*(high 588 684*(U/(286*2^33))) ≤ 2^2025).trans_lt denLow

end PrimeFactors.FixedRatioBandPopulationShare
