import PrimeFactors.FixedRatioPrimePartnerCap
import PrimeFactors.QuotientStripEarlyPrimeUpper
import PrimeFactors.QuotientStripReflectionHalo

/-! Elementary prime partner counts for fixed finite covers. -/
namespace PrimeFactors.FixedRatioFamilySieve
open Finset MixedPrefixSample
open private PrimeFactors.FixedRatioPrimePartnerCap.unit_upper
  PrimeFactors.FixedRatioPrimePartnerCap.wheel_spec from PrimeFactors.FixedRatioPrimePartnerCap
open scoped Classical
attribute [local irreducible] primes eligible
set_option exponentiation.threshold 4096
set_option maxRecDepth 8000

theorem single {p : ℕ} (pp : 0<p) {l h : ℝ} (ord : l≤h) (S : Finset ℕ)
    (members : ∀ q∈S, q∈primes ∧ (q:ℝ)/p∈Set.Icc l h) :
    (S.card:ℝ)≤((p:ℝ)*(h-l)+1)/11+2^323 := by
  let W := quotientBudgetWheel 463
  obtain ⟨wp,ratio,upper⟩ : 0<W ∧ 11*W.totient<W ∧ W<2^641 :=
    PrimeFactors.FixedRatioPrimePartnerCap.wheel_spec
  rcases S.eq_empty_or_nonempty with emp|ne
  · rw [emp,card_empty,Nat.cast_zero]; have nn := sub_nonneg.mpr ord; positivity
  let a := S.min' ne
  let b := S.max' ne
  let n := a-1
  let y := b-a+1
  obtain ⟨ap,alo,_⟩ := members a (min'_mem _ _)
  obtain ⟨_,_,bhi⟩ := members b (max'_mem _ _)
  rw [primes,mem_filter] at ap
  have apos := ap.2.pos
  have ord' : a≤b := min'_le _ _ (max'_mem _ _)
  have pos : (0:ℝ)<p := by exact_mod_cast pp
  have width : (y:ℝ)≤p*(h-l)+1 := by
    dsimp only [y]
    rw [Nat.cast_add_one,Nat.cast_sub ord']
    linarith only [(le_div_iff₀ pos).mp alo,(div_le_iff₀ pos).mp bhi]
  have sub : S⊆(Ioc n (n+y)).filter (·.Coprime W) := by
    intro q qm
    have m := (members q qm).1
    rw [primes,mem_filter,mem_Ico] at m
    have big := upper.trans_le ((by decide +kernel : (2:ℕ)^641≤X).trans m.1.1)
    have lo : a≤q := min'_le _ _ qm
    have hi : q≤b := le_max' _ _ qm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ?_,m.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt wp big)⟩
    dsimp only [n,y]; omega
  have den : 0<(W:ℝ) := by exact_mod_cast wp
  have frac : (W.totient:ℝ)/W≤1/11 := by
    apply (div_le_iff₀ den).mpr
    have rat : 11*(W.totient:ℝ)<W := by exact_mod_cast ratio
    linarith only [rat]
  have root : Real.sqrt W≤(2:ℝ)^321 := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have small : (W:ℝ)<2^641 := by exact_mod_cast upper
    exact small.le.trans (by norm_num)
  have mass : (S.card:ℝ)≤((Ioc n (n+y)).filter (·.Coprime W)).card := by exact_mod_cast card_le_card sub
  have est := PrimeFactors.FixedRatioPrimePartnerCap.unit_upper n y wp
  rw [mul_div_assoc] at est
  have sum := (mass.trans est).trans (add_le_add
    (mul_le_mul_of_nonneg_left frac (Nat.cast_nonneg y)) (mul_le_mul_of_nonneg_left root (by norm_num)))
  linarith only [sum,width]

noncomputable def bandHits {ι : Type*} (J : Finset ι) (l h : ι→ℝ) : Finset (ℕ×ℕ) :=
  eligible.filter fun t => ∃ i∈J, (t.2:ℝ)/t.1∈Set.Icc (l i) (h i)

theorem family {ι : Type*} (J : Finset ι) (l h : ι→ℝ) (ord : ∀ i∈J, l i≤h i) :
    ((bandHits J l h).card:ℝ)≤primes.card*
      ((2*(X:ℝ)*(∑ i∈J, (h i-l i))+J.card)/11+J.card*2^323) := by
  let Q (p : ℕ) (i : ι) := primes.filter fun q : ℕ => (q:ℝ)/p∈Set.Icc (l i) (h i)
  let choices p := J.biUnion (Q p)
  let S p := (choices p).image (fun q => (p,q))
  have sub : bandHits J l h⊆primes.biUnion S := by
    rintro ⟨p,q⟩ member
    rw [bandHits,mem_filter] at member
    obtain ⟨el,i,im,r⟩ := member
    rw [eligible,sample,mem_filter] at el
    obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp el.1
    exact mem_biUnion.mpr ⟨p,pm,mem_image_of_mem _ (mem_biUnion.mpr
      ⟨i,im,mem_filter.mpr ⟨qm,r⟩⟩ : q∈choices p)⟩
  let H := (2*(X:ℝ)*(∑ i∈J, (h i-l i))+J.card)/11+J.card*2^323
  have per (p : ℕ) (pm : p∈primes) : ((S p).card:ℝ)≤H := by
    rw [primes,mem_filter,mem_Ico] at pm
    have pc : (p:ℝ)≤2*X := by exact_mod_cast pm.1.2.le
    have each (i : ι) (im : i∈J) : ((Q p i).card:ℝ)≤(2*(X:ℝ)*(h i-l i)+1)/11+2^323 := by
      have s := single pm.2.pos (ord i im) (Q p i) (fun q qm => mem_filter.mp qm)
      have t := mul_le_mul_of_nonneg_right pc (sub_nonneg.mpr (ord i im))
      linarith only [s,t]
    have count : (S p).card≤∑ i∈J,(Q p i).card := card_image_le.trans card_biUnion_le
    have rc : ((S p).card:ℝ)≤∑ i∈J,((Q p i).card:ℝ) := by exact_mod_cast count
    exact (rc.trans (sum_le_sum each)).trans_eq (by
      simp only [H, sum_add_distrib, ←sum_div, sum_const, nsmul_eq_mul, mul_one, ←mul_sum])
  have total : (bandHits J l h).card≤∑p∈primes,(S p).card := (card_le_card sub).trans card_biUnion_le
  have rc : ((bandHits J l h).card:ℝ)≤∑p∈primes,((S p).card:ℝ) := by exact_mod_cast total
  simpa only [sum_const,nsmul_eq_mul] using (rc.trans (sum_le_sum per))

open QuotientStripEarlyCoverage
open QuotientStripEarlyPrimePopulation (hits order radius)
attribute [local irreducible] hits rows bandHits

private theorem early_eq : bandHits (rows order) (left radius) (right radius)=hits := by
  ext t
  rw [bandHits,mem_filter,QuotientStripEarlyPrimePopulation.mem_hits]

private theorem sum_width (J : Finset QuotientStripRatioBins.Pair) :
    (∑ i∈J,(right radius i-left radius i))=J.card*(2*radius) := by
  simp only [right,left,show ∀ x : ℝ, x+radius-(x-radius)=2*radius by intro x; ring,
    sum_const,nsmul_eq_mul]

private theorem family_size : (rows order).card≤121*2^121 := by
  have b := (population (B:=order) (by decide +kernel)).2
  have sq : order^2=2*(121*2^121) := by decide +kernel
  rw [sq] at b
  omega

private theorem family_cap (j : ℝ) (vol : j≤121*2^121) :
    (2*(X:ℝ)*(j*(2*radius))+j)/11+j*2^323 ≤ 17*(2:ℝ)^666 := by
  dsimp [X,radius]
  linarith only [vol]

private theorem family_normalize (n m t : ℕ) (nrm : X*m<41056*t)
    (cc : (n:ℝ)≤(m:ℝ)*(17*2^666)) : 4*(2^337*n)<3*t := by
  change 2^1023*m<41056*t at nrm
  have nr : (2:ℝ)^1023*m<41056*t := by exact_mod_cast nrm
  exact_mod_cast (show 4*((2:ℝ)^337*n)<3*t by linarith only [nr,cc])

private theorem early_count : (hits.card:ℝ)≤(primes.card:ℝ)*(17*2^666) := by
  have rpos : 0≤radius := by norm_num [radius]
  have f := family (rows order) (left radius) (right radius) (fun i _ => by
    unfold left right
    linarith only [rpos])
  rw [early_eq,sum_width] at f
  have sizeR : ((rows order).card:ℝ)≤((121*2^121:ℕ):ℝ) := Nat.cast_le.mpr family_size
  have cap := family_cap _ (sizeR.trans_eq (by norm_num))
  exact f.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))

theorem early_slack : 4*(2^337*hits.card)<3*eligible.card :=
  family_normalize hits.card primes.card eligible.card SquareRootPhasePopulation.marginal early_count

theorem early : 2^337*hits.card<eligible.card := by
  have h := early_slack
  omega

/-- An oriented genuine sum may have a second real witness outside the hit
band. The existing bound on the reflected excess fits within the slack. -/
theorem genuine : 2^337*QuotientStripReflectionHalo.genuine.card<eligible.card := by
  let G := QuotientStripReflectionHalo.genuine
  have sub : G⊆hits ∪ (G \ hits) := by intro t inc; by_cases m : t∈hits <;> simp [m,inc]
  have n := (card_le_card sub).trans (card_union_le ..)
  have b := Nat.mul_le_mul_left (4*2^337) n
  have extra : 2^814*(G \ hits).card<eligible.card := QuotientStripReflectionHalo.genuine_excess
  have sm := (Nat.mul_le_mul_right (G \ hits).card (by decide +kernel : 4*2^337≤2^814)).trans_lt extra
  have h := early_slack
  change 2^337*G.card<eligible.card
  omega

end PrimeFactors.FixedRatioFamilySieve
