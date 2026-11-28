import PrimeFactors.QuotientStripLowWordAdvice
import PrimeFactors.MonotoneClosePrimeLower

/-!
# Constant intervals for the hidden factor ratio

The interval next to one gives a fully specified baseline on the same prime
population and at the same precision as the suffix predictions. A second
baseline selects the most populated dyadic interval in the whole population.
Its existence proof leaves the numerical bin index unspecified.
-/

namespace PrimeFactors.QuotientStripRatioBaseline

open Finset MixedPrefixSample
open scoped Classical
open private PrimeFactors.FirstSumMenuPopulation.upper_data
  PrimeFactors.FirstSumMenuPopulation.collision_count
  PrimeFactors.FirstSumMenuPopulation.prime_pairs from PrimeFactors.FirstSumMenuPopulation
open private PrimeFactors.MonotoneClosePrimeLower.prime_ratio from PrimeFactors.MonotoneClosePrimeLower

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] primes upperPrimes eligible sample

/-- A prediction fixed across all products, with both interval endpoints included. -/
noncomputable def constant (l : ℝ) := QuotientStripLowWordAdvice.hits 0 (fun _ => l)

private theorem mem_constant {p q : ℕ} {l : ℝ} : (p,q)∈constant l ↔
    (p,q)∈eligible ∧ l≤(q:ℝ)/p ∧ (q:ℝ)/p≤l+1/(2:ℝ)^683 := Finset.mem_filter

attribute [local irreducible] constant

private def W : ℕ := 2^340
private def origin : ℕ := 283*X/200
private def bins : ℕ := (2*X-origin+W-1)/W

private theorem first_bin {p q : ℕ} (hp : p∈upperPrimes) (hq : q∈upperPrimes)
    (order : p<q) (close : q<p+W) : (p,q)∈constant 1 := by
  obtain ⟨pm,pl,_,pp,_,ph⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  obtain ⟨qm,_,_,_,_,qh⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hq
  have size : 2*X^2≤p*q := by nlinarith only [Nat.mul_le_mul ph qh,Nat.zero_le (X*X)]
  have member : (p,q)∈eligible := by
    rw [eligible,sample,mem_filter]
    exact ⟨mem_ordered.mpr ⟨pm,qm,order.ne,size,trivial⟩,order⟩
  have pos : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have scale : W*2^683≤p := (by decide +kernel : W*2^683=X) ▸ pl
  have price : (W:ℝ)*(2:ℝ)^683≤p := by exact_mod_cast scale
  have paid : (W:ℝ)≤(p:ℝ)/2^683 := (le_div_iff₀ (by positivity)).mpr price
  have cap : (q:ℝ)≤p+W := by exact_mod_cast close.le
  exact mem_constant.mpr ⟨member,(le_div_iff₀ pos).mpr (by simpa using (show (p:ℝ)≤q by exact_mod_cast order.le)),
    (div_le_iff₀ pos).mpr (by linarith only [cap,paid])⟩

private theorem collision : upperPrimes.card^2≤bins*(2*(constant 1).card+upperPrimes.card) := by
  classical
  let key (p : ℕ) := (p-origin)/W
  let pairs := (upperPrimes ×ˢ upperPrimes).filter fun z => key z.1=key z.2
  have wp : 0<W := by decide +kernel
  have start {p : ℕ} (pm : p∈upperPrimes) : origin≤p := by
    obtain ⟨_,_,_,_,_,high⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data pm
    exact (Nat.div_le_div_right high).trans_eq (Nat.mul_div_cancel_left p (by decide : 0<200))
  have maps (p : ℕ) (pm : p∈upperPrimes) : key p<bins := by
    have top := (PrimeFactors.FirstSumMenuPopulation.upper_data pm).2.2.1
    have amount : 2*X≤origin+bins*W := by decide +kernel
    exact (Nat.div_lt_iff_lt_mul wp).mpr (by have := start pm; omega)
  have energy := PrimeFactors.FirstSumMenuPopulation.collision_count upperPrimes key bins maps
  have near {p q : ℕ} (pm : p∈upperPrimes) (qm : q∈upperPrimes) (eq : key p=key q) : q<p+W := by
    have left := Nat.mul_div_le (p-origin) W
    have right := Nat.lt_mul_div_succ (q-origin) wp
    change (p-origin)/W=(q-origin)/W at eq
    rw [←eq,Nat.mul_add,Nat.mul_one] at right
    have := start pm
    have := start qm
    omega
  have cover : pairs⊆(constant 1 ∪ (constant 1).image Prod.swap) ∪ upperPrimes.diag := by
    rintro ⟨p,q⟩ member
    obtain ⟨both,same⟩ := mem_filter.mp member
    obtain ⟨pm,qm⟩ := mem_product.mp both
    rcases lt_trichotomy p q with lt|eq|gt
    · exact mem_union_left _ (mem_union_left _ (first_bin pm qm lt (near pm qm same)))
    · exact mem_union_right _ (mem_diag.mpr ⟨pm,eq⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(q,p),first_bin qm pm gt (near qm pm same.symm),rfl⟩))
  have bound := (card_le_card cover).trans (card_union_le ..)
  have both := (card_union_le (constant 1) ((constant 1).image Prod.swap)).trans
    (Nat.add_le_add_left card_image_le _)
  rw [diag_card] at bound
  exact energy.trans (Nat.mul_le_mul_left bins (by change pairs.card≤_; omega))

/-- The explicitly chosen interval [1,1+2⁻⁶⁸³] hits more than one in
24·2⁶⁸³ eligible pairs. All collisions used here come from width-2³⁴⁰
bins wholly covering the upper-prime set. -/
theorem near_one : eligible.card < (24*2^683)*(constant 1).card := by
  have many : 1000*bins≤upperPrimes.card := by
    have count := ChebyshevPrimeSample.prime_count
    change 11*X<35500*(upperPrimes.card-1) at count
    have room : 35500*(1000*bins)≤11*X := by decide +kernel
    omega
  have combine (H P C T B : ℕ) (mass : H^2≤B*(2*T+H)) (lots : 1000*B≤H)
      (marg : 100*P<631*H) (pairs : 2*C≤P^2) : C<(40*B)*T := by
    have diag := Nat.mul_le_mul_right H lots
    have cap : 999*H^2≤2000*B*T := by nlinarith only [mass,diag]
    have sq := Nat.pow_lt_pow_left marg (by decide : 2≠0)
    nlinarith only [pairs,sq,cap,Nat.zero_le (B*T)]
  have count := combine _ _ _ _ _ collision many PrimeFactors.MonotoneClosePrimeLower.prime_ratio PrimeFactors.FirstSumMenuPopulation.prime_pairs
  exact count.trans_le (Nat.mul_le_mul_right _ (by decide +kernel))

private theorem dyadic_cover {T : ℕ} (tp : 0<T) {s : ℝ} (lo : 1≤s) (hi : s<2) :
    ∃ i<T, 1+(i:ℝ)/T≤s ∧ s≤(1+(i:ℝ)/T)+1/T := by
  let x := (s-1)*(T:ℝ)
  have pos : 0<(T:ℝ) := by exact_mod_cast tp
  have xn : 0≤x := mul_nonneg (by linarith only [lo]) pos.le
  have xl : x<T := by dsimp [x]; nlinarith only [mul_pos (sub_pos.mpr hi) pos]
  have low := Nat.floor_le xn
  have high := Nat.lt_floor_add_one x
  have index : ⌊x⌋₊<T := by exact_mod_cast low.trans_lt xl
  refine ⟨⌊x⌋₊,index,?_,?_⟩
  · have below := (div_le_iff₀ pos).mpr low
    change (⌊x⌋₊:ℝ)/T≤s-1 at below
    linarith only [below]
  · have upper := (le_div_iff₀ pos).mpr high.le
    change s-1≤((⌊x⌋₊:ℝ)+1)/T at upper
    rw [add_div] at upper
    linarith only [upper]

private theorem ratio_range {p q : ℕ} (ok : (p,q)∈eligible) : 1≤(q:ℝ)/p ∧ (q:ℝ)/p<2 := by
  rw [eligible,sample,mem_filter] at ok
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp ok.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have pos : 0<(p:ℝ) := by exact_mod_cast pm.2.pos
  have upper : q<2*p := qm.1.2.trans_le (Nat.mul_le_mul_left _ pm.1.1)
  exact ⟨(le_div_iff₀ pos).mpr (by simpa using (show (p:ℝ)≤q by exact_mod_cast ok.2.le)),
    (div_lt_iff₀ pos).mpr (by exact_mod_cast upper)⟩

private theorem best_cover {α : Type*} [DecidableEq α] (S : Finset α) (menu : ℕ→Finset α) {T : ℕ}
    (tp : 0<T) (cover : ∀ z∈S, ∃ i<T, z∈menu i) :
    ∃ i<T, S.card≤T*(menu i).card ∧ ∀ j<T, (menu j).card≤(menu i).card := by
  classical
  have nonempty : (range T).Nonempty := ⟨0,mem_range.mpr tp⟩
  obtain ⟨i,im,best⟩ := (range T).exists_max_image (fun j => (menu j).card) nonempty
  have sub : S⊆(range T).biUnion menu := by
    intro z zm
    obtain ⟨j,jl,hit⟩ := cover z zm
    exact mem_biUnion.mpr ⟨j,mem_range.mpr jl,hit⟩
  have size := (card_le_card sub).trans (card_biUnion_le_card_mul (range T) menu (menu i).card
    (fun j jm => best j jm))
  exact ⟨i,mem_range.mp im,(card_range T) ▸ size,fun j jh => best j (mem_range.mpr jh)⟩

/-- The most populated constant dyadic interval succeeds on at least one in
2⁶⁸³ eligible pairs. The index is chosen from the whole population and its
numeric value is unspecified. -/
theorem best_dyadic :
    ∃ i < (2:ℕ)^683, let l := 1+(i:ℝ)/(2:ℝ)^683
      eligible.card≤2^683*(constant l).card ∧ ∀ j < (2:ℕ)^683,
        (constant (1+(j:ℝ)/(2:ℝ)^683)).card≤(constant l).card := by
  apply best_cover eligible (fun i => constant (1+(i:ℝ)/(2:ℝ)^683)) (by positivity)
  rintro ⟨p,q⟩ ok
  obtain ⟨lo,hi⟩ := ratio_range ok
  obtain ⟨i,small,hit⟩ := dyadic_cover (T:=2^683) (by positivity) lo hi
  exact ⟨i,small,mem_constant.mpr ⟨ok,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hit⟩⟩

private theorem compare_counts {a b k s c E : ℕ} (bound : (a*b)*s<(k*a)*E)
    (base : E≤b*c) : s<k*c := by
  apply Nat.lt_of_mul_lt_mul_left (a:=a*b)
  calc (a*b)*s < (k*a)*E := bound
       _ ≤ (k*a)*(b*c) := Nat.mul_le_mul_left _ base
       _ = (a*b)*(k*c) := by ac_rfl

/-- One fixed dyadic interval suffices for this comparison with every table
reading at most 341 trailing bits, regardless of how its endpoints are chosen. -/
theorem suffix_vs_fixed :
    ∃ i < (2:ℕ)^683, ∀ e≤341, ∀ g : ℕ→ℝ,
      (QuotientStripLowWordAdvice.hits e g).card <
        41056*(constant (1+(i:ℝ)/(2:ℝ)^683)).card := by
  obtain ⟨i,ih,baseline,_⟩ := best_dyadic
  refine ⟨i,ih,?_⟩
  intro e depth g
  have bound := QuotientStripLowWordAdvice.fraction (f:=340) g depth (by decide)
  rw [show X=(2:ℕ)^340*2^683 by decide +kernel] at bound
  exact compare_counts bound baseline

end PrimeFactors.QuotientStripRatioBaseline
