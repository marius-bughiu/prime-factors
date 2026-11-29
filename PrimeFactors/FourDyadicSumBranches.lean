import PrimeFactors.DyadicSumGuessPopulation
import PrimeFactors.PrimePowerSumCollisions

/-! # Four possible sum readings within one long product suffix

At a unit product equal to one modulo eight, a fixed product modulo 32
leaves four equiprobable sums modulo 32 in the unit model. The equal counts
persist in each finer product class. The prime population transfer is
conditional on the explicit endpoint estimates at the finer modulus. -/

namespace PrimeFactors.FourDyadicSumBranches

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Finset DyadicSumGuessPopulation
open private PrimeFactors.DyadicSumGuessPopulation.twice PrimeFactors.DyadicSumGuessPopulation.w
  from PrimeFactors.DyadicSumGuessPopulation
open private PrimeFactors.PrimePowerSumCollisions.card_lift from PrimeFactors.PrimePowerSumCollisions
open private PrimeFactors.FiveSquareAllPrimeRanks.average_eq from PrimeFactors.FiveSquareAllPrimeRanks
open private PrimeFactors.QuarticLocalPopulation.relative from PrimeFactors.QuarticLocalPopulation

abbrev U (e : ℕ) := (ZMod (2^e))ˣ
private abbrev base := U 5

private def sumAt {e : ℕ} (r a : U e) := a.val+(a⁻¹*r).val

/-- Sum remainders obtained by ranging the first unit over its sixteen values. -/
noncomputable def menu (r : base) := univ.image (sumAt r)

set_option maxRecDepth 10000 in
private theorem small_model : ∀ r : base, r.val.val%8=1 →
    (menu r).card=4 ∧ ∀ s : ZMod 32,
    (univ.filter (fun a : base => sumAt r a=s)).card = if s∈menu r then 4 else 0 := by
  decide +kernel

variable {e : ℕ}

private abbrev project (d : 5≤e) := ZMod.unitsMap (pow_dvd_pow 2 d)
private abbrev red (d : 5≤e) := ZMod.castHom (pow_dvd_pow 2 d) (ZMod 32)

private theorem project_sum (d : 5≤e) (r a : U e) :
    red d (sumAt r a)=sumAt (project d r) (project d a) := by
  rw [sumAt,map_add]
  change (project d a).val+(project d (a⁻¹*r)).val=_
  rw [map_mul,map_inv]; rfl

/-- A fixed public product allows four different low sums regardless of the
length of the finer product suffix, with equally many modular pairs per sum. -/
theorem fiber (d : 5≤e) (r : U e) (gate : (project d r).val.val%8=1) (s : ZMod 32) :
    (menu (project d r)).card=4 ∧
    (univ.filter (fun a : U e => red d (sumAt r a)=s)).card =
      if s∈menu (project d r) then 4*2^(e-5) else 0 := by
  obtain ⟨size,row⟩ := small_model _ gate
  refine ⟨size,?_⟩
  let C := univ.filter fun a : base => sumAt (project d r) a=s
  have eq : univ.filter (fun a : U e => red d (sumAt r a)=s) =
      univ.filter (fun a => project d a∈C) := by
    ext a; simp only [C,mem_filter,mem_univ,true_and,project_sum]
  rw [eq,←sum_card_fiberwise_eq_card_filter]
  simp only [project,PrimeFactors.PrimePowerSumCollisions.card_lift (by decide : 0<5) d,
    sum_const,smul_eq_mul,C,row]
  split <;> simp

/-- Sorted eligible prime pairs whose sum has one of the chosen remainders
modulo 32, conditional on their whole fine product residue. -/
noncomputable def hits (r : U e) (S : Finset (ZMod 32)) :=
  (population r).filter fun v => ((v.1+v.2 : ℕ):ZMod 32)∈S

attribute [local irreducible] MixedPrefixSample.eligible PrimeResidueRankTransfer.cell

private theorem menu_mass (d : 5≤e) (r : U e) (gate : (project d r).val.val%8=1)
    (S : Finset (ZMod 32)) :
    (univ.filter (fun a : U e => red d (sumAt r a)∈S)).card =
      (S ∩ menu (project d r)).card*(4*2^(e-5)) := by
  rw [←sum_card_fiberwise_eq_card_filter]
  simp only [(fiber d r gate _).2,←sum_filter,sum_const,smul_eq_mul]
  congr 2

private noncomputable abbrev weightAt (r a : U e) := PrimeFactors.DyadicSumGuessPopulation.w r a
private def mark (S : Finset (ZMod 32)) (x : ZMod 32) : ℕ := if x∈S then 1 else 0
private abbrev cost (d : 5≤e) (r : U e) (S : Finset (ZMod 32)) (a : U e) :=
  mark S (red d (sumAt r a))

private theorem model_share (d : 5≤e) (r : U e) (gate : (project d r).val.val%8=1)
    (S : Finset (ZMod 32)) :
    (∑ a : U e,(cost d r S a:ℝ))/Fintype.card (U e)=((S ∩ menu (project d r)).card:ℝ)/4 := by
  have mc : (∑ a : U e,cost d r S a)=(S ∩ menu (project d r)).card*(4*2^(e-5)) := by
    simpa only [cost,mark,sum_boole,Nat.cast_id] using menu_mass d r gate S
  have card : Fintype.card (U e)=16*2^(e-5) := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_two (by omega)]
    rw [show e-1=(e-5)+4 by omega,pow_add]; omega
  rw [←Nat.cast_sum,mc,card]; push_cast; field_simp; ring

private theorem average {m : ℕ} [NeZero m] (limit : m≤2^161) (r : (ZMod m)ˣ) (f : ZMod m→ℕ) :
    ((∑ v∈population r,f ((v.1+v.2:ℕ):ZMod m):ℕ):ℝ)/(population r).card =
      (∑ a : (ZMod m)ˣ,(PrimeFactors.DyadicSumGuessPopulation.w r a:ℝ)*f (a.val+(a⁻¹*r).val)) /
        (∑ a : (ZMod m)ˣ,(PrimeFactors.DyadicSumGuessPopulation.w r a:ℝ)) := by
  have den : 2*(population r).card=∑ a : (ZMod m)ˣ,PrimeFactors.DyadicSumGuessPopulation.w r a :=
    by simpa using PrimeFactors.DyadicSumGuessPopulation.twice limit r (fun _ => 1)
  exact PrimeFactors.FiveSquareAllPrimeRanks.average_eq _ _ _ _
    (PrimeFactors.DyadicSumGuessPopulation.twice limit r f) den

private theorem subset_sum (d : 5≤e) (T : Finset (ℕ×ℕ)) (S : Finset (ZMod 32)) :
    (T.filter (fun v => ((v.1+v.2:ℕ):ZMod 32)∈S)).card =
    ∑ v∈T,mark S (red d ((v.1+v.2:ℕ):ZMod (2^e))) := by
  simp only [mark,map_natCast,sum_boole,Nat.cast_id]

private theorem weighted_share (d : 5≤e) (limit : 2^e≤2^161)
    (r : U e) (S : Finset (ZMod 32)) :
    ((hits r S).card:ℝ)/(population r).card =
      (∑ a : U e,(weightAt r a:ℝ)*cost d r S a)/(∑ a : U e,(weightAt r a:ℝ)) := by
  change (((population r).filter _).card:ℝ)/(population r).card=_
  rw [subset_sum d (population r) S]
  exact average limit r (fun s => mark S (red d s))

/-- Relative error 2⁻¹⁴⁶ for every chosen subcollection of the four outcomes
within one fine product suffix. The estimate includes omitted outcomes. -/
theorem population_share (d : 5≤e) (cap : e≤161) {li : ℕ→ℝ}
    (h : ExtendedModulusPrimeSupply.Endpoints (2^e) li) (r : U e)
    (gate : (project d r).val.val%8=1) (S : Finset (ZMod 32)) :
    let share := ((S ∩ menu (project d r)).card:ℝ)/4
    0<(population r).card ∧
      |((hits r S).card:ℝ)/(population r).card-share|≤share/(2:ℝ)^146 := by
  dsimp only
  have cap' : 2^e≤2^161 := Nat.pow_le_pow_right (by decide) cap
  have low : 3≤2^e := (show 3≤2^5 by decide).trans (Nat.pow_le_pow_right (by decide) d)
  obtain ⟨l,u,lp,scale,ws⟩ := ExtendedModulusPrimeSupply.cell_bounds low cap' h
  refine ⟨(conditional low cap' h r).1,?_⟩
  rw [weighted_share d cap' r S,←model_share d r gate S]
  apply PrimeFactors.QuarticLocalPopulation.relative _ _ (l:=(l:ℝ)) (u:=(u:ℝ))
      (by exact_mod_cast lp) (by positivity) (by exact_mod_cast scale)
  · exact fun a => ⟨Nat.cast_le.mpr (ws (a,a⁻¹*r)).1,Nat.cast_le.mpr (ws (a,a⁻¹*r)).2⟩
  · exact fun _ => Nat.cast_nonneg _

/-- A single additional Boolean can select at most two predicted sums at a
fixed public suffix, even if an adviser can choose its value using the factors. -/
theorem one_bit {li : ℕ→ℝ} (h : ExtendedModulusPrimeSupply.Endpoints (2^160) li)
    (r : U 160) (gate : (project (by decide : 5≤160) r).val.val%8=1)
    (advice : ℕ×ℕ→Bool) (guess : Bool→ZMod 32) :
    let successes := (population r).filter fun v => ((v.1+v.2:ℕ):ZMod 32)=guess (advice v)
    (successes.card:ℝ)/(population r).card ≤ 1/2+1/(2:ℝ)^147 := by
  classical
  let S := (univ : Finset Bool).image guess
  let C := S ∩ menu (project (by decide : 5≤160) r)
  have n : C.card≤2 := (card_le_card inter_subset_left).trans
    (card_image_le.trans (by decide : (univ : Finset Bool).card≤2))
  have scale : (C.card:ℝ)/4≤1/2 := by
    have : (C.card:ℝ)≤2 := by exact_mod_cast n
    linarith
  have ⟨_,bound⟩ := population_share (by decide : 5≤160) (by decide) h r gate S
  change |((hits r S).card:ℝ)/(population r).card-(C.card:ℝ)/4|≤((C.card:ℝ)/4)/2^146 at bound
  have cover : ((population r).filter (fun v => ((v.1+v.2:ℕ):ZMod 32)=guess (advice v)))⊆hits r S := by
    intro v hv
    obtain ⟨mem,good⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem,good ▸ mem_image.mpr ⟨advice v,mem_univ _,rfl⟩⟩
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card cover)) (Nat.cast_nonneg _)).trans
  have top := (abs_le.mp bound).2
  linarith only [top,scale]

end PrimeFactors.FourDyadicSumBranches
