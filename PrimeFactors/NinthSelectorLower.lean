import PrimeFactors.ProductDependentNinthPrefix
import PrimeFactors.NinthStoppingPrimeFrequency

/-! # Mandatory early refinements of the public width selector

The two public product remainders modulo 64 and 128 give a lower bound on
depth for every input other than nine. We average it over the specified
separated prime intervals under the same modulo-128 endpoint hypotheses. -/

namespace PrimeFactors.NinthSelectorLower

open Finset LastGridPrimeFrequency JointDyadicPrimeFrequency ProductDependentNinthPrefix NinthPrefixRefinement
open private PrimeFactors.NinthStoppingPrimeFrequency.endings from PrimeFactors.NinthStoppingPrimeFrequency
open private PrimeFactors.LastGridPrimeFrequency.center_pos from PrimeFactors.LastGridPrimeFrequency

attribute [local irreducible] band rectangle population

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096

/-- Each refinement introduces two distinct odd numerators. The inherited
numerators are all even, so none of the counted readings is duplicated. -/
theorem reading_count_exact (k : ℕ) : (lowMenu k).card=5+2*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have positive:=Nat.two_pow_pos k
    have odd {n : ℕ} (h : n%2=1) : n∉(lowMenu k).image (2*·) := by
      rintro hn
      obtain ⟨i,_,rfl⟩:=mem_image.mp hn
      omega
    have next : 8*2^k+1∉(lowMenu k).image (2*·) := odd (by omega)
    have first : 1∉insert (8*2^k+1) ((lowMenu k).image (2*·)) := by
      simp only [mem_insert,not_or]; exact ⟨by omega,odd (by decide)⟩
    rw [lowMenu,card_insert_of_not_mem first,card_insert_of_not_mem next,
      card_image_of_injective _ (fun a b (eq : 2*a=2*b)=>by omega),ih]
    omega

private def mandatory (N : ℕ) :=
  (if N%64=9 then 1 else 0)+(if N%128=9 then 1 else 0)

private theorem depth_floor {N : ℕ} (ne : N≠9) : mandatory N≤(depth N).getD 0 := by
  obtain ⟨k,hk⟩:=depth_exists N ne
  have wrong:=(depth_spec.mp hk).1
  rw [hk,Option.getD_some]
  cases k with
  | zero =>
    change N%64≠9 at wrong
    have other : N%128≠9 := by omega
    simp [mandatory,wrong,other]
  | succ k =>
    cases k with
    | zero =>
      change N%128≠9 at wrong
      simp only [mandatory,if_neg wrong,Nat.add_zero]
      split_ifs <;> omega
    | succ k => unfold mandatory; split_ifs <;> omega

/-- Both means refer to a uniformly chosen qualifying product in the actual
two prime intervals. The analytic assumptions concern only modulus 128. -/
theorem mean {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r) :
    let S:=population eligible
    let D:=∑ z∈S,(depth (z.1*z.2)).getD 0
    let Q:=∑ z∈S,(lowMenu ((depth (z.1*z.2)).getD 0)).card
    0<S.card ∧ 0.18678<(D:ℝ)/S.card ∧ 5.37356<(Q:ℝ)/S.card := by
  classical
  let S:=population eligible
  let D:=∑ z∈S,(depth (z.1*z.2)).getD 0
  let Q:=∑ z∈S,(lowMenu ((depth (z.1*z.2)).getD 0)).card
  let Z:=center false*center true
  let w (c : Cell):=mandatory (residue c.1*residue c.2)
  have weighted:=NinthStoppingPrimeFrequency.weighted_transfer left right eligible w
    (fun z=>mandatory (z.1*z.2)) (by
      intro c _ z hz
      obtain ⟨a,b⟩:=PrimeFactors.NinthStoppingPrimeFrequency.endings (c:=c) (z:=z) hz
      have prod : z.1*z.2≡residue c.1*residue c.2 [MOD 128] := by
        change _%128=_%128; rw [Nat.mul_mod z.1 z.2,a,b]
      have smaller : (z.1*z.2)%64=(residue c.1*residue c.2)%64 := prod.of_dvd (by decide)
      simp only [w,mandatory,smaller,show (z.1*z.2)%128=(residue c.1*residue c.2)%128 from prod])
  have count : (∑ c∈eligible,w c)=192 := by decide +kernel
  rw [count] at weighted
  have populationBounds:=transfer left right eligible
  have populationCount : eligible.card=1024 := by decide +kernel
  rw [populationCount] at populationBounds
  have zp : 0<Z:=mul_pos (PrimeFactors.LastGridPrimeFrequency.center_pos false)
    (PrimeFactors.LastGridPrimeFrequency.center_pos true)
  change 1024*(0.99808*Z)≤(S.card:ℝ) ∧ (S.card:ℝ)≤1024*(1.001921*Z) at populationBounds
  have sp : 0<(S.card:ℝ) := lt_of_lt_of_le (by positivity) populationBounds.1
  have costs : (∑ z∈S,mandatory (z.1*z.2))≤D := by
    apply sum_le_sum
    intro z hz
    have big:=(JointDyadicPrimeFrequency.full_size (C:=eligible) (p:=z.1) (q:=z.2) hz).2.2.2.1
    apply depth_floor
    exact (by decide : 9<2^2047).trans_le big |>.ne'
  have dlo : 192*(0.99808*Z)≤(D:ℝ) :=
    (show 192*(0.99808*Z)≤((∑ z∈S,mandatory (z.1*z.2) : ℕ):ℝ) from weighted.1).trans
      (by exact_mod_cast costs)
  have d : 0.18678*(S.card:ℝ)<D := by linarith only [dlo,populationBounds.2,zp]
  have q : Q=5*S.card+2*D := by simp [Q,D,reading_count_exact,sum_add_distrib,←mul_sum,Nat.mul_comm S.card]
  have qr : (Q:ℝ)=5*S.card+2*D := by exact_mod_cast q
  exact ⟨by exact_mod_cast sp,(lt_div_iff₀ sp).mpr d,(lt_div_iff₀ sp).mpr (by linarith only [d,qr])⟩

/-- A chosen product that needs ten doublings of the public grid. -/
theorem example_2326537 : 1399*1663=2326537 ∧ depth 2326537=some 10 ∧
    (lowMenu 10).card=25 ∧ 3*2326537/32=218112 := by
  have log : 16≤(2326537:ℕ).log2 := by
    rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by decide)
  have allSmall : ∀ i : Fin 10, 2326537 % width i.val=9 := by decide +kernel
  exact ⟨by decide,depth_spec.mpr ⟨by decide,by omega,fun j h=>allSmall ⟨j,h⟩⟩,
    reading_count_exact 10,by decide⟩

end PrimeFactors.NinthSelectorLower
