import PrimeFactors.CenteredJacobiIncrements
import PrimeFactors.LastGridPrimeFrequency

/-! # Prime counts for the radius-one Jacobi observation

The analytic hypotheses are the endpoint bounds of Ernvall-Hytönen and
Palojärvi, Corollary 2, under Dirichlet GRH, at the three endpoints of the
two separated prime bands. See https://arxiv.org/pdf/2003.01925#page=2. -/

namespace PrimeFactors.CenteredGridPrimeBands

open Finset WideResiduePrimeSupply
open LastGridPrimeFrequency (start W)
open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply
open private PrimeFactors.UnconditionalPrimePairSumFrequency.difference from PrimeFactors.UnconditionalPrimePairSumFrequency

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Twice the signed-increment wheel also retains the public product remainder modulo 128. -/
noncomputable def T := 2*CenteredJacobiIncrements.wheel 1

theorem modulus : T=256926524117314316102044236737666888745336655854720 := by decide +kernel

private def factors : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,
  61,67,71,73,79,83,89,97,101,103,107,109,113,127]

private noncomputable def checks : List ℕ → Bool
  | [] => true
  | p::ps => decide p.Prime && (decide (¬p∣ps.prod*128) && checks ps)

private theorem calculate (ps : List ℕ) (valid : checks ps) :
    (ps.prod*128).totient=(ps.map (fun p=>p-1)).prod*64 := by
  induction ps with
  | nil => decide +kernel
  | cons p ps ih =>
    simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨prime,fresh,rest⟩:=valid
    simp only [List.prod_cons,List.map_cons,Nat.mul_assoc]
    rw [Nat.totient_mul_of_prime_of_not_dvd prime fresh,ih rest]

theorem totient : T.totient=29255283185857561448443082041108677022187520000000 := by
  rw [show T=factors.prod*128 by decide +kernel,calculate factors (by decide +kernel)]
  decide +kernel

theorem wheel_dvd : CenteredJacobiIncrements.wheel 1∣T := dvd_mul_left _ _

theorem width_dvd : 128∣T := by rw [modulus]; decide +kernel

instance : NeZero T := ⟨by rw [modulus]; decide +kernel⟩

abbrev U := (ZMod T)ˣ
abbrev F : ℕ := 2^321

noncomputable def band (side : Bool) (x : U) := inBand T x.val.val (start side) W

/-- Only the two inclusive prime-count estimates for each band are used. -/
def Endpoints (side : Bool) (c : ℝ) : Prop :=
  ∀ x : U,BandEndpoints T x.val.val (start side) W c

private noncomputable def mainTerm (side : Bool) : ℝ := increment (start side) W/T.totient
private noncomputable abbrev err : ℝ := 26400*(2:ℝ)^512

private theorem limits (side : Bool) : 2^1023≤start side ∧ start side+W≤B :=
  by cases side <;> decide +kernel

theorem source_domain (side : Bool) : 3≤T ∧ T≤start side ∧ T≤start side+W := by
  rw [modulus]; cases side <;> decide +kernel

private theorem centered {side : Bool} {v : ℝ} (input : Endpoints side v) (x : U) :
    |((band side x).card:ℝ)-mainTerm side|≤err := by
  let A:=start side
  have cap : T≤B := (source_domain side).2.2.trans (limits side).2
  have z:=input x
  have lo:=z.1.trans (error_cap (source_domain side).1 cap (by exact_mod_cast (limits side).1)
    (by exact_mod_cast (Nat.le_add_right (start side) W).trans (limits side).2))
  have hi:=z.2.trans (error_cap (source_domain side).1 cap
    (by exact_mod_cast (limits side).1.trans (Nat.le_add_right (start side) W)) (by exact_mod_cast (limits side).2))
  have counts : ((band side x).card:ℝ)+(through T x.val.val A).card=(through T x.val.val (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add T x.val.val A W
  rw [add_div] at hi
  exact (PrimeFactors.UnconditionalPrimePairSumFrequency.difference lo hi counts).trans (by norm_num [err])

private theorem main_lower (side : Bool) : (W:ℝ)/(710*T.totient)≤mainTerm side := by
  have a:=increment_lower (limits side).1 (limits side).2
  simpa only [mainTerm,div_div] using div_le_div_of_nonneg_right a (Nat.cast_nonneg T.totient)

private theorem main_margin (side : Bool) : (F:ℝ)*err<mainTerm side ∧
    (2:ℝ)^847+err<mainTerm side := by
  have bound:=main_lower side
  rw [totient] at bound
  constructor
  · exact lt_of_lt_of_le (by norm_num [F,err,W,LastGridPrimeFrequency.X]) bound
  · exact lt_of_lt_of_le (by norm_num [err,W,LastGridPrimeFrequency.X]) bound

/-- Every reduced residue class occurs more than 2^847 times in each band. -/
theorem supply {side : Bool} {v : ℝ} (input : Endpoints side v) (x : U) :
    2^847<(band side x).card := by
  have errlo:=(abs_le.mp (centered input x)).1
  have room:=(main_margin side).2
  exact_mod_cast (show (2:ℝ)^847<((band side x).card:ℝ) from by linarith)

/-- Uniform comparisons apply to even the rarest selected cells. -/
theorem compare {side : Bool} {v : ℝ} (input : Endpoints side v) (x y : U) :
    (F-1)*(band side x).card≤(F+1)*(band side y).card := by
  have hi:=(abs_le.mp (centered input x)).2
  have lo:=(abs_le.mp (centered input y)).1
  have room:=(main_margin side).1
  have high : ((F:ℝ)-1)*((band side x).card:ℝ)≤((F:ℝ)-1)*(mainTerm side+err) :=
    mul_le_mul_of_nonneg_left (by linarith only [hi]) (by norm_num [F])
  have low : ((F:ℝ)+1)*(mainTerm side-err)≤((F:ℝ)+1)*((band side y).card:ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [lo]) (by positivity)
  have both : ((F:ℝ)-1)*((band side x).card:ℝ)≤((F:ℝ)+1)*((band side y).card:ℝ) := by
    nlinarith only [high,low,room]
  have cast : ((F-1 : ℕ):ℝ)=(F:ℝ)-1 := by rw [Nat.cast_sub (by decide +kernel : 1≤F)]; norm_num
  rw [←cast] at both
  exact_mod_cast both

end PrimeFactors.CenteredGridPrimeBands
