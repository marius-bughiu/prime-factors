import PrimeFactors.CompressedFirstThirdReadings
import PrimeFactors.OddGridCentralTolerance

/-! A fourth round for large prime widths uses eleven cubic smoothing steps.
The high cutoff increases the offline relation bound, while the number of
supplied readings in the leading term drops to six times the width in bits. -/
namespace PrimeFactors.CompressedFirstThirdLargeWidths

open Finset OddPrefixShiftKernel OddThirdWordCells FiniteObservationSchedules CompressedFirstThirdReadings
open private round initial_size cell_cap closed_kept site_total rate25 from PrimeFactors.CompressedFirstThirdReadings
open scoped Classical

variable {d : ℕ} [Fact d.Prime]

private theorem rate (od : Odd d) (wide : 177147<d) (n a c : U d) (reg : Regular 177147 n a c) :
    52*((third d).filter (fun j=>row n a j=row n c j)).card≤41*(third d).card := by
  let D:=OddGridNearHalf.distance a (n/a) c (n/c)
  let H:=d/2
  let J:=(d+2)/3
  have tol := OddGridCentralTolerance.relative od 11 a (n/a) c (n/c) (by omega : 2*2^11<d) reg
  change |(D:ℝ)/(H:ℝ)-1/2|≤2/Real.sqrt (3*(2:ℝ)^11+1) at tol
  have small : 2/Real.sqrt (3*(2:ℝ)^11+1) < 1/39 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    norm_num; rw [←Real.sqrt_sq (by norm_num : (0:ℝ)≤78)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have cap := (abs_lt.mp (tol.trans_lt small)).1
  have hp : (0:ℝ)<H := by exact_mod_cast (show 0<H by dsimp [H]; omega)
  have rd : (37:ℝ)/78<(D:ℝ)/H := by linarith only [cap]
  rw [lt_div_iff₀ hp] at rd
  have nd : 37*H<78*D := by exact_mod_cast (show 37*(H:ℝ)<78*(D:ℝ) by linarith only [rd])
  have suf := OddGridDegreeTwentyFive.suffix_cap (J:=J) a (n/a) c (n/c)
  change D≤_ at suf
  have total:=site_total n a c
  have card : (third d).card=J := by simp [J,third,Nat.card_Icc]
  change _+ (OddGridDegreeTwentyFive.sites a (n/a) c (n/c) J).card=_ at total
  dsimp only [J,H] at *; omega

/-- For sufficiently wide primes the four shared list sizes are bounded by
6m, 1224, 1258 and 9605. Each later list uses only earlier supplied answers. -/
theorem compressed {m : ℕ} (od : Odd d) (wide : 177147<d) (bits : d≤2^m) (n : U d) :
    ∃ S : Finset ℕ,S⊆third d ∧ S.card≤6*m ∧ ∀f : S→Bit,
    ∃ T : Finset ℕ,T⊆third d ∧ T.card≤1224 ∧ ∀g : T→Bit,
    ∃ V : Finset ℕ,V⊆third d ∧ V.card≤1258 ∧ ∀h : V→Bit,
    ∃ W : Finset ℕ,W⊆third d ∧ W.card≤9605 ∧
      let C:=kept (kept (kept univ n S (extend S f)) n T (extend T g)) n V (extend V h)
      ∀a∈C,∀c∈C,Agree (row n) W a c → Agree (row n) (third d) a c := by
  classical
  have wide' : 50<d := by omega
  obtain ⟨size,mp⟩:=initial_size wide' bits n
  obtain ⟨S,legal,sizeS,goodS⟩:=round n (R:=177147) (keep:=41) (den:=52) (block:=3) wide' size mp
    (by decide) (by decide) (by decide +kernel) (rate od wide n)
  refine ⟨S,legal,sizeS,?_⟩; intro f
  let C:=kept univ n S (extend S f)
  have rawC : C.card≤177148^4 := cell_cap wide (by decide : Odd 177147) (extend S f) goodS
  have closedC := closed_kept univ n S (extend S f) (fun _ _ _ _=>mem_univ _)
  have wordC := words od (by omega) n C closedC
  have num : (C.image (row n)).card<2^68 := by omega
  obtain ⟨T,legalT,sizeT,goodT⟩ := round n (R:=25) (keep:=369) (den:=400) (block:=9) wide' num
    (by decide) (by decide) (by decide) (by decide +kernel) (rate25 od wide' n)
  exact ⟨T,legalT,sizeT,after25 od wide' n C T closedC goodT⟩

theorem numerical_budgets : 6*127+1224+1258+9605=12849 ∧ 6*511+1224+1258+9605=15153 := by decide

end PrimeFactors.CompressedFirstThirdLargeWidths
