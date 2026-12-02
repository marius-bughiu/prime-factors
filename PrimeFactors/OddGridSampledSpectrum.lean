import PrimeFactors.FiniteScoreConcentration
import PrimeFactors.OddGridSpectralReading
import PrimeFactors.BoxSmoothedJacobiPrefix

/-! # The finite population of sampled sign spectra with a useful peak -/

namespace PrimeFactors.OddGridSampledSpectrum
open Finset OddGridSpectralReading OddGridProfileMultiplicity OddPrefixShiftKernel OddPrefixSineWave
  FiniteScoreConcentration
open scoped Classical
open private PrimeFactors.OddGridSpectralReading.C PrimeFactors.OddGridSpectralReading.corr
  PrimeFactors.OddGridSpectralReading.corr_re PrimeFactors.OddGridSpectralReading.cos_sum
  PrimeFactors.OddGridSpectralReading.cos_sub PrimeFactors.OddGridSpectralReading.signs_product
  from PrimeFactors.OddGridSpectralReading
open private PrimeFactors.BoxSmoothedJacobiPrefix.energy from PrimeFactors.BoxSmoothedJacobiPrefix

variable {l : ℕ} [NeZero l]

private noncomputable def score (w : ZMod l→Bit) (k t : ZMod l) : ℝ :=
  signs w t*PrimeFactors.OddGridSpectralReading.C (t*k)

private theorem bounded (w : ZMod l→Bit) (k t : ZMod l) : |score w k t|≤1 := by
  have cap:=(Complex.abs_re_le_norm (ZMod.stdAddChar (t*k))).trans_eq
    (by simp [ZMod.stdAddChar_apply] : ‖ZMod.stdAddChar (t*k)‖=1)
  simp only [score,signs,abs_mul,PrimeFactors.OddGridSpectralReading.C]
  split_ifs <;> simpa using cap

/-- All sample tuples on which some real cosine average misses its population
average by at least 1/16. -/
noncomputable def failures (w : ZMod l→Bit) (m : ℕ) : Finset (Fin m→ZMod l) :=
  univ.biUnion (fun k : ZMod l => bad m (score w k) (1/16))

/-- Uniform ordered m-tuples with replacement have population size l^m. -/
theorem failures_card (w : ZMod l→Bit) (m : ℕ) :
    ((failures w m).card:ℝ) ≤ (l:ℝ)^m*(2*l*Real.exp (-(m:ℝ)/512)) := by
  have union : ((failures w m).card:ℝ)≤∑k : ZMod l,((bad m (score w k) (1/16)).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  apply union.trans
  calc
    _ ≤ ∑_k : ZMod l,(l:ℝ)^m*(2*Real.exp (-(m:ℝ)/512)) := by
      apply sum_le_sum
      intro k _
      simpa only [ZMod.card,show -(m:ℝ)*(1/16)^2/2=-(m:ℝ)/512 by ring] using
        bad_card m (score w k) (bounded w k) (by norm_num : (0:ℝ)≤1/16)
    _ = _ := by simp; ring

/-- If m ≥ 512 log(2l/δ), at most a δ fraction of tuples fails. -/
theorem confidence (w : ZMod l→Bit) {m : ℕ} {δ : ℝ} (dp : 0<δ)
    (samples : 512*Real.log (2*(l:ℝ)/δ)≤m) :
    ((failures w m).card:ℝ)≤(l:ℝ)^m*δ := by
  have lp : 0<(l:ℝ) := by exact_mod_cast NeZero.pos l
  have bound : -(m:ℝ)/512≤ -Real.log (2*(l:ℝ)/δ) := by linarith
  have expo:=Real.exp_le_exp.mpr bound
  rw [Real.exp_neg,Real.exp_log (by positivity)] at expo
  apply (failures_card w m).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := mul_le_mul_of_nonneg_left expo (by positivity : 0≤2*(l:ℝ))
  exact this.trans_eq (by field_simp)

/-- Each chosen site contributes one score per frequency. -/
noncomputable def estimate {m : ℕ} (w : ZMod l→Bit) (s : Fin m→ZMod l) (k : ZMod l) :=
  (∑i,score w k (s i))/(m:ℝ)

noncomputable def peaks {m : ℕ} (w : ZMod l→Bit) (s : Fin m→ZMod l) : Finset (ZMod l) :=
  univ.filter (fun k=>(1:ℝ)/4≤|estimate w s k|)

private theorem accurate {m : ℕ} (mp : 0<m) (w : ZMod l→Bit) (s : Fin m→ZMod l)
    (good : s∉failures w m) (k : ZMod l) : |estimate w s k-mean (score w k)|<1/16 := by
  have no : s∉bad m (score w k) (1/16) := fun h=>good (mem_biUnion.mpr ⟨k,mem_univ _,h⟩)
  have diff : |centered (score w k) s|<m*(1/16) := lt_of_not_ge (fun h=>no (mem_filter.mpr ⟨mem_univ _,h⟩))
  have pos : 0<(m:ℝ) := by exact_mod_cast mp
  rw [centered,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at diff
  rw [estimate,div_sub' pos.ne',abs_div,abs_of_pos pos,div_lt_iff₀ pos]
  simpa only [mul_comm] using diff

private theorem score_mean (w : ZMod l→Bit) (k : ZMod l) :
    mean (score w k) = PrimeFactors.OddGridSpectralReading.corr w k/l := by simp [mean,score,PrimeFactors.OddGridSpectralReading.corr]

private theorem true_mean {l : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ) :
    (81:ℝ)/256 ≤ |mean (score (word a b) (a.val-b.val))| ∨
    (81:ℝ)/256 ≤ |mean (score (word a b) (a.val+b.val))| := by
  let W:=word a b
  let u:=a.val-b.val
  let v:=a.val+b.val
  have eq : PrimeFactors.OddGridSpectralReading.corr W u-PrimeFactors.OddGridSpectralReading.corr W v =
      2*∑t : ZMod l,|sine (t*a.val)*sine (t*b.val)| := by
    rw [PrimeFactors.OddGridSpectralReading.corr,PrimeFactors.OddGridSpectralReading.corr,←sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [←PrimeFactors.OddGridSpectralReading.signs_product lo a b,show t*u=t*a.val-t*b.val by dsimp [u]; ring,
      show t*v=t*a.val+t*b.val by dsimp [v]; ring,PrimeFactors.OddGridSpectralReading.cos_sub,
      PrimeFactors.OddGridSpectralReading.cos_sum]
    dsimp [W]; ring
  have low:=absolute_mass lo a b
  have lp : 0<(l:ℝ) := by exact_mod_cast NeZero.pos l
  simp only [score_mean,abs_div,abs_of_pos lp,le_div_iff₀ lp]
  have x:=le_abs_self (PrimeFactors.OddGridSpectralReading.corr W u)
  have y:=neg_le_abs (PrimeFactors.OddGridSpectralReading.corr W v)
  change _ ≤ |PrimeFactors.OddGridSpectralReading.corr W u| ∨ _ ≤ |PrimeFactors.OddGridSpectralReading.corr W v|
  by_contra! h
  linarith only [x,y,h.1,h.2,low,eq]

/-- On every successful tuple, one true frequency is among at most 28
empirical peaks. A uniform tuple fails with the finite-population bound above. -/
theorem located {l m : ℕ} [Fact l.Prime] (lo : Odd l) (a b : (ZMod l)ˣ)
    (mp : 0<m) (s : Fin m→ZMod l) (good : s∉failures (word a b) m) :
    (a.val-b.val∈peaks (word a b) s ∨ a.val+b.val∈peaks (word a b) s) ∧
    (peaks (word a b) s).card≤28 := by
  let w:=word a b
  let f (t : ZMod l):ℂ:=signs w t
  let S:=peaks w s
  have lp : 0<(l:ℝ) := by exact_mod_cast NeZero.pos l
  have err (k : ZMod l) : abs (|estimate w s k|-|mean (score w k)|)<1/16 :=
    (abs_abs_sub_abs_le_abs_sub ..).trans_lt (accurate mp w s good k)
  have detect (k : ZMod l) (hi : 81/256≤|mean (score w k)|) : k∈S := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    have := (abs_lt.mp (err k)).1
    linarith only [this,hi]
  refine ⟨(true_mean lo a b).imp (detect _) (detect _),?_⟩
  have energy:=PrimeFactors.BoxSmoothedJacobiPrefix.energy f (fun t=>by dsimp only [f,signs]; split_ifs <;> norm_num)
  have per (k : ZMod l) (hk:k∈S) : 3*(l:ℝ)≤16*‖ZMod.dft f k‖ := by
    have hi : 1/4≤|estimate w s k| := (mem_filter.mp hk).2
    have below:= (abs_lt.mp (err k)).2
    have big : 3/16≤|mean (score w k)| := by linarith only [hi,below]
    rw [score_mean,abs_div,abs_of_pos lp,le_div_iff₀ lp,PrimeFactors.OddGridSpectralReading.corr_re] at big
    linarith only [big,Complex.abs_re_le_norm (ZMod.dft f k)]
  have count : (S.card:ℝ)*(3*(l:ℝ))^2≤16^2*(l:ℝ)^2 := by
    calc
      _ = ∑_k∈S,(3*(l:ℝ))^2 := by simp
      _ ≤ ∑k∈S,(16*‖ZMod.dft f k‖)^2 := sum_le_sum (fun k hk=>pow_le_pow_left₀ (by positivity) (per k hk) 2)
      _ ≤ ∑k : ZMod l,(16*‖ZMod.dft f k‖)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
      _ ≤ _ := by simp only [mul_pow,←mul_sum]; gcongr
  apply le_of_not_gt
  intro hi
  have size : (29:ℝ)≤S.card := by exact_mod_cast hi
  nlinarith only [count,mul_le_mul_of_nonneg_right size (sq_nonneg (3*(l:ℝ))),sq_pos_of_pos lp]

/-- Number of weighted terms for directly scoring every frequency on m draws.
The true measurements needed are only the m chosen (possibly repeated) sites. -/
theorem direct_terms (l m : ℕ) [NeZero l] :
    Fintype.card (Fin m × ZMod l)=m*l := by simp

/-- The measured numerator requested for a sampled position t, after doubling
and reflection. Position zero has known sign and requires no reading. -/
noncomputable def site (t : ZMod l) : ℕ :=
  if (2*t).val≤l/2 then (2*t).val else (-(2*t)).val

/-- Only the measured positions selected by the tuple need correct answers.
Every other value of bits can be arbitrary. The exceptional set is that of
the fixed true word, counted by failures_card. -/
theorem measured {p q l m : ℕ} [Fact l.Prime] (lo : Odd l) (pp : p.Prime) (qp : q.Prime)
    (pq : p≠q) (po : Odd p) (qo : Odd q) (pu : p.Coprime l) (qu : q.Coprime l)
    (mp : 0<m) (s : Fin m→ZMod l)
    (good : s∉failures (word (ZMod.unitOfCoprime p pu) (ZMod.unitOfCoprime q qu)) m)
    (bits : ℕ→Bit) (correct : ∀i,2*s i≠0 → bits (site (s i))=
      (JacobiEighthParity.characterSum (p*q) (site (s i)*(p*q)/l):Bit)) :
    let S:=peaks (supplied ((p*q)%(l*2)) bits) s
    ((p:ZMod l)-(q:ZMod l)∈S ∨ (p:ZMod l)+(q:ZMod l)∈S) ∧ S.card≤28 := by
  let a:=ZMod.unitOfCoprime p pu
  let b:=ZMod.unitOfCoprime q qu
  let full (j : ℕ):Bit:=JacobiEighthParity.characterSum (p*q) (j*(p*q)/l)
  let r:=(p*q)%(l*2)
  have actual : supplied r full=word a b := supplied_eq lo pp qp pq po qo pu qu full (fun _ _ _=>rfl)
  have seen (i : Fin m) : signs (supplied r bits) (s i)=signs (word a b) (s i) := by
    rw [←actual]
    unfold signs supplied
    by_cases zero : 2*s i=0
    · simp [zero]
    · simp only [if_neg zero]
      change (if bits (site (s i))-_ -_=0 then (1:ℝ) else -1)=_
      rw [correct i zero]; rfl
  have eq (k : ZMod l) : estimate (supplied r bits) s k=estimate (word a b) s k := by
    simp only [estimate,score,seen]
  have same : peaks (supplied r bits) s=peaks (word a b) s := by ext k; simp only [peaks,eq]
  dsimp only
  rw [same]
  exact located lo a b mp s good

/-- At width 65,537 one explicit rounded count gives a failure fraction at
most 2^(-20), reusing the 13,131 draws to score every frequency. -/
theorem width65537 (w : ZMod 65537→Bit) :
    ((failures w 13131).card:ℝ)≤(65537:ℝ)^13131*(1/2^20) := by
  apply confidence w (by norm_num)
  norm_num only [Nat.cast_ofNat]
  rw [show (137441050624:ℝ)=2^37*(65537/65536) by norm_num,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have e:=Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<65537/65536)
  push_cast
  linarith only [e,Real.log_two_lt_d9]

end PrimeFactors.OddGridSampledSpectrum
