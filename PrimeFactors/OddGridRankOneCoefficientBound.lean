import PrimeFactors.OddGridResonantCoefficientSum

/-! # A one-dimensional box of odd resonances

If all surviving odd frequencies are multiples of one integer vector,
the fourfold sum costs no more than a single list of 26 coefficients.
One entry of absolute value at least three gives the worst list (1,1,1,3). -/
namespace PrimeFactors.OddGridRankOneCoefficientBound

open Finset OddGridRankOneSpectrum OddGridResonantCoefficientSum OddGridPolynomialCertificate OddPrefixSineWave

/-- All short resonances lie on the specified integer line. -/
def OnLine {p : ℕ} (a : Fin 4→ZMod p) (A : Fin 4→ℤ) : Prop :=
  ∀ f∈resonances a, ∃ t : ℤ, ∀ i,index (f i)=t*A i

private def charge (u : Mode) := (amplitude u.2)^3*weight (3*(index u).natAbs)

/-- The maximum normalized absolute mass of this finite coefficient
majorant is below 10273/100000; the denominator includes four factors of two. -/
private theorem price : 100000*(∑ u : Mode,charge u)<10273*(16*scale^4) := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [←sum_add_distrib,charge,index_abs]
  norm_num [Fin.sum_univ_succ,amplitude,weight,scale]

private theorem budget {p : ℕ} (a : Fin 4→ZMod p) (A : Fin 4→ℤ)
    (nonzero : ∀ i,A i≠0) (large : ∃ i,3≤(A i).natAbs) (line : OnLine a A) :
    (∑ f∈resonances a,∏ i,amplitude (f i).2)≤∑ u : Mode,charge u := by
  classical
  have realize (f) (hf : f∈resonances a) : ∃u : Mode,∀ i,index (f i)=index u*A i := by
    obtain ⟨t,h⟩:=line f hf
    have odd : Odd t:=((Int.odd_mul.mp ((h 0) ▸ index_odd (f 0)))).1
    have eq:=congrArg Int.natAbs (h 0)
    rw [Int.natAbs_mul,index_abs] at eq
    have ap : 0<(A 0).natAbs:=Int.natAbs_pos.mpr (nonzero 0)
    have cap : t.natAbs≤25:=by
      have m:=Nat.le_mul_of_pos_right t.natAbs ap
      have range := (f 0).2.isLt
      omega
    obtain ⟨u,hu⟩:=mode_of_odd t odd cap
    exact ⟨u,hu ▸ h⟩
  let key (f : Fin 4→Mode) := if h:f∈resonances a then (realize f h).choose else (false,0)
  have size {f} (hf : f∈resonances a) (i) : index (f i)=index (key f)*A i := by
    simp only [key,dif_pos hf]; exact (realize f hf).choose_spec i
  have inj : Set.InjOn key (resonances a) := by
    intro f hf g hg eq; funext i; apply index_inj
    rw [size hf,size hg,eq]
  have term {f} (hf : f∈resonances a) : (∏ i,amplitude (f i).2)≤charge (key f) := by
    obtain ⟨j,heavy⟩:=large
    let t:=(index (key f)).natAbs
    have eq (i) : (index (f i)).natAbs=t*(A i).natAbs := by rw [size hf,Int.natAbs_mul]
    have lim (i) : amplitude (f i).2 ≤ if i=j then weight (3*t) else amplitude (key f).2 := by
      rw [←weight_at (f i),eq]
      split_ifs with same
      · apply weight_antitone; rw [same,Nat.mul_comm 3]; exact Nat.mul_le_mul_left _ heavy
      · rw [←weight_at (key f)]
        exact weight_antitone (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (nonzero i)))
    apply (prod_le_prod' (fun i _=>lim i)).trans (le_of_eq ?_)
    fin_cases j <;> simp [Fin.prod_univ_succ,charge,t] <;> ring
  calc _ ≤ ∑ f∈resonances a,charge (key f) := sum_le_sum fun _ hf=>term hf
       _ = ∑ u∈(resonances a).image key,charge u := (sum_image inj).symm
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)

/-- Finite rank-one estimate on the actual polynomial wave sum. -/
theorem rank_one {p : ℕ} [NeZero p] (a : Fin 4→ZMod p) (A : Fin 4→ℤ)
    (nonzero : ∀ i,A i≠0) (large : ∃ i,3≤(A i).natAbs) (line : OnLine a A) :
    |∑t : ZMod p,∏ i,poly (sine (t*a i))| < (10273:ℝ)/100000*p := by
  let m:=∑ f∈resonances a,∏ i,amplitude (f i).2
  have e : (100000:ℝ)*m < 10273*(16*(scale:ℝ)^4):=by
    exact_mod_cast (Nat.mul_le_mul_left 100000 (budget a A nonzero large line)).trans_lt price
  have total:=four_bound a
  have mul:=mul_lt_mul_of_pos_left e (show (0:ℝ)<p by exact_mod_cast NeZero.pos p)
  have sc : 0<(scale:ℝ)^4:=by norm_num [scale]
  apply lt_of_mul_lt_mul_left (a:=16*(scale:ℝ)^4) (by nlinarith only [total,mul]) (by positivity)

end PrimeFactors.OddGridRankOneCoefficientBound
