import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Concentration on the uniform finite set of ordered samples with replacement -/

namespace PrimeFactors.FiniteScoreConcentration
open Finset
open scoped Classical

variable {α : Type*} [Fintype α] [Nonempty α]

noncomputable def mean (X : α→ℝ) : ℝ := (∑i,X i)/Fintype.card α

private noncomputable def tilted (X : α→ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑i, X i^r * Real.exp (t*X i)

omit [Nonempty α] in
private theorem tilted_deriv (X : α→ℝ) (r : ℕ) (t : ℝ) :
    HasDerivAt (tilted X r) (tilted X (r+1) t) t := by
  apply HasDerivAt.sum
  intro i _
  convert (((hasDerivAt_id t).mul_const (X i)).exp.const_mul (X i^r)) using 1
  simp [pow_succ]; ring

private theorem tilted_pos (X : α→ℝ) (t : ℝ) : 0<tilted X 0 t := by
  unfold tilted
  apply sum_pos (fun i _=>by positivity) univ_nonempty

/-- Finite Hoeffding lemma in counting normalization, proved by differentiating
the tilted average. Its derivative is a variance, bounded above by one. -/
theorem one_draw (X : α→ℝ) (bounded : ∀i,|X i|≤1) {t : ℝ} (tp : 0≤t) :
    ∑i,Real.exp (t*(X i-mean X)) ≤ Fintype.card α * Real.exp (t^2/2) := by
  let Z:=tilted X 0
  let M (s : ℝ):=tilted X 1 s/Z s
  have P (s : ℝ) : 0<Z s := tilted_pos X s
  have dz (s : ℝ) : HasDerivAt Z (tilted X 1 s) s := tilted_deriv X 0 s
  have dm (s : ℝ) : HasDerivAt M ((tilted X 2 s*Z s-tilted X 1 s*tilted X 1 s)/(Z s)^2) s :=
    (tilted_deriv X 1 s).div (dz s) (P s).ne'
  have curv (s : ℝ) : tilted X 2 s≤Z s := by
    apply sum_le_sum
    intro i _
    have h:=(pow_le_pow_left₀ (abs_nonneg _) (bounded i) 2)
    rw [sq_abs,one_pow] at h
    simpa only [pow_zero] using mul_le_mul_of_nonneg_right h (Real.exp_pos (s*X i)).le
  have mono : Monotone (fun s=>s-M s) := by
    apply monotone_of_deriv_nonneg (fun s=>((hasDerivAt_id s).sub (dm s)).differentiableAt)
    intro s
    rw [((hasDerivAt_id s).sub (dm s)).deriv,sub_nonneg,div_le_one (sq_pos_of_pos (P s))]
    nlinarith only [mul_le_mul_of_nonneg_right (curv s) (P s).le,sq_nonneg (tilted X 1 s)]
  have mzero : M 0=mean X := by simp [M,Z,tilted,mean]
  let F (s : ℝ):=s^2/2+s*mean X-Real.log (Z s)
  have df (s : ℝ) : HasDerivAt F (s+mean X-M s) s := by
    convert (((((hasDerivAt_id s).pow 2).div_const 2).add ((hasDerivAt_id s).mul_const (mean X))).sub
      ((dz s).log (P s).ne')) using 1
    simp [F,M]
  have inc : MonotoneOn F (Set.Ici 0) := by
    have d : Differentiable ℝ F := fun s=>(df s).differentiableAt
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) d.continuous.continuousOn d.differentiableOn
    intro s hs
    rw [(df s).deriv]
    have h:=mono (interior_subset hs : 0≤s)
    change 0-M 0≤s-M s at h
    linarith only [h,mzero]
  have ord:=inc (Set.left_mem_Ici) tp tp
  change 0^2/2+0*mean X-Real.log (Z 0)≤t^2/2+t*mean X-Real.log (Z t) at ord
  have bound : Real.log (Z t)≤Real.log (Z 0)+t^2/2+t*mean X := by linarith only [ord]
  have exp:=Real.exp_le_exp.mpr bound
  rw [Real.exp_log (P t),Real.exp_add,Real.exp_add,Real.exp_log (P 0)] at exp
  have out := mul_le_mul_of_nonneg_right exp (Real.exp_pos (-(t*mean X))).le
  have rew (i : α) : Real.exp (t*(X i-mean X))=Real.exp (t*X i)*Real.exp (-(t*mean X)) := by
    rw [←Real.exp_add]; congr 1; ring
  simp_rw [rew,←sum_mul]
  rw [←show Z t=∑i,Real.exp (t*X i) by simp [Z,tilted]]
  apply out.trans_eq
  rw [Real.exp_neg,mul_assoc _ (Real.exp (t*mean X)) _,mul_inv_cancel₀ (Real.exp_ne_zero _),mul_one]
  simp [Z,tilted]

/-- Sum of centered scores on an ordered sample (each site can recur). -/
noncomputable def centered {m : ℕ} (X : α→ℝ) (s : Fin m→α) :=
  ∑i, (X (s i)-mean X)

noncomputable def upper (m : ℕ) (X : α→ℝ) (ε : ℝ) :=
  univ.filter (fun s : Fin m→α => m*ε≤centered X s)

/-- Exact population normalization: the bound on the number of ordered
upper-tail tuples is the population size times the one-sided probability bound. -/
theorem upper_card (m : ℕ) (X : α→ℝ) (bounded : ∀i,|X i|≤1) {ε : ℝ} (pos : 0≤ε) :
    ((upper m X ε).card:ℝ) ≤ (Fintype.card α:ℝ)^m * Real.exp (-(m:ℝ)*ε^2/2) := by
  let c:=(m:ℝ)*ε^2
  let Y (x : α):=Real.exp (ε*(X x-mean X))
  have bound : ∑i,Y i ≤ (Fintype.card α:ℝ)*Real.exp (ε^2/2) := one_draw X bounded pos
  have reindex : (∑s : Fin m→α,∏i,Y (s i)) = (∑i,Y i)^m := by
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (Fintype.prod_sum (fun (_ : Fin m) (x : α)=>Y x)).symm
  have term (s : Fin m→α) : Real.exp (ε*centered X s)=∏i,Y (s i) := by
    rw [centered,mul_sum,Real.exp_sum]
  have major (s : Fin m→α) : (if m*ε≤centered X s then (1:ℝ) else 0)≤
      Real.exp (ε*centered X s)*Real.exp (-c) := by
    rw [←Real.exp_add]
    split_ifs with hit
    · apply Real.one_le_exp_iff.mpr
      dsimp [c]
      nlinarith only [mul_le_mul_of_nonneg_left hit pos]
    · exact (Real.exp_pos _).le
  have allterms:=sum_le_sum (fun s (_ : s∈univ)=>major s)
  simp only [sum_boole,term,←sum_mul,reindex] at allterms
  have power:=pow_le_pow_left₀ (by dsimp only [Y]; positivity) bound m
  have h:=allterms.trans (mul_le_mul_of_nonneg_right power (Real.exp_pos _).le)
  apply h.trans_eq
  rw [mul_pow,mul_assoc,←Real.exp_nat_mul,←Real.exp_add]
  congr 2
  dsimp [c]; ring

/-- All samples having absolute cumulative error at least m ε. -/
noncomputable def bad (m : ℕ) (X : α→ℝ) (ε : ℝ) :=
  univ.filter (fun s : Fin m→α => m*ε≤|centered X s|)

theorem bad_card (m : ℕ) (X : α→ℝ) (bounded : ∀i,|X i|≤1) {ε : ℝ} (pos : 0≤ε) :
    ((bad m X ε).card:ℝ) ≤ (Fintype.card α:ℝ)^m * (2*Real.exp (-(m:ℝ)*ε^2/2)) := by
  let Y (x : α):= -X x
  have meanY : mean Y= -mean X := by simp [mean,Y,neg_div]
  have neg (s : Fin m→α) : centered Y s= -centered X s := by
    simp only [centered,meanY,Y,←sum_neg_distrib,neg_sub_neg,neg_sub]
  have cover : bad m X ε ⊆ upper m X ε∪upper m Y ε := by
    intro s hs
    simp only [bad,mem_filter,mem_univ,true_and,le_abs] at hs
    simp only [upper,mem_filter,mem_union,mem_univ,true_and,neg]
    rcases hs with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have card : ((bad m X ε).card:ℝ)≤(upper m X ε).card+((upper m Y ε).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans (card_union_le ..)
  have left:=upper_card m X bounded pos
  have right:=upper_card m Y (fun i=>by simpa only [Y,abs_neg] using bounded i) pos
  linarith only [card,left,right]

end PrimeFactors.FiniteScoreConcentration
