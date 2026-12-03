import PrimeFactors.IntegerLaneWindowWork
import Mathlib.NumberTheory.Wilson

/-! Finite differences of a literal zero/nonzero observation.
The Boolean mask on a prime cycle has maximal polynomial degree in the
matching characteristic. In every different prime characteristic no positive
order of its differences can vanish identically. -/
noncomputable section
namespace PrimeFactors.CubicHasseBooleanDifferences
open Finset Polynomial Function
open scoped Polynomial
open private next_degree next_coeff from PrimeFactors.IntegerLaneWindowWork
variable {q : ℕ} [Fact q.Prime]

/-- The mask takes value one on `S` and zero off `S`. -/
noncomputable def mask (K : Type*) [Zero K] [One K] (S : Finset (ZMod q)) (x : ZMod q) : K :=
  if x∈S then 1 else 0

noncomputable def representative (S : Finset (ZMod q)) : (ZMod q)[X] :=
  ∑ y ∈ S, (1-(X+C (-y))^(q-1))

theorem represents (S : Finset (ZMod q)) (x : ZMod q) :
    (representative S).eval x=mask (ZMod q) S x := by
  have pos := (Fact.out : q.Prime).two_le
  simp only [representative,eval_finset_sum,eval_sub,eval_pow,eval_add,eval_X,eval_C,eval_one]
  have term (y : ZMod q) : 1-(x+-y)^(q-1)=if y=x then 1 else 0 := by
    by_cases e : y=x
    · simp [e,zero_pow (show q-1≠0 by omega)]
    · have h : x+-y≠0 := by simpa [←sub_eq_add_neg,sub_eq_zero] using Ne.symm e
      simp [e,ZMod.pow_card_sub_one_eq_one h]
  simp [term,mask]

theorem coefficient (S : Finset (ZMod q)) :
    (representative S).coeff (q-1)=-(S.card:ZMod q) := by
  have pos := (Fact.out : q.Prime).two_le
  simp only [representative,finset_sum_coeff,coeff_sub,coeff_one,if_neg (show q-1≠0 by omega),
    coeff_X_add_C_pow,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,mul_one,zero_sub,
    sum_neg_distrib,sum_const,nsmul_one]

private theorem degree_bound (S : Finset (ZMod q)) : (representative S).natDegree≤q-1 := by
  apply natDegree_sum_le_of_forall_le
  intro y _
  exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp only [natDegree_pow,natDegree_X_add_C,Nat.mul_one,le_refl]))

private theorem nz_count (S : Finset (ZMod q)) (nonempty : S.Nonempty) (proper : S.card<q) :
    (S.card:ZMod q)≠0 := by
  rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
  exact Nat.not_dvd_of_pos_of_lt (card_pos.mpr nonempty) proper

theorem degree (S : Finset (ZMod q)) (nonempty : S.Nonempty) (proper : S.card<q) :
    (representative S).natDegree=q-1 := by
  apply (degree_bound S).antisymm
  apply le_natDegree_of_ne_zero
  rw [coefficient]
  exact neg_ne_zero.mpr (nz_count S nonempty proper)

/-- Every nonzero stride gives the same top difference, the number of zeros.
For order at least `q` the matching-characteristic difference is zero. -/
theorem peak (S : Finset (ZMod q)) {step : ZMod q} (unit : step≠0) (x : ZMod q) :
    (fwdDiff step)^[q-1] (mask (ZMod q) S) x=S.card ∧
      ∀k,q≤k → (fwdDiff step)^[k] (mask (ZMod q) S) x=0 := by
  have eq : mask (ZMod q) S=fun t => (representative S).eval t := funext (fun t => (represents S t).symm)
  rw [eq]
  constructor
  · rw [IntegerLaneWindowWork.top_difference (degree_bound S),coefficient,ZMod.wilsons_lemma,
      ZMod.pow_card_sub_one_eq_one unit];ring
  · intro k le
    have bound := degree_bound S
    have qp := (Fact.out : q.Prime).pos
    rw [IntegerLaneWindowWork.top_difference (by omega : (representative S).natDegree≤k),
      coeff_eq_zero_of_natDegree_lt (by omega),mul_zero]

private theorem residual (P : (ZMod q)[X]) {d : ℕ} (bound : P.natDegree≤d) (top : P.coeff d≠0)
    (small : d<q) {step : ZMod q} (unit : step≠0) (k : ℕ) (fit : k≤d) :
    ∃G : (ZMod q)[X], G.natDegree≤d-k ∧ G.coeff (d-k)≠0 ∧
      (fwdDiff step)^[k] (fun t => P.eval t)=fun t => G.eval t := by
  induction k with
  | zero => exact ⟨P,by simpa using bound,by simpa using top,rfl⟩
  | succ k ih =>
    obtain ⟨G,le,nz,ident⟩:=ih (by omega)
    let i := d-(k+1)
    have e : d-k=i+1 := by dsimp [i]; omega
    rw [e] at le nz
    refine ⟨taylor step G-G,next_degree le step,?_,?_⟩
    · change (taylor step G-G).coeff i≠0
      rw [next_coeff le]
      have hn : ((i+1:ℕ):ZMod q)≠0 := by
        rw [ne_eq,ZMod.natCast_zmod_eq_zero_iff_dvd]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      exact mul_ne_zero (mul_ne_zero hn unit) nz
    · rw [iterate_succ_apply',ident]
      funext t
      simp [fwdDiff,taylor_eval,add_comm]

/-- At least `k+1` starting sites survive in the field of characteristic q. -/
theorem support (S : Finset (ZMod q)) (nonempty : S.Nonempty) (proper : S.card<q)
    {step : ZMod q} (unit : step≠0) (k : ℕ) (small : k<q) :
    k+1 ≤ (univ.filter fun t => (fwdDiff step)^[k] (mask (ZMod q) S) t ≠ 0).card := by
  have qp := (Fact.out : q.Prime).pos
  obtain ⟨G,gb,gn,ge⟩ := residual (representative S) (degree_bound S)
    (by rw [coefficient];exact neg_ne_zero.mpr (nz_count S nonempty proper)) (by omega) unit k (by omega)
  simp only [represents] at ge
  rw [ge]
  have non : G≠0 := by intro z; simp [z] at gn
  have cap : (univ.filter fun t : ZMod q => G.eval t=0).card≤G.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht; exact (mem_roots non).mpr (mem_filter.mp ht).2
  have all := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun t : ZMod q => G.eval t=0)
  rw [card_univ,ZMod.card] at all
  change k+1≤(univ.filter fun t : ZMod q => ¬G.eval t=0).card
  omega

/-- A singleton attains the support bound at every order below q. Only the
`k+1` translates whose stencil contains the distinguished point can contribute. -/
theorem singleton_support (a : ZMod q) {step : ZMod q} (unit : step≠0) (k : ℕ) (small : k<q) :
    (univ.filter fun t => (fwdDiff step)^[k] (mask (ZMod q) {a}) t≠0).card=k+1 := by
  have low := support ({a} : Finset (ZMod q)) (singleton_nonempty a)
    (by simpa using (Fact.out : q.Prime).one_lt) unit k small
  apply le_antisymm _ low
  let stencil := (range (k+1)).image (fun j : ℕ => a-j • step)
  have sub : (univ.filter fun t : ZMod q => (fwdDiff step)^[k] (mask (ZMod q) {a}) t≠0)⊆stencil := by
    intro t ht
    by_contra miss
    apply (mem_filter.mp ht).2
    rw [fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro j hj
    have h : t+j • step≠a := by
      intro eq
      exact miss (mem_image.mpr ⟨j,hj,by rw [←eq]; abel⟩)
    have z : mask (ZMod q) {a} (t+j • step)=0 := by unfold mask; rw [if_neg (by simpa only [mem_singleton] using h)]
    rw [z,smul_zero]
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

/-- An unknown fixed affine change of a *numerical* reading scales every
positive difference by the same multiplier. -/
theorem affine_numeric {A K : Type*} [AddCommGroup A] [CommRing K] (h : A) (f : A→K)
    (a b : K) (k : ℕ) : (fwdDiff h)^[k+1] (fun t => a*f t+b)=fun t => a*(fwdDiff h)^[k+1] f t := by
  have first : fwdDiff h (fun t => a*f t+b)=a • fwdDiff h f := by funext t; simp [fwdDiff];ring
  rw [iterate_succ_apply,iterate_succ_apply,first,fwdDiff_iter_const_smul]
  rfl

private theorem summed {K : Type*} [Field K] (f : ZMod q→K) : (∑t, fwdDiff 1 f t)=0 := by
  simp only [fwdDiff, sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight (1:ZMod q)) f)

private theorem constant_of_first {K : Type*} [Field K] (f : ZMod q→K)
    (zero : ∀t,fwdDiff 1 f t=0) : ∀t,f t=f 0 := by
  intro t
  rw [←ZMod.natCast_zmod_val t]
  generalize t.val=n
  induction n with
  | zero => simp
  | succ k ih =>
    have e := sub_eq_zero.mp (zero (k:ZMod q))
    simpa only [Nat.cast_succ,ih] using e

/-- In a field in which q is invertible, a polynomial-order cutoff on the
whole cycle forces the original function to be constant. -/
theorem constant_of_vanishing {K : Type*} [Field K] (invertible : (q:K)≠0)
    (f : ZMod q→K) (k : ℕ) (zero : ∀t,(fwdDiff 1)^[k] f t=0) : ∀t,f t=f 0 := by
  induction k with
  | zero => intro t; exact (zero t).trans (zero 0).symm
  | succ k ih =>
    simp only [iterate_succ_apply'] at zero
    have c := constant_of_first _ zero
    cases k with
    | zero => exact c
    | succ i =>
      apply ih
      have z := summed ((fwdDiff 1)^[i] f)
      have val : (q:K)*((fwdDiff 1)^[i+1] f 0)=0 := by
        rw [←show ∑ _ : ZMod q, (fwdDiff 1)^[i+1] f 0 = (q:K)*((fwdDiff 1)^[i+1] f 0) by
          simp [nsmul_eq_mul,ZMod.card]]
        convert z using 1
        apply sum_congr rfl
        intro t _
        simpa only [iterate_succ_apply'] using (c t).symm
      intro t
      exact (c t).trans ((mul_eq_zero.mp val).resolve_left invertible)

end PrimeFactors.CubicHasseBooleanDifferences
