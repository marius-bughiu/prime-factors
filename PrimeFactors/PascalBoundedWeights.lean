import PrimeFactors.PascalWeightCriterion
import Mathlib.Algebra.Ring.Periodic

/-! Bounded integer weights admitting an all-length Pascal multiplier are
eventually constant, with zero cumulative deviation at the start of the tail. -/
namespace PrimeFactors.PascalBoundedWeights

open Finset Polynomial PascalWeightCriterion
open scoped Polynomial

def Works (w : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (N : ℕ), 0<N → ∀ (G : ℤ[X]) L, (N:ℤ)∣(t:ℤ)*discrepancy w G N L

def BalancedTail (w : ℕ → ℤ) (K : ℕ) (c : ℤ) : Prop :=
  mass w K=(K:ℤ)*c ∧ ∀ k, K≤k → w k=c

def cutoff (t span : ℕ) := max 1 (t*span)

private noncomputable def mean (w : ℕ → ℤ) (t k : ℕ) : ℤ := (t:ℤ)*mass w k/(k:ℤ)

private theorem mass_bounds (w : ℕ → ℤ) {lo : ℤ} {span : ℕ}
    (bounds : ∀ i, lo≤w i ∧ w i≤lo+span) (k : ℕ) :
    (k:ℤ)*lo≤mass w k ∧ mass w k≤(k:ℤ)*(lo+span) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    obtain ⟨m,M⟩:=ih
    obtain ⟨b,B⟩:=bounds k
    simp only [mass,sum_range_succ,Nat.cast_succ] at *
    constructor <;> linarith

private theorem mean_exact {w : ℕ → ℤ} {t k : ℕ} (hk : 0<k)
    (div : (k:ℤ)∣(t:ℤ)*mass w k) : (k:ℤ)*mean w t k=(t:ℤ)*mass w k := by
  obtain ⟨z,hz⟩:=div
  rw [mean,hz,Int.mul_ediv_cancel_left _ (show (k:ℤ)≠0 by exact_mod_cast hk.ne')]

private theorem mean_bounds {w : ℕ → ℤ} {lo : ℤ} {span t k : ℕ}
    (bounds : ∀ i, lo≤w i ∧ w i≤lo+span) (hk : 0<k)
    (eq : (k:ℤ)*mean w t k=(t:ℤ)*mass w k) :
    (t:ℤ)*lo≤mean w t k ∧ mean w t k≤(t:ℤ)*(lo+span) := by
  obtain ⟨small,large⟩ := mass_bounds w bounds k
  have pos : (0:ℤ)<k := by exact_mod_cast hk
  have tpos : (0:ℤ)≤t := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ pos
    rw [eq]
    calc
      _ = (t:ℤ)*((k:ℤ)*lo) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left small tpos
  · apply le_of_mul_le_mul_left _ pos
    rw [eq]
    calc
      _ ≤ (t:ℤ)*((k:ℤ)*(lo+span)) := mul_le_mul_of_nonneg_left large tpos
      _ = _ := by ring

/-- Two consecutive integral scaled averages cannot differ at length beyond
t times the width of the weight interval. Only these two masses are needed. -/
private theorem freeze {w : ℕ → ℤ} {lo : ℤ} {span t k : ℕ}
    (bounds : ∀ i, lo≤w i ∧ w i≤lo+span) (hk : 0<k) (late : t*span<k+1)
    (cur : (k:ℤ) ∣ (t:ℤ)*mass w k) (next : ((k+1:ℕ):ℤ) ∣ (t:ℤ)*mass w (k+1)) :
    mean w t (k+1)=mean w t k ∧ (t:ℤ)*w k=mean w t k := by
  have ec := mean_exact hk cur
  have en := mean_exact (Nat.succ_pos k) next
  obtain ⟨ma,mA⟩ := mean_bounds bounds hk ec
  obtain ⟨wa,wA⟩ := bounds k
  have eq : ((k+1:ℕ):ℤ)*(mean w t (k+1)-mean w t k)=(t:ℤ)*w k-mean w t k := by
    simp only [mass,sum_range_succ,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at en ec ⊢
    linear_combination en-ec
  have zz : (0:ℤ)≤t := by positivity
  have a := mul_le_mul_of_nonneg_left wa zz
  have b := mul_le_mul_of_nonneg_left wA zz
  have threshold : (t:ℤ)*span < ((k+1:ℕ):ℤ) := by exact_mod_cast late
  have kn : (0:ℤ)≤((k+1:ℕ):ℤ) := by positivity
  have locked : mean w t (k+1)=mean w t k := by
    rcases lt_trichotomy (mean w t (k+1)) (mean w t k) with neg|equal|pos
    · have h := mul_le_mul_of_nonneg_left (show mean w t (k+1)-mean w t k≤-1 by omega) kn
      rw [eq] at h
      linarith
    · exact equal
    · have h := mul_le_mul_of_nonneg_left (show 1≤mean w t (k+1)-mean w t k by omega) kn
      rw [eq,mul_one] at h
      linarith
  rw [locked,sub_self,mul_zero] at eq
  exact ⟨locked,by omega⟩

/-- At the explicit cutoff the tail already has zero total deviation. -/
theorem rigidity {w : ℕ → ℤ} {lo : ℤ} {span t : ℕ}
    (bounds : ∀ i, lo≤w i ∧ w i≤lo+span) (pos : 0<t) (all : Works w t) :
    BalancedTail w (cutoff t span) (w (cutoff t span)) := by
  let K := cutoff t span
  have one : 1≤K := le_max_left _ _
  have cap : t*span≤K := le_max_right _ _
  have law := (universal w (t:ℤ)).mp all
  have step (k : ℕ) (late : K≤k) : mean w t (k+1)=mean w t k ∧ (t:ℤ)*w k=mean w t k := by
    have cur := law (k-1)
    rw [show k-1+1=k by omega] at cur
    exact freeze bounds (by omega) (by omega) cur (law k)
  have same (k : ℕ) (late : K≤k) : mean w t k=mean w t K := by
    induction k,late using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (step k hk).1.trans ih
  have positive : (t:ℤ)≠0 := by exact_mod_cast pos.ne'
  have fixedK := (step K le_rfl).2
  constructor
  · have cur := law (K-1)
    rw [show K-1+1=K by omega] at cur
    have ec := mean_exact (by omega : 0<K) cur
    change mass w K=(K:ℤ)*w K
    apply mul_left_cancel₀ positive
    linear_combination -ec - (K:ℤ)*fixedK
  · intro k late
    exact mul_left_cancel₀ positive ((step k late).2.trans ((same k late).trans fixedK.symm))

private theorem tail_mass {w : ℕ → ℤ} {K : ℕ} {c : ℤ} (tail : BalancedTail w K c)
    (k : ℕ) (late : K≤k) : mass w k=(k:ℤ)*c := by
  induction k,late using Nat.le_induction with
  | base => exact tail.1
  | succ k hk ih =>
    simp only [mass,sum_range_succ,Nat.cast_add,Nat.cast_one] at ih ⊢
    rw [ih,tail.2 _ hk]
    ring

/-- K! suffices once the deviation sums to zero at a constant tail. -/
theorem tail_works {w : ℕ → ℤ} {K : ℕ} {c : ℤ} (tail : BalancedTail w K c) :
    Works w K.factorial := by
  apply (universal w (K.factorial:ℤ)).mpr
  intro i
  by_cases late : K ≤ i+1
  · rw [tail_mass tail _ late]
    exact ⟨(K.factorial:ℤ)*c,by ring⟩
  · exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial (Nat.succ_pos i) (by omega))) _

/-- Bounded integer weights have a fixed positive multiplier at every length
exactly when a constant tail begins at its own cumulative average. -/
theorem classification {w : ℕ → ℤ} {lo : ℤ} {span : ℕ} (bounds : ∀ i, lo≤w i ∧ w i≤lo+span) :
    (∃ t : ℕ, 0<t ∧ Works w t) ↔ ∃ K c, BalancedTail w K c := by
  constructor
  · rintro ⟨t,pos,all⟩
    exact ⟨_,_,rigidity bounds pos all⟩
  · rintro ⟨K,c,tail⟩
    exact ⟨K.factorial,Nat.factorial_pos _,tail_works tail⟩

/-- A periodic bounded profile returning to a constant tail has that value
at every earlier index as well. Periodicity supplies its own finite bound. -/
theorem periodic_constant {w : ℕ → ℤ} {T t : ℕ} (period : Function.Periodic w T)
    (period_pos : 0<T) (pos : 0<t) (all : Works w t) : ∀ k, w k=w 0 := by
  let S := ∑ i ∈ range T, (w i).natAbs
  have bounds (k : ℕ) : -(S:ℤ)≤w k ∧ w k ≤ -(S:ℤ)+(2*S:ℕ) := by
    have shift := period.nat_mul (k/T) (k%T)
    simp only [Nat.cast_id] at shift
    rw [Nat.mul_comm (k/T),Nat.mod_add_div] at shift
    have le : (w (k%T)).natAbs≤S := single_le_sum (fun i _=>Nat.zero_le (w i).natAbs)
      (mem_range.mpr (Nat.mod_lt k period_pos))
    rw [←shift] at le
    have cast : ((w k).natAbs:ℤ)≤(S:ℤ) := by exact_mod_cast le
    rw [Int.natCast_natAbs,abs_le] at cast
    push_cast
    omega
  let K := cutoff t (2*S)
  have tail := rigidity bounds pos all
  have place : K≤K*T := Nat.le_mul_of_pos_right _ period_pos
  have constant (k : ℕ) : w k=w K := by
    have shift := period.nat_mul K k
    simp only [Nat.cast_id] at shift
    exact shift.symm.trans (tail.2 _ (place.trans (Nat.le_add_left _ _)))
  exact fun k=>(constant k).trans (constant 0).symm

/-- Two permitted values leave no possibility of compensating a transient
away from the terminal value. This includes arbitrary binary selectors. -/
theorem two_values_constant {w : ℕ → ℤ} {a : ℤ} {span t : ℕ}
    (values : ∀ k, w k=a ∨ w k=a+span) (pos : 0<t) (all : Works w t) : ∀ k, w k=w 0 := by
  have bounds (k : ℕ) : a≤w k ∧ w k≤a+span := by rcases values k with low|high <;> omega
  let K := cutoff t span
  have tail : BalancedTail w K (w K) := rigidity bounds pos all
  have massK := tail.1
  unfold mass at massK
  have constant (k : ℕ) : w k=w K := by
    by_cases early : k<K
    · rcases values K with low|high
      · have ge (i : ℕ) : 0≤w i-w K := by have := (bounds i).1;omega
        have total : ∑ i ∈ range K, (w i-w K)=0 := by
          rw [sum_sub_distrib,massK,sum_const,card_range,nsmul_eq_mul,sub_self]
        have := (sum_eq_zero_iff_of_nonneg (fun i _=>ge i)).mp total k (mem_range.mpr early)
        omega
      · have ge (i : ℕ) : 0≤w K-w i := by have := (bounds i).2;omega
        have total : ∑ i ∈ range K, (w K-w i)=0 := by
          rw [sum_sub_distrib,massK,sum_const,card_range,nsmul_eq_mul,sub_self]
        have := (sum_eq_zero_iff_of_nonneg (fun i _=>ge i)).mp total k (mem_range.mpr early)
        omega
    · exact tail.2 k (by omega)
  exact fun k=>(constant k).trans (constant 0).symm

end PrimeFactors.PascalBoundedWeights
