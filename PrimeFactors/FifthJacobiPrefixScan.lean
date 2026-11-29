import PrimeFactors.QuarterJacobiPrefixGrid

/-! # The first fifth suffices for the abstract Jacobi prefix constraints

For N/5 < t ≤ N/4, reflection after doubling twice sends t to N−4t ≤ N/5.
The replacement indices form one arithmetic progression. -/

namespace PrimeFactors.FifthJacobiPrefixScan

open Finset JacobiProgressionWeights
open private PrimeFactors.QuarterJacobiPrefixGrid.symbol_double
  PrimeFactors.QuarterJacobiPrefixGrid.symbol_mirror from PrimeFactors.QuarterJacobiPrefixGrid

/-- The reflected indices needed to complete a prefix ending at X, inclusive. -/
noncomputable def lane (N X : ℕ) : Finset ℕ :=
  (Ico (N-4*X) (N-4*(N/5))).filter (fun s => s%4=N%4)

theorem lane_bound {N X s : ℕ} (quarter : X≤N/4) (mem : s∈lane N X) : s≤N/5 := by
  simp only [lane,mem_filter,mem_Ico] at mem
  omega

/-- Generic upper bound. The original list is read up to the fifth, and
the same small values on a single residue class supply the remaining mass. -/
theorem scan {N X : ℕ} (quarter : X≤N/4) (f : ℕ → ℤ)
    (reflect : ∀ t≤N, f (N-t)=f t) (double : ∀ t, f (2*t)=f t) :
    (∑ t∈range (X+1),f t) = (∑ t∈range (min X (N/5)+1),f t) + ∑ s∈lane N X,f s := by
  have split : range (X+1) = range (min X (N/5)+1) ∪ Ioc (N/5) X := by
    ext t
    simp only [mem_range,mem_union,mem_Ioc]
    omega
  have sep : Disjoint (range (min X (N/5)+1)) (Ioc (N/5) X) := by
    apply disjoint_left.mpr
    intro t ht hx
    simp only [mem_range,mem_Ioc] at ht hx
    omega
  rw [split,sum_union sep,add_right_inj]
  apply sum_nbij' (fun t => N-4*t) (fun s => (N-s)/4)
  · intro t ht
    simp only [lane,mem_filter,mem_Ico,mem_Ioc] at *
    omega
  · intro s hs
    simp only [lane,mem_filter,mem_Ico,mem_Ioc] at *
    omega
  · intro t ht
    simp only [mem_Ioc] at ht
    omega
  · intro s hs
    simp only [lane,mem_filter,mem_Ico] at hs
    omega
  · intro t ht
    have cap := (mem_Ioc.mp ht).2
    rw [reflect _ (by omega : 4*t≤N),show 4*t=2*(2*t) by omega,double,double]

/-- Applied to the actual Jacobi character. A nonsquare assumption is only
needed for the preceding quarter-grid transform. -/
theorem jacobi_scan {N X : ℕ} (one : N%8=1) (quarter : X≤N/4) :
    prefixSum N (X+1) = prefixSum N (min X (N/5)+1) +
      ∑ s∈lane N X,jacobiSym (s:ℤ) N :=
  scan quarter (fun t => jacobiSym (t:ℤ) N)
    (fun _ le => PrimeFactors.QuarterJacobiPrefixGrid.symbol_mirror one (Nat.sub_add_cancel le))
    (PrimeFactors.QuarterJacobiPrefixGrid.symbol_double one)

/-- The only assumptions in the lower bound are linear symmetries and
cancellation over a full period. No multiplicativity at odd primes is assumed. -/
structure Symmetries (N : ℕ) (f : ℕ → ℤ) : Prop where
  period : Function.Periodic f N
  zero : f 0 = 0
  reflect : ∀ t ≤ N, f (N-t) = f t
  double : ∀ t, f (2*t) = f t
  mass : ∑ t∈range N, f t = 0

private def raw (h t : ℕ) : ℤ :=
  if t=5*h ∨ t=10*h then 2 else if t=3*h ∨ t=6*h ∨ t=9*h ∨ t=12*h then -1 else 0

/-- Two orbits have sizes two and four, and receive weights +2 and −1. -/
def control (h t : ℕ) : ℤ := raw h (t%(15*h))

private theorem raw_form (h t : ℕ) (hp : 0<h) :
    raw h t = (if t=5*h then 2 else 0)+(if t=10*h then 2 else 0)-
      (if t=3*h then 1 else 0)-(if t=6*h then 1 else 0)-
      (if t=9*h then 1 else 0)-(if t=12*h then 1 else 0) := by
  unfold raw
  split_ifs <;> omega

private theorem control_mass {h X : ℕ} (hp : 0<h) (cap : X≤15*h) :
    ∑ t∈range X, control h t =
      (if 5*h<X then 2 else 0)+(if 10*h<X then 2 else 0)-
      (if 3*h<X then 1 else 0)-(if 6*h<X then 1 else 0)-
      (if 9*h<X then 1 else 0)-(if 12*h<X then 1 else 0) := by
  have expand : (∑ t∈range X,control h t) = ∑ t∈range X,raw h t := by
    apply sum_congr rfl
    intro t ht
    simp [control,Nat.mod_eq_of_lt ((mem_range.mp ht).trans_le cap)]
  rw [expand]
  simp only [raw_form _ _ hp,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_range]

theorem control_symmetries {h : ℕ} (hp : 0<h) (odd : Odd h) : Symmetries (15*h) (control h) := by
  have perp : Function.Periodic (control h) (15*h) := by intro t; simp [control]
  refine ⟨perp, ?_, ?_, ?_, ?_⟩
  · simp only [control,Nat.zero_mod,raw]
    split_ifs <;> omega
  · intro t le
    rcases eq_or_lt_of_le le with rfl|lt
    · simp [control]
    by_cases z : t=0
    · simp [z,control]
    have interior : 15*h-t<15*h := by omega
    simp only [control,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt interior,raw]
    split_ifs <;> omega
  · intro t
    let u:=t%(15*h)
    have small : u<15*h := Nat.mod_lt _ (by omega)
    have rem : (2*t)%(15*h)=(2*u)%(15*h) := by simp [u,Nat.mul_mod]
    change raw h ((2*t)%(15*h)) = raw h u
    rw [rem]
    obtain ⟨z,hz⟩ := odd
    by_cases lo : 2*u<15*h
    · rw [Nat.mod_eq_of_lt lo]
      unfold raw
      split_ifs <;> omega
    have hi : (2*u)%(15*h)=2*u-15*h := by
      rw [Nat.mod_eq_sub_mod (by omega : 15*h≤2*u), Nat.mod_eq_of_lt (by omega)]
    rw [hi]
    unfold raw
    split_ifs <;> omega
  · rw [control_mass hp le_rfl]
    split_ifs <;> omega

/-- Every observed value before N/5 agrees with the zero sequence. The
quarter prefix and the three-eighths prefix both distinguish them. -/
theorem control_prefixes {h : ℕ} (hp : 0<h) :
    (∀ t<3*h, control h t=0) ∧
    (∑ t∈range (endpoint (15*h) 4 1),control h t) = -1 ∧
    (∑ t∈range (endpoint (15*h) 8 1),control h t) = 0 ∧
    (∑ t∈range (endpoint (15*h) 8 3),control h t) = 1 := by
  constructor
  · intro t lt
    simp only [control,Nat.mod_eq_of_lt (by omega : t<15*h),raw]
    split_ifs <;> omega
  · unfold endpoint
    simp only [one_mul]
    constructor
    · rw [control_mass hp (by omega)]
      split_ifs <;> omega
    constructor <;> rw [control_mass hp (by omega)] <;> split_ifs <;> omega

/-- An unbounded family of eligible moduli. Each is 1 modulo 8 and 6
modulo 9, the latter excluding a square. -/
theorem sharp_family (b : ℕ) :
    let h:=7+72*b
    let N:=15*h
    N%8=1 ∧ ¬IsSquare N ∧ Symmetries N (control h) ∧
    (∀ t<N/5, control h t=0) ∧
    (∑ t∈range (endpoint N 4 1),control h t) = -1 ∧
    (∑ t∈range (endpoint N 8 1),control h t) = 0 ∧
    (∑ t∈range (endpoint N 8 3),control h t) = 1 := by
  dsimp only
  have hs := control_prefixes (h:=7+72*b) (by omega)
  refine ⟨by omega, ?_, control_symmetries (by omega) (Nat.odd_iff.mpr (by omega)),
    (fun t ht => hs.1 t (by omega)),hs.2⟩
  rintro ⟨u,eq⟩
  have modn : (u%9*(u%9))%9=6 := by rw [←Nat.mul_mod,←eq]; omega
  have tab : ∀ r : Fin 9, (r.val*r.val)%9≠6 := by decide
  exact tab ⟨u%9,Nat.mod_lt _ (by decide)⟩ modn

end PrimeFactors.FifthJacobiPrefixScan
