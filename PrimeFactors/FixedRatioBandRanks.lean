import PrimeFactors.FixedRatioBandExamples

/-!
# The position of the genuine sum on two previously certified products

In an interval wide enough to retain the stationary point after rounding
the factor coordinate, the first label is the ceiling of √(24N). This
computes the index of a known genuine label without enumerating the row.
-/
namespace PrimeFactors.FixedRatioBandRanks

open QuotientStripTraceWidth QuotientStripFixedRationalPrimeBand FixedRatioBandExamples
open private unrounded from PrimeFactors.QuotientStripTraceWidth
open PlantedHeightExample (smallerFactor largerFactor)
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] hits MixedPrefixSample.eligible MixedPrefixSample.primes

theorem bottom {N : ℕ} {r : ℝ} (pos : 0<N) (rn : 0≤r) (small : r≤1/2)
    (room : 6≤Real.sqrt N*r) :
    lowerTrace (Real.sqrt N) (3/2-r) (3/2+r) 3 2 = ⌈Real.sqrt (24*(N:ℝ))⌉ := by
  let K := Real.sqrt (N:ℝ)
  let c : ℝ := 3/2
  let s := K/Real.sqrt c
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have ks : K^2=(N:ℝ) := Real.sq_sqrt (by positivity)
  have cp : 0<Real.sqrt c := Real.sqrt_pos.mpr (by norm_num [c])
  have cs : (Real.sqrt c)^2=c := Real.sq_sqrt (by norm_num [c])
  have sp : 0<s := div_pos kp cp
  have sq : 3*s^2=2*K^2 := by
    dsimp only [s]
    rw [div_pow,cs]
    dsimp [c]
    ring
  have lower := unrounded (K:=K) (low:=c) (high:=c+r) kp (by norm_num [c])
    (by linarith) (by dsimp [c]; linarith)
  have upper := unrounded (K:=K) (low:=c-r) (high:=c) kp (by dsimp [c]; linarith)
    (by linarith) (by norm_num [c])
  change 6≤K*r at room
  have sl : (firstX K (c+r):ℝ)≤s := by
    dsimp only [s,firstX]
    linarith only [lower,room,Int.ceil_lt_add_one (K/Real.sqrt (c+r))]
  have sh : s≤(lastX K (c-r):ℝ) := by
    dsimp only [s,lastX]
    linarith only [upper,room,Int.lt_floor_add_one (K/Real.sqrt (c-r))]
  have root : Real.sqrt (2*K^2/3)=s := (Real.sqrt_eq_iff_eq_sq (by positivity) sp.le).mpr
    (by linarith only [sq])
  have fp : (0:ℝ)<firstX K (c+r) := (div_pos kp (Real.sqrt_pos.mpr (by dsimp [c]; linarith))).trans_le
    (Int.le_ceil _)
  have ep := (endpoint_formula (K:=K) (low:=c-r) (high:=c+r) 3 2 fp
    (by exact_mod_cast sl.trans sh)).1
  have min_at : minimizingX K 3 2 (firstX K (c+r)) (lastX K (c-r))=s := by
    simp only [minimizingX,show (3:ℕ)≠0 by decide,if_false,Nat.cast_ofNat,root,
      min_eq_right sh,max_eq_right sl]
  rw [min_at] at ep
  change lowerTrace K (c-r) (c+r) 3 2=_
  rw [ep]
  congr 1
  have eq : trace K 3 2 s=6*s := by
    unfold trace
    push_cast
    field_simp
    nlinarith only [sq]
  rw [eq,eq_comm]
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by nlinarith only [sq,ks])

private theorem first_integer {N v : ℕ} (vp : 0<v)
    (before : (v-1)^2<24*N) (after : 24*N≤v^2) :
    ⌈Real.sqrt (24*(N:ℝ))⌉=(v:ℤ) := by
  apply Int.ceil_eq_iff.mpr
  push_cast
  have a : ((v:ℝ)-1)^2<24*N := by
    have h : (((v-1:ℕ):ℝ))^2<24*N := by exact_mod_cast before
    simpa [Nat.cast_sub (show 1≤v by omega)] using h
  have vp' : (1:ℝ)≤v := by exact_mod_cast vp
  exact ⟨(Real.lt_sqrt (sub_nonneg.mpr vp')).mpr a,
    Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast after⟩⟩

/-- One-based increasing position of the actual sum. Membership is checked
by the two previously certified examples. -/
noncomputable def position (p q w : ℕ) : ℤ :=
    (3*p+2*q:ℕ)-lowerTrace (Real.sqrt ((p*q:ℕ):ℝ)) (3/2-radius w) (3/2+radius w) 3 2+1

/-- For a pair whose genuine sum belongs to the row, this inequality says
exactly when that sum is in the first B consecutive integer labels. -/
theorem within_budget {p q w B : ℕ} (pos : 0<p*q) (small : radius w≤1/2)
    (room : 6≤Real.sqrt ((p*q:ℕ):ℝ)*radius w) (budget : B≤3*p+2*q)
    (member : ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w) :
    (1≤position p q w ∧ position p q w≤(B:ℤ)) ↔
      (3*(p:ℤ)-2*q)^2+(B:ℤ)^2<2*B*(3*(p:ℤ)+2*q) := by
  let z : ℤ := (3*p+2*q:ℕ)
  have nonnegative : (0:ℤ)≤z-B := sub_nonneg.mpr (by dsimp only [z]; exact_mod_cast budget)
  have first := (Finset.mem_Icc.mp member).1
  have one : 1≤position p q w := by unfold position; omega
  rw [and_iff_right one]
  unfold position
  rw [bottom pos (by unfold radius; positivity) small room]
  change z-⌈Real.sqrt (24*((p*q:ℕ):ℝ))⌉+1≤B ↔ _
  rw [show z-⌈Real.sqrt (24*((p*q:ℕ):ℝ))⌉+1≤B ↔ z-B<⌈Real.sqrt (24*((p*q:ℕ):ℝ))⌉ by omega,
    Int.lt_ceil, Real.lt_sqrt (by exact_mod_cast nonnegative : (0:ℝ)≤((z-(B:ℤ):ℤ):ℝ))]
  have cast : (((z-(B:ℤ):ℤ):ℝ)^2 < 24*((p*q:ℕ):ℝ)) ↔ (z-B)^2<24*(p*q:ℕ) := by
    exact_mod_cast Iff.rfl
  rw [cast]
  dsimp only [z]
  push_cast
  constructor <;> intro h <;> linarith only [h]

/-- A certified gap from the first integer gives the exact index of the genuine sum. -/
theorem position_of_offset {p q w k : ℕ} (covered : (p,q)∈hits w)
    (width : w=5 ∨ w=15) (kv : 0<3*p+2*q-k) (ko : k≤3*p+2*q)
    (below : (3*p+2*q-k-1)^2<24*(p*q)) (above : 24*(p*q)≤(3*p+2*q-k)^2) :
    position p q w=(k:ℤ)+1 ∧ ((3*p+2*q:ℕ):ℤ)∈labels (p*q) w := by
  obtain ⟨hp,hq,_,full,_⟩ := hit_spec covered
  have big : (2:ℝ)^1023≤Real.sqrt ((p*q:ℕ):ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr
      ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast full))
  push_cast at big
  constructor
  · unfold position
    rw [bottom (Nat.mul_pos hp.pos hq.pos) (by unfold radius; positivity)
      (by rcases width with rfl|rfl <;> norm_num [radius])
      (by rcases width with rfl|rfl <;> dsimp only [radius] <;> push_cast <;> linarith only [big]),
      first_integer kv below above, Nat.cast_sub ko]
    omega
  · exact true_label (by omega) covered

/-- In the narrower band, the first fixture succeeds on its first integer
and the second on its 30,528th integer, in increasing order without screening. -/
theorem narrow_positions :
    (position smallerFactor largerFactor 5=1 ∧
      ((3*smallerFactor+2*largerFactor:ℕ):ℤ)∈labels (smallerFactor*largerFactor) 5) ∧
    (position interiorSmaller interiorLarger 5=30528 ∧
      ((3*interiorSmaller+2*interiorLarger:ℕ):ℤ)∈labels (interiorSmaller*interiorLarger) 5) := by
  obtain ⟨first,second⟩ := narrow_examples
  exact ⟨position_of_offset (k:=0) first (Or.inl rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel),
    position_of_offset (k:=30527) second (Or.inl rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)⟩

end PrimeFactors.FixedRatioBandRanks
