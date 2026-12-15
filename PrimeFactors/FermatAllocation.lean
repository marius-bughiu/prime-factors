import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! How to allocate a fixed number of failed midpoint tests between the
two ends of a periodic sieve. Only one period of allocations is needed
to minimize the real width, or get within one point on an integer grid. -/
namespace PrimeFactors.FermatAllocation

noncomputable section

/-- Larger real factor at a given midpoint. -/
def upper (N x : ℝ) := x + Real.sqrt (x^2-N)

private theorem rise {N x t : ℝ} (pos : 0 ≤ N) (xp : 0 ≤ x)
    (low : N ≤ x^2) (tp : 0 ≤ t) :
    Real.sqrt (x^2-N) + t ≤ Real.sqrt ((x+t)^2-N) := by
  have fit : Real.sqrt (x^2-N) ≤ x := Real.sqrt_le_iff.mpr ⟨xp,by linarith⟩
  apply (Real.le_sqrt (add_nonneg (Real.sqrt_nonneg _) tp)
    (by nlinarith only [low,mul_nonneg xp tp,sq_nonneg t])).mpr
  nlinarith only [Real.sq_sqrt (sub_nonneg.mpr low),mul_le_mul_of_nonneg_right fit tp]

theorem upper_mono {N x y : ℝ} (pos : 0 ≤ N) (xp : 0 ≤ x)
    (low : N ≤ x^2) (xy : x ≤ y) : upper N x ≤ upper N y := by
  have h := rise pos xp low (sub_nonneg.mpr xy)
  rw [add_sub_cancel] at h
  unfold upper
  linarith only [h,xy]

/-- At fixed midpoint width, moving to the right never increases the
real span of possible larger factors. The proof uses no derivatives. -/
theorem shift {N x y t : ℝ} (pos : 0 ≤ N) (xp : 0 ≤ x)
    (low : N ≤ x^2) (xy : x ≤ y) (tp : 0 ≤ t) :
    upper N (y+t) - upper N (x+t) ≤ upper N y - upper N x := by
  let a := Real.sqrt (x^2-N)
  let b := Real.sqrt (y^2-N)
  let c := Real.sqrt ((x+t)^2-N)
  have delta : a+t ≤ c := rise pos xp low tp
  have span : a+(y-x) ≤ b := by
    have h := rise pos xp low (sub_nonneg.mpr xy)
    rwa [add_sub_cancel] at h
  have aa : a^2=x^2-N := Real.sq_sqrt (sub_nonneg.mpr low)
  have bb : b^2=y^2-N := Real.sq_sqrt (by nlinarith only [low,xy,xp])
  have cc : c^2=(x+t)^2-N := Real.sq_sqrt (by nlinarith only [low,xp,tp])
  have gain := mul_le_mul (show y-x ≤ b-a by linarith only [span])
    (show t ≤ c-a by linarith only [delta]) tp (by linarith only [span,xy])
  have bound : Real.sqrt ((y+t)^2-N) ≤ b+(c-a) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (by linarith only [delta,tp]),?_⟩
    nlinarith only [aa,bb,cc,gain]
  change y+t+Real.sqrt ((y+t)^2-N) - (x+t+c) ≤ y+b - (x+a)
  linarith only [bound]

/-- At the true midpoint the upper branch recovers the larger factor. -/
theorem at_hit {p q H : ℕ} (order : p ≤ q) (mid : p+q=2*H) :
    upper (p*q : ℕ) H = q := by
  have eq : (p:ℝ)+q=2*H := by exact_mod_cast mid
  have pos : 0 ≤ (H:ℝ)-p := by
    have pq : (p:ℝ) ≤ q := by exact_mod_cast order
    linarith
  unfold upper
  rw [Nat.cast_mul,show (H:ℝ)^2-p*q=((H:ℝ)-p)^2 by
    nlinarith only [congrArg (fun z : ℝ => (p:ℝ)*z) eq],Real.sqrt_sq pos]
  linarith

/-- Coarse bounds for comparing allocations before performing the full
square tests. The supplied limits may come from small lookup tables. -/
theorem span_bounds {N a b la ua lb ub : ℝ}
    (la0 : 0 ≤ la) (lb0 : 0 ≤ lb) (ua0 : 0 ≤ ua) (ub0 : 0 ≤ ub)
    (a1 : la^2 ≤ a^2-N) (a2 : a^2-N ≤ ua^2)
    (b1 : lb^2 ≤ b^2-N) (b2 : b^2-N ≤ ub^2) :
    b-a+lb-ua ≤ upper N b-upper N a ∧ upper N b-upper N a ≤ b-a+ub-la := by
  have x := (Real.le_sqrt la0 ((sq_nonneg _).trans a1)).mpr a1
  have y := Real.sqrt_le_iff.mpr ⟨ua0,a2⟩
  have z := (Real.le_sqrt lb0 ((sq_nonneg _).trans b1)).mpr b1
  have w := Real.sqrt_le_iff.mpr ⟨ub0,b2⟩
  unfold upper
  constructor <;> linarith only [x,y,z,w]

/-- Bounds for the change at one end. Rationalizing the difference
avoids subtracting coarse estimates of two nearly equal large roots. -/
theorem increment_bounds {N x y l u : ℝ} (xp : 0 ≤ x) (low : N ≤ x^2)
    (xy : x ≤ y) (lp : 0 < l)
    (lo : l ≤ Real.sqrt (x^2-N) + Real.sqrt (y^2-N))
    (hi : Real.sqrt (x^2-N) + Real.sqrt (y^2-N) ≤ u) :
    y-x+(y^2-x^2)/u ≤ upper N y-upper N x ∧
    upper N y-upper N x ≤ y-x+(y^2-x^2)/l := by
  let a := Real.sqrt (x^2-N)
  let b := Real.sqrt (y^2-N)
  have ss := pow_le_pow_left₀ xp xy 2
  have up : 0 < u := lp.trans_le (lo.trans hi)
  have mono : 0 ≤ b-a := sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub_right ss _))
  have eq : y^2-x^2=(b-a)*(a+b) := by
    have ax : a^2=x^2-N := Real.sq_sqrt (sub_nonneg.mpr low)
    have by' : b^2=y^2-N := Real.sq_sqrt (sub_nonneg.mpr (low.trans ss))
    nlinarith only [ax,by']
  have below : (y^2-x^2)/u ≤ b-a := (div_le_iff₀ up).mpr
    (eq.le.trans (mul_le_mul_of_nonneg_left hi mono))
  have above : b-a ≤ (y^2-x^2)/l := (le_div_iff₀ lp).mpr
    ((mul_le_mul_of_nonneg_left lo mono).trans eq.ge)
  change y-x+(y^2-x^2)/u ≤ y+b-(x+a) ∧ y+b-(x+a) ≤ y-x+(y^2-x^2)/l
  constructor <;> linarith only [below,above]

/-- Indices of the integers r + m*z between the two real endpoints. -/
def grid (x y : ℝ) (r : ℤ) (m : ℕ) : Finset ℤ :=
  Finset.Icc ⌈(x-r)/m⌉ ⌊(y-r)/m⌋

theorem mem_grid {x y : ℝ} {r z : ℤ} {m : ℕ} (mp : 0 < m) :
    z ∈ grid x y r m ↔ x ≤ r+(z:ℝ)*m ∧ r+(z:ℝ)*m ≤ y := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  rw [grid,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ pm,le_div_iff₀ pm]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

/-- The extra point accounts for the two intervals having different phases. -/
theorem grid_rounding {x y u v : ℝ} (width : y-x ≤ v-u)
    (r : ℤ) {m : ℕ} (mp : 0 < m) :
    (grid x y r m).card ≤ (grid u v r m).card + 1 := by
  have pm : 0 < (m:ℝ) := by exact_mod_cast mp
  have span : (y-r)/m - (x-r)/m ≤ (v-r)/m - (u-r)/m := by
    rw [←sub_div,←sub_div]
    exact div_le_div_of_nonneg_right (by linarith) pm.le
  have bound : ((⌊(y-r)/m⌋ - ⌈(x-r)/m⌉ : ℤ) : ℝ) <
      ((⌊(v-r)/m⌋ - ⌈(u-r)/m⌉ + 2 : ℤ) : ℝ) := by
    push_cast
    linarith only [span,Int.floor_le ((y-r)/m),Int.le_ceil ((x-r)/m),
      Int.lt_floor_add_one ((v-r)/m),Int.ceil_lt_add_one ((u-r)/m)]
  norm_cast at bound
  rw [grid,grid,Int.card_Icc,Int.card_Icc]
  omega

/-- h indexes the increasing admissible midpoints, starting at index zero.
The last index is inclusive. k tests were made, t of them from the top. -/
def survivors (N : ℕ) (h : ℕ → ℕ) (last k t : ℕ) (r : ℤ) (m : ℕ) :=
  grid (upper N (h (k-t))) (upper N (h (last-t))) r m

/-- Any true midpoint in the untested range leaves the larger factor
inside the enclosure, in every chosen class which contains it. -/
theorem keeps {p q H last k t : ℕ} {h : ℕ → ℕ} {r z : ℤ} {m : ℕ}
    (order : p ≤ q) (mid : p+q=2*H) (above : p*q ≤ (h (k-t))^2)
    (low : h (k-t) ≤ H) (high : H ≤ h (last-t)) (mp : 0 < m)
    (classEq : (q:ℤ)=r+z*m) :
    z ∈ survivors (p*q) h last k t r m := by
  have eq : (q:ℝ)=r+(z:ℝ)*m := by exact_mod_cast classEq
  unfold survivors
  rw [mem_grid mp,←eq,←at_hit order mid]
  have fit : p*q ≤ H^2 := above.trans (Nat.pow_le_pow_left low _)
  constructor
  · apply upper_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast above
    · exact_mod_cast low
  · apply upper_mono (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact_mod_cast fit
    · exact_mod_cast high

/-- Direct indexing in a sorted list of d offsets from a base L. -/
def indexed (L P d : ℕ) (seed : ℕ → ℕ) (i : ℕ) := L + P*(i/d) + seed (i%d)

theorem indexed_step (L P : ℕ) {d : ℕ} (dp : 0 < d) (seed : ℕ → ℕ) (i : ℕ) :
    indexed L P d seed (i+d) = indexed L P d seed i + P := by
  unfold indexed
  rw [Nat.add_mod_right,Nat.add_div_right _ dp,Nat.mul_succ]
  omega

theorem indexed_mono (L : ℕ) {P d : ℕ} (dp : 0 < d) {seed : ℕ → ℕ}
    (sorted : ∀ i j, i ≤ j → j < d → seed i ≤ seed j)
    (inside : ∀ i, i < d → seed i < P) : Monotone (indexed L P d seed) := by
  intro i j ij
  have le : i/d ≤ j/d := Nat.div_le_div_right ij
  unfold indexed
  rcases le.eq_or_lt with eq|lt
  · have a := Nat.mod_add_div i d
    rw [eq] at a ⊢
    have s := sorted (i%d) (j%d) (by have := Nat.mod_add_div j d; omega) (Nat.mod_lt _ dp)
    omega
  · have h := Nat.mul_le_mul_left P (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at h
    have bound := inside (i%d) (Nat.mod_lt _ dp)
    omega

private theorem periods {h : ℕ → ℕ} {d P : ℕ} (step : ∀ i, h (i+d) = h i + P)
    (i j : ℕ) : h (i+d*j) = h i + P*j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,step,ih,Nat.add_assoc]

def width (N : ℕ) (h : ℕ → ℕ) (last k t : ℕ) :=
  upper N (h (last-t)) - upper N (h (k-t))

/-- For every allocation t, its remainder modulo the number of wheel entries
gives a no-wider real interval, independently of the period count. -/
theorem width_remainder {N d P last k t : ℕ} {h : ℕ → ℕ}
    (inc : Monotone h) (above : N ≤ (h 0)^2) (dp : 0 < d)
    (step : ∀ i, h (i+d) = h i + P) (budget : k ≤ last) (top : t ≤ k) :
    t%d < d ∧ t%d ≤ k ∧ width N h last k (t%d) ≤ width N h last k t := by
  have split := Nat.mod_add_div t d
  have translate (i : ℕ) (hi : t ≤ i) :
      h (i-t%d) = h (i-t) + P*(t/d) := by
    rw [show i-t%d = i-t+d*(t/d) by omega]
    exact periods step _ _
  refine ⟨Nat.mod_lt _ dp, (Nat.mod_le ..).trans top, ?_⟩
  unfold width
  rw [translate last (top.trans budget),translate k top,Nat.cast_add,Nat.cast_add]
  have low := above.trans (Nat.pow_le_pow_left (inc (Nat.zero_le (k-t))) 2)
  apply shift (Nat.cast_nonneg _) (Nat.cast_nonneg _) _ _ (Nat.cast_nonneg _)
  · exact_mod_cast low
  · exact_mod_cast inc (Nat.sub_le_sub_right budget t)

/-- Any choice minimizing the real width among the first d allocations
gets within one integer of every allocation, on each fixed residue grid. -/
theorem allocation {N d P last k best : ℕ} {h : ℕ → ℕ}
    (inc : Monotone h) (above : N ≤ (h 0)^2) (dp : 0 < d)
    (step : ∀ i, h (i+d) = h i + P) (budget : k ≤ last)
    (winner : ∀ j, j < d → j ≤ k → width N h last k best ≤ width N h last k j)
    {t : ℕ} (top : t ≤ k) (r : ℤ) {m : ℕ} (mp : 0 < m) :
    (survivors N h last k best r m).card ≤ (survivors N h last k t r m).card + 1 := by
  obtain ⟨small,valid,bound⟩ := width_remainder inc above dp step budget top
  exact grid_rounding ((winner _ small valid).trans bound) r mp

end
end PrimeFactors.FermatAllocation
