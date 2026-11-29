import PrimeFactors.NegativeTwoNormDecision
import PrimeFactors.WedgeChartBudget

/-! # Two coordinate charts for the form a²+2b²

At a threshold h=floor(sqrt(n/3)), a representation lies either above h on the
a-axis, above h on the b-axis, or at (h,h). The two open charts are disjoint.
Only two residues of a modulo eight and one residue of b modulo two are needed.
-/

namespace PrimeFactors.NegativeTwoChartBudget

open NegativeTwoNormDecision
open private PrimeFactors.NegativeTwoNormDecision.allowed PrimeFactors.NegativeTwoNormDecision.checked
  from PrimeFactors.NegativeTwoNormDecision
open private PrimeFactors.WedgeChartBudget.compare_scales from PrimeFactors.WedgeChartBudget

def height (n : ℕ) := (n/3).sqrt
def upperB (n : ℕ) := (n/2).sqrt

/-- Every representation has at most one coordinate strictly above h.
When neither is above h, both are equal to h. -/
theorem disjoint_charts {n a b : ℕ} (eq : n=a^2+2*b^2) :
    (height n<a ∧ b≤height n) ∨ (height n<b ∧ a≤height n) ∨
      (a=height n ∧ b=height n) := by
  let h := height n
  have lo : h^2≤n/3 := Nat.sqrt_le' _
  have hi : n/3<(h+1)^2 := Nat.lt_succ_sqrt' _
  have both : ¬(h<a ∧ h<b) := by
    rintro ⟨ax,bx⟩
    have := Nat.pow_le_pow_left (show h+1≤a by omega) 2
    have := Nat.pow_le_pow_left (show h+1≤b by omega) 2
    omega
  change (h<a ∧ b≤h) ∨ (h<b ∧ a≤h) ∨ (a=h ∧ b=h)
  by_cases ax : h<a
  · exact Or.inl ⟨ax,by omega⟩
  by_cases bx : h<b
  · exact Or.inr (Or.inl ⟨bx,by omega⟩)
  have aa := Nat.pow_le_pow_left (show a≤h by omega) 2
  have bb := Nat.pow_le_pow_left (show b≤h by omega) 2
  exact Or.inr (Or.inr ⟨(Nat.pow_left_injective (by decide : 2≠0)) (show a^2=h^2 by omega),
    (Nat.pow_left_injective (by decide : 2≠0)) (show b^2=h^2 by omega)⟩)

/-- A squarefree integer larger than three cannot be a diagonal corner. -/
theorem no_corner {n : ℕ} (sf : Squarefree n) (big : 3<n) : n≠3*(height n)^2 := by
  intro eq
  have div : height n*height n∣n := (dvd_mul_left (height n*height n) 3).trans
    (dvd_of_eq (by simpa only [pow_two] using eq.symm))
  have one := Nat.isUnit_iff.mp (sf _ div)
  rw [one] at eq
  omega

private theorem b_odd {n a b : ℕ} (branch : n%8=3) (eq : n=a^2+2*b^2) : b%2=1 := by
  have tab : ∀ x y : Fin 8, (x.val^2+2*y.val^2)%8=3 → y.val%2=1 := by decide +kernel
  let x : Fin 8 := ⟨a%8,Nat.mod_lt _ (by decide)⟩
  let y : Fin 8 := ⟨b%8,Nat.mod_lt _ (by decide)⟩
  have by' : y.val≡b [MOD 8] := Nat.mod_modEq ..
  have e := ((Nat.mod_modEq a 8).pow 2).add ((by'.pow 2).mul_left 2)
  have same : (x.val^2+2*y.val^2)%8=(a^2+2*b^2)%8 := e
  rw [←eq,branch] at same
  have parity : y.val%2=b%2 := by'.of_dvd (by decide)
  exact parity.symm.trans (tab x y same)

def checkB (n b : ℕ) : Bool := decide (n=(n-2*b^2).sqrt^2+2*b^2)

private theorem other_checked {n b : ℕ} : checkB n b=true ↔ ∃ a : ℕ, n=a^2+2*b^2 := by
  simp only [checkB,decide_eq_true_eq]
  constructor
  · intro eq; exact ⟨_,eq⟩
  · rintro ⟨a,eq⟩
    rwa [show n-2*b^2=a^2 by omega,Nat.sqrt_eq']

/-- Count the nonnegative integers at most x in the residue lane r modulo m. -/
def laneCount (m r x : ℕ) := (x+m-r)/m

private theorem index_lt {m r x j : ℕ} (mp : 0<m) (rs : r<m) :
    j<laneCount m r x ↔ m*j+r≤x := by
  rw [laneCount,Nat.lt_iff_add_one_le,Nat.le_div_iff_mul_le mp,Nat.add_mul,Nat.one_mul,mul_comm j m]
  omega

/-- Search a lane from the top, returning the first successful index. -/
def visit (predicate : ℕ → Bool) : ℕ → Option ℕ
  | 0 => none
  | k+1 => if predicate k then some k else visit predicate k

private theorem visit_spec (predicate : ℕ → Bool) (k : ℕ) :
    (visit predicate k).isSome=true ↔ ∃ j<k, predicate j=true := by
  induction k with
  | zero => simp [visit]
  | succ k ih =>
    rw [visit]
    split_ifs with hit
    · exact ⟨fun _ => ⟨k,by omega,hit⟩,fun _ => rfl⟩
    · rw [ih]
      constructor
      · rintro ⟨j,hj,h⟩; exact ⟨j,by omega,h⟩
      · rintro ⟨j,hj,h⟩
        refine ⟨j,?_,h⟩
        by_contra! over
        exact hit ((show j=k by omega) ▸ h)

def lane (predicate : ℕ → Bool) (m r l h : ℕ) :=
  let start := laneCount m r l
  visit (fun j => predicate (m*(start+j)+r)) (laneCount m r h-start)

private theorem lane_spec {predicate : ℕ → Bool} {m r l h : ℕ} (mp : 0<m) (rs : r<m) :
    (lane predicate m r l h).isSome=true ↔
      ∃ a : ℕ, l<a ∧ a≤h ∧ a%m=r ∧ predicate a=true := by
  rw [lane,visit_spec]
  constructor
  · rintro ⟨j,hj,hit⟩
    let i := laneCount m r l+j
    refine ⟨m*i+r,?_,(index_lt mp rs).mp (by dsimp only [i]; omega),?_,hit⟩
    · by_contra! low
      have := (index_lt mp rs).mpr low
      dsimp only [i] at this
      omega
    · simp [Nat.mul_add_mod,Nat.mod_eq_of_lt rs]
  · rintro ⟨a,lo,hi,rem,hit⟩
    have eq : m*(a/m)+r=a := by simpa only [←rem,Nat.add_comm] using Nat.mod_add_div a m
    have il : laneCount m r l≤a/m := by
      by_contra! tooSmall
      have := (index_lt mp rs).mp tooSmall
      omega
    have ih := (index_lt mp rs).mpr (eq ▸ hi)
    refine ⟨a/m-laneCount m r l,by omega,?_⟩
    rwa [Nat.add_sub_of_le il,eq]

/-- Corner arithmetic is checked first. The three remaining lanes visit only
coordinates in the open upper intervals. -/
def search (n : ℕ) : Bool :=
  let h := height n
  let r := residue n
  decide (n=3*h^2) || (lane (check n) 8 r h n.sqrt).isSome ||
    (lane (check n) 8 (8-r) h n.sqrt).isSome || (lane (checkB n) 2 1 h (upperB n)).isSome

theorem search_iff {n : ℕ} (branch : n%8=3) : search n=true ↔ Represented n := by
  have r : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  simp only [search,Bool.or_eq_true,decide_eq_true_eq,lane_spec (by decide : 0<8)
    (show residue n<8 by omega),lane_spec (by decide : 0<8) (show 8-residue n<8 by omega),
    lane_spec (by decide : 0<2) (by decide : 1<2)]
  constructor
  · rintro (((corner|⟨a,_,_,_,hit⟩)|⟨a,_,_,_,hit⟩)|⟨b,_,_,_,hit⟩)
    · exact ⟨height n,height n,by omega⟩
    · exact ⟨a,PrimeFactors.NegativeTwoNormDecision.checked.mp hit⟩
    · exact ⟨a,PrimeFactors.NegativeTwoNormDecision.checked.mp hit⟩
    · obtain ⟨a,eq⟩ := other_checked.mp hit
      exact ⟨a,b,eq⟩
  · rintro ⟨a,b,eq⟩
    rcases disjoint_charts eq with ⟨above,_⟩|⟨above,_⟩|⟨one,two⟩
    · have hi : a≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
      have hit := (PrimeFactors.NegativeTwoNormDecision.checked (n:=n) (a:=a)).mpr ⟨b,eq⟩
      rcases PrimeFactors.NegativeTwoNormDecision.allowed branch eq with x|x
      · exact Or.inl (Or.inl (Or.inr ⟨a,above,hi,x,hit⟩))
      · exact Or.inl (Or.inr ⟨a,above,hi,x,hit⟩)
    · exact Or.inr ⟨b,above,Nat.le_sqrt'.mpr (by omega),b_odd branch eq,other_checked.mpr ⟨a,eq⟩⟩
    · rw [one,two] at eq
      exact Or.inl (Or.inl (Or.inl (by omega)))

/-- Number of candidates in an entire residue lane on the half-open interval
(l,h]. The starting index is skipped directly. -/
def laneLength (m r l h : ℕ) := laneCount m r h-laneCount m r l

/-- Exhaustive comparisons above arbitrary coordinate cutoffs A and B. -/
def splitCost (n A B : ℕ) :=
  let r := residue n
  laneLength 8 r A n.sqrt + laneLength 8 (8-r) A n.sqrt + laneLength 2 1 B (upperB n)

/-- The square-root budget for the search after its three setup roots. -/
def budget (n : ℕ) := splitCost n (height n) (height n)

/-- A descending search that succeeds at index j consumes k−j checks.
On a miss all k checks occur and the subsequent lanes must run. -/
private def charge (result : Option ℕ) (k later : ℕ) := match result with
  | none => k+later
  | some j => k-j

def checks (n : ℕ) :=
  let h := height n
  let r := residue n
  if n=3*h^2 then 0 else
    charge (lane (check n) 8 r h n.sqrt) (laneLength 8 r h n.sqrt)
      (charge (lane (check n) 8 (8-r) h n.sqrt) (laneLength 8 (8-r) h n.sqrt)
        (charge (lane (checkB n) 2 1 h (upperB n)) (laneLength 2 1 h (upperB n)) 0))

private def visits (predicate : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => if predicate k then 1 else visits predicate k+1

private theorem visit_bound {predicate : ℕ → Bool} {j : ℕ} (k : ℕ)
    (hit : visit predicate k=some j) : j<k := by
  induction k with
  | zero => simp [visit] at hit
  | succ k ih =>
    rw [visit] at hit
    split_ifs at hit with good
    · exact (Option.some.inj hit) ▸ (Nat.lt_succ_self _)
    · exact (ih hit).trans (Nat.lt_succ_self _)

/-- The closed charge agrees with counting the calls made in the actual
descending recursion, plus the later budget precisely on a miss. -/
private theorem visit_charge (predicate : ℕ → Bool) (k later : ℕ) :
    charge (visit predicate k) k later =
      visits predicate k + (if (visit predicate k).isNone then later else 0) := by
  induction k with
  | zero => simp [visit,visits,charge]
  | succ k ih =>
    cases test : predicate k with
    | true => simp [visit,visits,test,charge]
    | false =>
      cases eq : visit predicate k with
      | none =>
        simp [visit,visits,test,eq,charge] at ih ⊢
        omega
      | some j =>
        have safe := visit_bound k eq
        simp [visit,visits,test,eq,charge] at ih ⊢
        omega

private theorem charge_le (result : Option ℕ) (k later : ℕ) :
    charge result k later≤k+later := by
  cases result <;> simp [charge]
  omega

/-- An unrepresented product exhausts the exact budget. The diagonal
corner costs no per-coordinate roots. -/
theorem actual_cost (n : ℕ) : checks n≤budget n ∧ (search n=false → checks n=budget n) := by
  let h := height n
  let r := residue n
  let first := lane (check n) 8 r h n.sqrt
  let next := lane (check n) 8 (8-r) h n.sqrt
  let last := lane (checkB n) 2 1 h (upperB n)
  let u := laneLength 8 r h n.sqrt
  let v := laneLength 8 (8-r) h n.sqrt
  let w := laneLength 2 1 h (upperB n)
  change (if n=3*h^2 then 0 else charge first u (charge next v (charge last w 0)))≤u+v+w ∧
    ((decide (n=3*h^2) || first.isSome || next.isSome || last.isSome)=false →
      (if n=3*h^2 then 0 else charge first u (charge next v (charge last w 0)))=u+v+w)
  by_cases corner : n=3*h^2
  · simp [corner]
  · simp only [corner,if_false,decide_false,Bool.false_or]
    constructor
    · have := charge_le first u (charge next v (charge last w 0))
      have := charge_le next v (charge last w 0)
      have := charge_le last w 0
      omega
    · cases first <;> cases next <;> cases last <;> simp [charge]
      omega

private theorem cutoff_bounds (n : ℕ) : height n≤upperB n ∧ upperB n≤n.sqrt := by
  constructor <;> apply Nat.sqrt_le_sqrt <;> omega

private theorem a_count (r x : ℕ) (tag : r=1 ∨ r=3) :
    let a := laneCount 8 r x+laneCount 8 (8-r) x
    x≤4*a+2 ∧ 4*a≤x+3 := by
  have small := Nat.mod_lt x (by decide : 0<8)
  dsimp only [laneCount]
  rcases tag with rfl|rfl <;> interval_cases x%8 <;> omega

private theorem count_mono (m r : ℕ) {l h : ℕ} (fit : l≤h) :
    laneCount m r l≤laneCount m r h := by
  unfold laneCount
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right fit m) r)

private theorem b_count (x : ℕ) :
    2*x≤4*laneCount 2 1 x ∧ 4*laneCount 2 1 x≤2*x+2 := by
  unfold laneCount; omega

/-- Rounding three residue counts changes four times the ideal linear
budget by at most seven, uniformly at both endpoints. -/
theorem rounding {n A B : ℕ} (aFit : A≤n.sqrt) (bFit : B≤upperB n) :
    n.sqrt+2*upperB n ≤ 4*splitCost n A B+A+2*B+7 ∧
    4*splitCost n A B+A+2*B ≤ n.sqrt+2*upperB n+7 := by
  have tag : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  have lo := a_count (residue n) A tag
  have hi := a_count (residue n) n.sqrt tag
  have bLo := b_count B
  have bHi := b_count (upperB n)
  have f₁ := Nat.sub_add_cancel (count_mono 8 (residue n) aFit)
  have f₂ := Nat.sub_add_cancel (count_mono 8 (8-residue n) aFit)
  have f₃ := Nat.sub_add_cancel (count_mono 2 1 bFit)
  unfold splitCost laneLength
  dsimp only at lo hi ⊢
  omega

/-- The continuous weighted cutoff a+2b is largest on the ellipse diagonal,
since 3(a²+2b²)−(a+2b)²=2(a−b)². -/
theorem support {a b : ℝ} : (a+2*b)^2≤3*(a^2+2*b^2) ∧
    ((a+2*b)^2=3*(a^2+2*b^2) ↔ a=b) := by
  have gap : 3*(a^2+2*b^2)-(a+2*b)^2=2*(a-b)^2 := by ring
  refine ⟨by nlinarith only [gap,sq_nonneg (a-b)],?_,?_⟩
  · intro h
    have : (a-b)^2=0 := by linarith only [gap,h]
    exact sub_eq_zero.mp (pow_eq_zero this)
  · rintro rfl; ring

/-- Even taking residue counts and endpoint rounding into account, the
diagonal split is at most four checks above any origin-centered cutoff
rectangle whose corner is inside the ellipse. -/
theorem within_four {n A B : ℕ} (inside : A^2+2*B^2≤n) :
    budget n ≤ splitCost n A B+4 := by
  have aFit : A≤n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have bFit : B≤upperB n := Nat.le_sqrt'.mpr (by omega)
  have one := rounding aFit bFit
  have bounds := cutoff_bounds n
  have two := rounding (bounds.1.trans bounds.2) bounds.1
  have hi : n/3<(height n+1)^2 := Nat.lt_succ_sqrt' _
  have form : (A+2*B)^2≤3*(A^2+2*B^2) := by
    exact_mod_cast (support (a:=(A:ℝ)) (b:=(B:ℝ))).1
  have sq : (A+2*B)^2<(3*(height n+1))^2 := by
    nlinarith only [form,inside,show n<3*(height n+1)^2 by omega]
  have best := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp sq
  unfold budget
  omega

/-- Between 17.053% and 17.055% of the radius at every sufficiently large
cutoff, with all residue and integer-square-root roundings included. -/
theorem ratio {n : ℕ} (large : 10000000≤n.sqrt) :
    17053*n.sqrt<100000*budget n ∧ 100000*budget n<17055*n.sqrt := by
  let r := n.sqrt
  let u := upperB n
  let h := height n
  have rlo : r^2≤n := Nat.sqrt_le' _
  have rhi : n<(r+1)^2 := Nat.lt_succ_sqrt' _
  have ulo : u^2≤n/2 := Nat.sqrt_le' _
  have uhi : n/2<(u+1)^2 := Nat.lt_succ_sqrt' _
  have hlo : h^2≤n/3 := Nat.sqrt_le' _
  have hhi : n/3<(h+1)^2 := Nat.lt_succ_sqrt' _
  have one : 1000000*u<707107*(r+1) := PrimeFactors.WedgeChartBudget.compare_scales
    (m:=2) (n:=1) (by decide) (by decide +kernel) (by omega)
  have two : 707106*r<1000000*(u+1) := PrimeFactors.WedgeChartBudget.compare_scales
    (m:=1) (n:=2) (by decide) (by decide +kernel) (by omega)
  have three : 1000000*h<577351*(r+1) := PrimeFactors.WedgeChartBudget.compare_scales
    (m:=3) (n:=1) (by decide) (by decide +kernel) (by omega)
  have four : 577350*r<1000000*(h+1) := PrimeFactors.WedgeChartBudget.compare_scales
    (m:=1) (n:=3) (by decide) (by decide +kernel) (by omega)
  have bounds := cutoff_bounds n
  have round := rounding (bounds.1.trans bounds.2) bounds.1
  change r+2*u≤4*budget n+h+2*h+7 ∧ 4*budget n+h+2*h≤r+2*u+7 at round
  change 10000000≤r at large
  change 17053*r<100000*budget n ∧ 100000*budget n<17055*r
  omega

set_option exponentiation.threshold 8192 in
/-- Full-size comparison with the single-coordinate two-residue scan. -/
theorem full_size {n : ℕ} (large : 2^2047≤n) :
    (17053*n.sqrt<100000*budget n ∧ 100000*budget n<17055*n.sqrt) ∧
    (24999*n.sqrt<100000*(candidates n).card ∧ 100000*(candidates n).card<25001*n.sqrt) := by
  have size : 10000000≤n.sqrt := Nat.le_sqrt'.mpr
    ((by decide +kernel : 10000000^2≤2^2047).trans large)
  have tag : residue n=1 ∨ residue n=3 := by unfold residue; split <;> simp
  have count := a_count (residue n) n.sqrt tag
  refine ⟨ratio size,?_⟩
  rw [work]
  dsimp only [laneCount] at count
  rcases tag with x|x <;> rw [x] at * <;> omega

/-- The two-chart scan returns the same selected factor sum as the
one-coordinate scan. -/
theorem sum_decision {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (branch : (p*q)%8=3) :
    p+q ≡ (if search (p*q) then p*q+1 else p*q+9) [MOD 16] := by
  have eq : search (p*q)=NegativeTwoNormDecision.scan (p*q) :=
    Bool.eq_iff_iff.mpr ((search_iff branch).trans (NegativeTwoNormDecision.scan_iff branch).symm)
  rw [eq]
  exact NegativeTwoNormDecision.sum_decision pp qp ne po qo branch

private theorem numeric_cost {n R U H r k : ℕ} (radius : n.sqrt=R) (up : upperB n=U)
    (mid : height n=H) (tag : residue n=r)
    (count : laneLength 8 r H R+laneLength 8 (8-r) H R+laneLength 2 1 H U=k) :
    budget n=k := by simpa only [budget,splitCost,radius,up,mid,tag] using count

attribute [local irreducible] search checks budget NegativeTwoNormDecision.scan

/-- Matched products from the one-chart experiment, a corner-only cutoff,
and a full-width semiprime having two explicit witnesses on the b-chart. -/
theorem controls :
    budget 2419=9 ∧ budget 2867=10 ∧ search 2419=true ∧ search 2867=false ∧
    checks 2867=10 ∧ search 3=true ∧ budget 3=0 ∧
    89*107=9523 ∧ 9523=1^2+2*69^2 ∧ 9523=55^2+2*57^2 ∧
    height 9523=56 ∧ search 9523=true ∧ budget 9523=18 := by
  have cb₁ : budget 2419=9 := by
    apply numeric_cost (R:=49) (U:=34) (H:=28) (r:=1)
    all_goals first | exact (Nat.eq_sqrt'.mpr (by decide)).symm | decide +kernel
  have cb₂ : budget 2867=10 := by
    apply numeric_cost (R:=53) (U:=37) (H:=30) (r:=1)
    all_goals first | exact (Nat.eq_sqrt'.mpr (by decide)).symm | decide +kernel
  have cb₃ : budget 9523=18 := by
    apply numeric_cost (R:=97) (U:=69) (H:=56) (r:=1)
    all_goals first | exact (Nat.eq_sqrt'.mpr (by decide)).symm | decide +kernel
  have miss : search 2867=false := by
    have old := NegativeTwoNormDecision.controls.2.2.2.2.2.2.1
    have eq : search 2867=NegativeTwoNormDecision.scan 2867 :=
      Bool.eq_iff_iff.mpr ((search_iff (by decide)).trans (NegativeTwoNormDecision.scan_iff (by decide)).symm)
    exact eq.trans old
  refine ⟨cb₁,cb₂,(search_iff (by decide)).mpr ⟨49,3,by decide⟩,miss,
    ((actual_cost 2867).2 miss).trans cb₂,(search_iff (by decide)).mpr ⟨1,1,by decide⟩,
    by decide +kernel,by decide,by decide,by decide,?_,(search_iff (by decide)).mpr ⟨1,69,by decide⟩,cb₃⟩
  exact (Nat.eq_sqrt'.mpr (by decide)).symm

end PrimeFactors.NegativeTwoChartBudget
