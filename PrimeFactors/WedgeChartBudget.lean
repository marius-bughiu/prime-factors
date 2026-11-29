import PrimeFactors.WedgeColumns

/-! # Exact minimization of the two-chart disk budget

The split between columns and diagonals is controlled by the integer support
value 2B + floor(sqrt(D−B²)). Its maximum occurs at one of two consecutive
integer coordinates. The argument compares adjacent heights directly.
-/

namespace PrimeFactors.WedgeChartBudget

def top (D B : ℕ) := (D-B^2).sqrt
def score (D B : ℕ) := 2*B+top D B
def budget (D B : ℕ) := (D.sqrt-B)+((2*D).sqrt-(B+top D B))
def center (D : ℕ) := (4*D/5).sqrt
def neighbor (D : ℕ) := min (center D+1) D.sqrt

/-- Choose a minimizing chart split, taking the lower coordinate on a tie. -/
def best (D : ℕ) :=
  if score D (neighbor D)≤score D (center D) then center D else neighbor D

theorem center_bounds (D : ℕ) : (D/2).sqrt≤center D ∧ center D≤D.sqrt := by
  constructor <;> apply Nat.sqrt_le_sqrt <;> omega

theorem best_bounds (D : ℕ) : (D/2).sqrt≤best D ∧ best D≤D.sqrt := by
  have ⟨lo,hi⟩ := center_bounds D
  unfold best neighbor
  split <;> omega

private theorem disk {D B : ℕ} (within : B≤D.sqrt) :
    B^2+(top D B)^2≤D ∧ D<B^2+(top D B+1)^2 := by
  have x := Nat.le_sqrt'.mp within
  have eq := Nat.sub_add_cancel x
  have hi := Nat.lt_succ_sqrt' (D-B^2)
  rw [Nat.succ_eq_add_one] at hi
  have lo := Nat.sqrt_le' (D-B^2)
  unfold top
  omega

/-- Up to the integer center, the support score is nondecreasing. -/
private theorem rise_step {D B : ℕ} (endpt : B+1≤center D) : score D B≤score D (B+1) := by
  have sq := Nat.le_sqrt'.mp endpt
  have upper := (center_bounds D).2
  obtain ⟨_,next⟩ := disk (D:=D) (B:=B+1) (by omega)
  have here := (disk (D:=D) (B:=B) (by omega)).1
  have cap : 5*(B+1)^2≤4*D := by omega
  let v := top D (B+1)
  have lowSq : (B+1)^2<(2*(v+1))^2 := by
    dsimp only [v]
    nlinarith only [next,cap]
  have low := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp lowSq
  have stop : (top D B)^2<(v+3)^2 := by
    change D<(B+1)^2+(v+1)^2 at next
    nlinarith only [low,next,here]
  have h := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp stop
  change 2*B+top D B≤2*(B+1)+v
  omega

/-- Strictly above the integer center, the support score is nonincreasing. -/
private theorem fall_step {D B : ℕ} (after : center D<B) (within : B+1≤D.sqrt) :
    score D (B+1)≤score D B := by
  have sq := Nat.sqrt_lt'.mp after
  have cap : 4*D<5*B^2 := by omega
  obtain ⟨next,_⟩ := disk within
  let v := top D (B+1)
  change (B+1)^2+v^2≤D at next
  have upperSq : (2*v)^2<B^2 := by nlinarith only [next,cap,Nat.zero_le B]
  have small := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp upperSq
  have sep : 2*v+2≤B := by
    by_contra! short
    have square := Nat.pow_le_pow_left (show B≤2*v+1 by omega) 2
    nlinarith only [square,next,cap,small]
  have valid : B^2+(v+2)^2≤D := by nlinarith only [next,sep]
  have two : v+2≤top D B := Nat.le_sqrt'.mpr (by omega)
  change 2*(B+1)+v≤2*B+top D B
  omega

private theorem rising {D x y : ℕ} (xy : x≤y) (hy : y≤center D) : score D x≤score D y := by
  induction y,xy using Nat.le_induction with
  | base => rfl
  | succ i _ ih => exact (ih (by omega)).trans (rise_step hy)

private theorem falling {D x y : ℕ} (xy : x≤y) (hx : center D<x) (hy : y≤D.sqrt) :
    score D y≤score D x := by
  induction y,xy using Nat.le_induction with
  | base => rfl
  | succ i step ih => exact (fall_step (by omega) hy).trans (ih (by omega))

/-- Among all integer disk coordinates, one of the two explicit splits has
the highest score. Other coordinates may tie that value. -/
theorem score_max {D B : ℕ} (within : B≤D.sqrt) : score D B≤score D (best D) := by
  have x : score D (center D)≤score D (best D) ∧ score D (neighbor D)≤score D (best D) := by
    unfold best
    split <;> omega
  by_cases below : B≤center D
  · exact (rising below le_rfl).trans x.1
  · have near : neighbor D=center D+1 := min_eq_left (by omega)
    exact (falling (x:=center D+1) (by omega) (by omega) within).trans (near ▸ x.2)

/-- The subtractions in the chart budget are exact for every legal split. -/
theorem budget_identity {D B : ℕ} (within : B≤D.sqrt) :
    budget D B + score D B=D.sqrt+(2*D).sqrt := by
  have d := (disk within).1
  have cap : B+top D B≤(2*D).sqrt := by
    apply Nat.le_sqrt'.mpr
    have sq := sq_nonneg ((B:ℤ)-top D B)
    zify at d ⊢
    nlinarith only [sq,d]
  unfold budget score
  omega

/-- Exact minimum among all legal split coordinates, with a concrete minimizer. -/
theorem optimal {D B : ℕ} (within : B≤D.sqrt) : budget D (best D)≤budget D B := by
  have one := budget_identity within
  have two := budget_identity (best_bounds D).2
  have top := score_max within
  omega

/-- The optimal support is bounded by the disk's (2,1) direction. A lattice
point at coordinates (2t,t), t=floor(sqrt(D/5)), gives the opposing bound. -/
theorem support_bounds (D : ℕ) :
    5*(D/5).sqrt≤score D (best D) ∧ (score D (best D))^2≤5*D := by
  let t := (D/5).sqrt
  have ts : t^2≤D/5 := Nat.sqrt_le' _
  have fits : (2*t)^2+t^2≤D := by nlinarith only [show 5*t^2≤D by omega]
  have within : 2*t≤D.sqrt := Nat.le_sqrt'.mpr (by omega)
  have coord : t≤top D (2*t) := Nat.le_sqrt'.mpr (by omega)
  have low := score_max within
  have diskBound := (disk (best_bounds D).2).1
  constructor
  · change 5*t≤_
    unfold score at low ⊢
    omega
  · unfold score
    have sq := sq_nonneg (((best D):ℤ)-2*top D (best D))
    zify at diskBound ⊢
    nlinarith only [sq,diskBound]

private theorem compare_scales {A B m n x y : ℕ} (pos : 0<B)
    (approx : A^2*n≤B^2*m) (actual : m*x^2<n*y^2) : A*x<B*y := by
  have h : (A*x)^2*n<(B*y)^2*n := by
    calc
      _ = (A^2*n)*x^2 := by ring
      _ ≤ (B^2*m)*x^2 := Nat.mul_le_mul_right _ approx
      _ = B^2*(m*x^2) := by ring
      _ < B^2*(n*y^2) := Nat.mul_lt_mul_of_pos_left actual (pow_pos pos _)
      _ = _ := by ring
  exact (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (Nat.lt_of_mul_lt_mul_right h)

/-- At sufficiently large cutoffs, the exact optimum uses between 17.814%
and 17.816% of the radius in per-coordinate integer square roots. -/
theorem ratio {D : ℕ} (large : 10000000≤D.sqrt) :
    17814*D.sqrt<100000*budget D (best D) ∧ 100000*budget D (best D)<17816*D.sqrt := by
  let r := D.sqrt
  let c := (2*D).sqrt
  let s := score D (best D)
  let t := (D/5).sqrt
  have rlo : r^2≤D := Nat.sqrt_le' _
  have rhi : D<(r+1)^2 := Nat.lt_succ_sqrt' _
  have clo : c^2≤2*D := Nat.sqrt_le' _
  have chi : 2*D<(c+1)^2 := Nat.lt_succ_sqrt' _
  have thi : D/5<(t+1)^2 := Nat.lt_succ_sqrt' _
  have ⟨sl,sh⟩ := support_bounds D
  change 5*t≤s at sl
  change s^2≤5*D at sh
  have one : 1000000*c<1414214*(r+1) := compare_scales (m:=1) (n:=2) (by decide)
    (by decide +kernel) (by omega)
  have two : 1414213*r<1000000*(c+1) := compare_scales (m:=2) (n:=1) (by decide)
    (by decide +kernel) (by omega)
  have three : 1000000*s<2236068*(r+1) := compare_scales (m:=1) (n:=5) (by decide)
    (by decide +kernel) (by omega)
  have four : 2236067*r<5000000*(t+1) := compare_scales (m:=1) (n:=5) (by decide)
    (by decide +kernel) (by omega)
  have id := budget_identity (best_bounds D).2
  change budget D (best D)+s=r+c at id
  change 10000000≤r at large
  change 17814*r<100000*budget D (best D) ∧ 100000*budget D (best D)<17816*r
  omega

set_option exponentiation.threshold 8192 in
/-- Comparison with the original upper-column budget on every 2048-bit input. -/
theorem full_size {D : ℕ} (big : 2^2047≤D) :
    (17814*D.sqrt<100000*budget D (best D) ∧ 100000*budget D (best D)<17816*D.sqrt) ∧
    (29288*D.sqrt<100000*(D.sqrt-(D/2).sqrt) ∧
      100000*(D.sqrt-(D/2).sqrt)<29294*D.sqrt) := by
  have large : 10000000≤D.sqrt := Nat.le_sqrt'.mpr
    ((by decide +kernel : 10000000^2≤2^2047).trans big)
  refine ⟨ratio large,?_⟩
  have col := WedgeColumns.full_size big
  dsimp only at col
  have h := (center_bounds D).1.trans (center_bounds D).2
  omega

/-- Prove bounded controls by certifying each integer square root against
two neighboring integer squares. -/
private theorem tied_control {D r c x u v k : ℕ} (radius : D.sqrt=r) (diag : (2*D).sqrt=c)
    (mid : center D=x) (fits : x+1≤r) (atMid : top D x=u) (atNext : top D (x+1)=v)
    (tie : 2*x+u=2*(x+1)+v) (count : r-x+(c-(x+u))=k) :
    best D=x ∧ budget D (best D)=k ∧ budget D (x+1)=k := by
  have near : neighbor D=x+1 := by rw [neighbor,mid,radius,min_eq_left fits]
  have same : score D (center D)=score D (neighbor D) := by
    rw [mid,near,score,score,atMid,atNext,tie]
  have chosen : best D=x := by rw [best,if_pos same.ge,mid]
  have val : budget D x=k := by rw [budget,radius,diag,atMid,count]
  have cap := (center_bounds D).2
  rw [mid] at cap
  have one := budget_identity cap
  have two := budget_identity (D:=D) (B:=x+1) (by omega)
  rw [mid,near] at same
  exact ⟨chosen,chosen ▸ val,by omega⟩

/-- Exact per-coordinate counts at the 40-bit replay cutoff. -/
theorem control_40 :
    let D := 2^40-17
    best D=937874 ∧ budget D (best D)=186798 ∧ budget D 937875=186798 := by
  apply tied_control (r:=1048575) (c:=1482910) (u:=468939) (v:=468937)
  all_goals first | exact (Nat.eq_sqrt'.mpr ⟨by decide +kernel,by decide +kernel⟩).symm | decide +kernel

/-- Exact per-coordinate counts at the 48-bit replay cutoff. -/
theorem control_48 :
    let D := 2^48-17
    best D=15005998 ∧ budget D (best D)=2988786 ∧ budget D 15005999=2988786 := by
  apply tied_control (r:=16777215) (c:=23726566) (u:=7502999) (v:=7502997)
  all_goals first | exact (Nat.eq_sqrt'.mpr ⟨by decide +kernel,by decide +kernel⟩).symm | decide +kernel

/-- Exact per-coordinate counts at the 62-bit replay cutoff. -/
theorem control_62 :
    let D := 2^62-17
    best D=1920767766 ∧ budget D (best D)=382564729 ∧ budget D 1920767767=382564729 := by
  apply tied_control (r:=2147483647) (c:=3037000499) (u:=960383885) (v:=960383883)
  all_goals first | exact (Nat.eq_sqrt'.mpr ⟨by decide +kernel,by decide +kernel⟩).symm | decide +kernel

/-- At a small cutoff, choosing the second split gives a strict improvement. -/
theorem strict_control : center 4=1 ∧ best 4=2 ∧ budget 4 1=1 ∧ budget 4 2=0 := by
  decide +kernel

end PrimeFactors.WedgeChartBudget
