import PrimeFactors.ReciprocalSlopeApproximation
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-! Dyadic blocks for exact summation below the reciprocal curve x ↦ D/x.
A rational shear flattens each block enough to use just four integer levels.
The parameters and block schedule depend only on the summation cutoff. -/

namespace PrimeFactors.ReciprocalPrefixBlocks

/-- The full block with indices j,i starts here and contains the next 2^j rows. -/
def start (T j i : ℕ) := (T+i)*2^j

/-- Every noninitial row lies in the indicated finite schedule. The final block
may be clipped at the public endpoint U. -/
theorem cover {T x U : ℕ} (tp : 0<T) (lo : T≤x) (hi : x≤U) :
    ∃ j ≤ Nat.log 2 (U/T), ∃ i<T, start T j i ≤ x ∧ x < start T j i + 2^j := by
  let j := Nat.log 2 (x/T)
  let L := 2^j
  have lp : 0<L := by dsimp [L]; positivity
  have xp : 0 < x/T := (Nat.le_div_iff_mul_le tp).mpr (by simpa using lo)
  have lh : L ≤ x/T := Nat.pow_log_le_self 2 xp.ne'
  have uh : x/T < 2*L := by
    simpa [L,j,pow_succ,Nat.mul_comm] using Nat.lt_pow_succ_log_self Nat.one_lt_two (x/T)
  have bottom : T ≤ x/L := (Nat.le_div_iff_mul_le lp).mpr
    (by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le tp).mp lh)
  have top : x/L < 2*T := (Nat.div_lt_iff_lt_mul lp).mpr
    (by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using (Nat.div_lt_iff_lt_mul tp).mp uh)
  refine ⟨j,Nat.log_mono_right (Nat.div_le_div_right hi),x/L-T,by omega,?_⟩
  have identity : start T j (x/L-T) = x/L*L := by
    unfold start; rw [Nat.add_sub_of_le bottom]
  rw [identity]
  exact ⟨Nat.div_mul_le_self ..,Nat.lt_div_mul_add lp⟩

/-- A shell has T possible starts; this counts all possible blocks through U. -/
theorem budget (T U : ℕ) :
    ((Finset.range (Nat.log 2 (U/T)+1)) ×ˢ (Finset.range T)).card =
      T*(Nat.log 2 (U/T)+1) := by simp [Nat.mul_comm]

/-- No row can occur in two scheduled blocks. -/
theorem unique_block {T j i x : ℕ} (tp : 0<T) (it : i<T)
    (lo : start T j i ≤ x) (hi : x < start T j i+2^j) :
    j = Nat.log 2 (x/T) ∧ i = x/2^j-T := by
  have lp : 0<2^j := by positivity
  have span : x/2^j = T+i := by
    have lower := (Nat.le_div_iff_mul_le lp).mpr lo
    have upper := (Nat.div_lt_iff_lt_mul lp).mpr
      (show x < (T+i+1)*2^j by simpa [start,Nat.add_mul] using hi)
    omega
  have down : T*2^j ≤ x :=
    (Nat.mul_le_mul_right _ (by omega : T≤T+i)).trans lo
  have above : x < (2*2^j)*T := by
    calc
      x < (T+i+1)*2^j := by simpa [start,Nat.add_mul] using hi
      _ ≤ (2*T)*2^j := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have low : 2^j ≤ x/T := (Nat.le_div_iff_mul_le tp).mpr (by simpa [Nat.mul_comm] using down)
  have high : x/T < 2^(j+1) := by simpa [pow_succ,Nat.mul_comm] using (Nat.div_lt_iff_lt_mul tp).mpr above
  have hn : x/T ≠ 0 := by omega
  have jl := (Nat.pow_le_iff_le_log Nat.one_lt_two hn).mp low
  have jh : ¬ j+1 ≤ Nat.log 2 (x/T) := fun bad =>
    (Nat.not_le.mpr high) ((Nat.pow_le_iff_le_log Nat.one_lt_two hn).mpr bad)
  omega

/-- Curvature bound from the chosen width and a cube-root cutoff. -/
theorem curvature {D T : ℕ} (cap : D≤T^3) (j i : ℕ) :
    D*(2^j)^3 ≤ (start T j i)^3 := by
  have h := Nat.mul_le_mul_right ((2^j)^3) cap
  rw [←Nat.mul_pow] at h
  exact h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) 3)

/-- The reciprocal curve after the rational shear, before taking its floor. -/
def shear (D p q x : ℚ) := p*x + q*D/x

theorem variation {D A L p q t : ℚ} (dp : 0≤D) (ap : 0<A) (lp : 0<L)
    (qp : 0≤q) (small : q≤L) (left : 0≤t) (right : t≤L)
    (curved : D*L^3≤A^3) (slope : |p-q*D/A^2|≤1/L) :
    shear D p q A - 1 ≤ shear D p q (A+t) ∧
    shear D p q (A+t) ≤ shear D p q A + 2 := by
  have xpos : 0 < A+t := by linarith
  have drift := mul_le_mul slope right left (by positivity)
  rw [one_div,inv_mul_cancel₀ lp.ne',←abs_of_nonneg left,←abs_mul,abs_le] at drift
  have dpos : 0≤D*t^2 := by positivity
  have qt : q*(D*t^2) ≤ L*(D*L^2) :=
    mul_le_mul small (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ left right 2) dp) dpos lp.le
  have factor : q*D*t^2 ≤ A^2*(A+t) := by
    nlinarith only [qt,curved,mul_nonneg (sq_nonneg A) left]
  have rest : 0 ≤ q*D*t^2/(A^2*(A+t)) := by positivity
  have short : q*D*t^2/(A^2*(A+t)) ≤ 1 :=
    (div_le_one (by positivity)).mpr factor
  have identity : shear D p q (A+t) - shear D p q A =
      (p-q*D/A^2)*t+q*D*t^2/(A^2*(A+t)) := by
    unfold shear; field_simp; ring
  constructor <;> linarith only [identity,drift.1,drift.2,rest,short]

/-- All row labels on the block belong to four consecutive integer levels. -/
theorem four_levels {a b : ℚ} (lower : a-1≤b) (upper : b≤a+2) :
    ⌊a⌋-1≤⌊b⌋ ∧ ⌊b⌋≤⌊a⌋+2 := by
  constructor
  · simpa using Int.floor_le_floor lower
  · simpa using Int.floor_le_floor upper

/-- Once a level is known, the true row quotient is an affine floor.
The subtraction takes place in ℕ and is exact because k≥p*x. -/
theorem quotient {D x p q k : ℕ} (qp : 0<q)
    (level : k=p*x+(q*D)/x) : D/x=(k-p*x)/q := by
  rw [level,Nat.add_sub_cancel_left,Nat.div_div_eq_div_mul,Nat.mul_comm x q]
  exact (Nat.mul_div_mul_left D x qp).symm

/-- The public schedule and a Dirichlet slope suffice for the four-level guarantee.
The same positive numerator and denominator apply everywhere on the truncated block. -/
theorem scheduled {D T j i : ℕ} (tp : 0<T) (cap : D≤T^3)
    (active : (start T j i)^2 ≤ D) :
    ∃ p q : ℕ, 0<p ∧ 0<q ∧ q≤2^j ∧ ∀ t : ℕ, t < 2^j →
      let a := (start T j i : ℚ)
      let base := ⌊shear D p q a⌋
      let level := ⌊shear D p q (a+t)⌋
      base-1 ≤ level ∧ level ≤ base+2 := by
  let A := start T j i
  let L := 2^j
  have ap : 0<A := by dsimp [A,start]; positivity
  have lp : 0<L := by dsimp [L]; positivity
  obtain ⟨p,q,qp,small,pp,err⟩ := ReciprocalSlopeApproximation.weights D ap lp
  refine ⟨p,q,pp active,qp,small,fun t ht => ?_⟩
  have ec : |(p : ℚ)-q*(D:ℚ)/(A:ℚ)^2| ≤ 1/(L:ℚ) := by
    rw [mul_div_assoc]
    exact err.trans (one_div_le_one_div_of_le (by exact_mod_cast lp) (by linarith))
  have v := variation (p:=(p:ℚ)) (q:=(q:ℚ)) (A:=(A:ℚ)) (D:=(D:ℚ)) (L:=(L:ℚ))
    (by positivity) (by exact_mod_cast ap) (by exact_mod_cast lp) (by positivity)
    (by exact_mod_cast small) (show (0:ℚ)≤t by positivity) (by exact_mod_cast ht.le)
    (by exact_mod_cast curvature cap j i) ec
  exact four_levels v.1 v.2

/-- The two potential boundary positions of a strict sublevel interval.
When its discriminant is nonpositive there are no crossings. -/
private noncomputable def edges (D p q c : ℤ) : Finset ℤ :=
  let s : ℤ := ((c^2-4*p*q*D-1).toNat).sqrt
  {-((s-c)/(2*p)),(c+s)/(2*p)+1}

private theorem crossing {D p q c x : ℤ} (pp : 0<p) (xp : 1<x)
    (hit : ¬ ((p:ℚ)*(x-1)+q*(D:ℚ)/(x-1)<c ↔ (p:ℚ)*x+q*(D:ℚ)/x<c)) :
    x ∈ edges D p q c := by
  have before := ReciprocalSlopeApproximation.integer_band (p:=p) (q:=q) (D:=D) (c:=c)
    pp (show 0<x-1 by omega)
  push_cast at before
  rw [before,ReciprocalSlopeApproximation.integer_band pp (show 0<x by omega)] at hit
  dsimp only at hit
  simp only [edges,Finset.mem_insert,Finset.mem_singleton]
  omega

/-- For four consecutive levels, at most six internal positions can change
the label. Together with the first row, they delimit at most seven affine runs. -/
theorem boundaries (D p q base : ℤ) (pp : 0<p) :
    ∃ cuts : Finset ℤ, cuts.card ≤ 6 ∧ ∀ x : ℤ, 1<x →
      let prev := ⌊shear D p q ((x:ℚ)-1)⌋
      let next := ⌊shear D p q x⌋
      base-1≤prev → prev≤base+2 → base-1≤next → next≤base+2 → prev≠next → x∈cuts := by
  let C : Finset ℤ := {base,base+1,base+2}
  have bound (c : ℤ) : (edges D p q c).card ≤ 2 := by
    dsimp [edges]
    exact (Finset.card_insert_le ..).trans (by simp)
  refine ⟨C.biUnion (edges D p q),Finset.card_biUnion_le.trans ?_,?_⟩
  · calc
      _ ≤ ∑ _ ∈ C, 2 := Finset.sum_le_sum (fun c _ => bound c)
      _ ≤ 6 := by
        have hC : C.card ≤ 3 := by
          dsimp [C]
          have two : ({base+1,base+2} : Finset ℤ).card ≤ 2 :=
            (Finset.card_insert_le ..).trans (by simp)
          exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right two 1)
        simp; omega
  · intro x xp prev next pl ph nl nh diff
    let c := max prev next
    have mask : c∈C := by
      simp only [C,Finset.mem_insert,Finset.mem_singleton,c]
      omega
    refine Finset.mem_biUnion.mpr ⟨c,mask,crossing pp xp ?_⟩
    change ¬ (shear D p q ((x:ℚ)-1) < (c:ℚ) ↔ shear D p q x < (c:ℚ))
    rw [←Int.floor_lt,←Int.floor_lt]
    change ¬ (prev<c ↔ next<c)
    dsimp [c]; omega

set_option exponentiation.threshold 8192 in
/-- At a 2048-bit cutoff the ceil-cube-root schedule needs at most 342
shells. This counts blocks separately from the large-integer operations within them. -/
theorem full_size_blocks {D T : ℕ} (low : 2^2047 ≤ D) (high : D < 2^2048)
    (ceil : D ≤ T^3) (least : (T-1)^3 < D) :
    2^682 < T ∧ T ≤ 2^683 ∧ T*(Nat.log 2 (D.sqrt/T)+1) ≤ 342*2^683 := by
  have lower : 2^682 < T := by
    by_contra! bad
    have h := (low.trans ceil).trans (Nat.pow_le_pow_left bad 3)
    exact (by decide +kernel : ¬(2^2047 ≤ ((2^682)^3 : ℕ))) h
  have upper : T ≤ 2^683 := by
    by_contra! bad
    have h := (Nat.pow_le_pow_left (by omega : 2^683≤T-1) 3).trans_lt (least.trans high)
    exact (by decide +kernel : ¬(((2^683)^3 : ℕ) < 2^2048)) h
  have root : D.sqrt < 2^1024 := Nat.sqrt_lt.mpr
    (high.trans_le (by decide +kernel : 2^2048 ≤ (2^1024)*(2^1024 : ℕ)))
  have tp : 0<T := Nat.zero_lt_of_lt lower
  have lim : D.sqrt/T < 2^342 := (Nat.div_lt_iff_lt_mul tp).mpr
    (root.trans_le ((by decide +kernel : 2^1024 ≤ (2^342)*(2^682 : ℕ)).trans
        (Nat.mul_le_mul_left _ lower.le)))
  have shells : Nat.log 2 (D.sqrt/T)+1 ≤ 342 := by
    by_cases z : D.sqrt/T=0
    · simp [z]
    · by_contra! bad
      have h := (Nat.pow_le_iff_le_log Nat.one_lt_two z).mpr (show 342≤Nat.log 2 (D.sqrt/T) by omega)
      omega
  exact ⟨lower,upper,(Nat.mul_le_mul upper shells).trans_eq (Nat.mul_comm ..)⟩

end PrimeFactors.ReciprocalPrefixBlocks
