import PrimeFactors.WedgeChartBudget

/-! # Candidate counts for the two charts of the positive-two square decision

For n congruent to seven modulo eight the first chart scans even y, and
the second chart scans two classes of u modulo eight. Each candidate
requires one integer square test. Three setup square roots suffice for all four
endpoints.
-/

namespace PrimeFactors.PositiveTwoChartBudget

open Finset
open private PrimeFactors.WedgeChartBudget.compare_scales from PrimeFactors.WedgeChartBudget

def evenLower (n : ℕ) := (n/2).sqrt
def evenUpper (n : ℕ) := (4*n/7).sqrt
def oddUpper (n : ℕ) := (9*n/7).sqrt

private theorem root_divide (z m : ℕ) (mp : 0 < m) : z.sqrt/m = (z/m^2).sqrt := by
  have cut (k : ℕ) : k ≤ z.sqrt/m ↔ k ≤ (z/m^2).sqrt := by
    rw [Nat.le_div_iff_mul_le mp, Nat.le_sqrt', Nat.le_sqrt', mul_pow,
      Nat.le_div_iff_mul_le (pow_pos mp 2)]
  exact le_antisymm ((cut _).mp le_rfl) ((cut _).mpr le_rfl)

/-- Both upper endpoints follow by division from one integer square root.
Together with sqrt(n/2) and sqrt(n) this gives three setup roots. -/
theorem shared_upper (n : ℕ) :
    let g := (36*n/7).sqrt
    evenUpper n = g/3 ∧ oddUpper n = g/2 := by
  dsimp only
  rw [root_divide _ 3 (by decide), root_divide _ 2 (by decide)]
  constructor <;> apply congrArg Nat.sqrt <;> omega

noncomputable def evenYs (n : ℕ) : Finset ℕ :=
  (Ioc (evenLower n) (evenUpper n)).filter fun y => y%2 = 0

noncomputable def oddUs (n : ℕ) : Finset ℕ :=
  (Ioc n.sqrt (oddUpper n)).filter fun u => u^2 ≡ n+2 [MOD 16]

/-- The two offsets give the modular lanes (u+s) divisible by eight. -/
def offset (n : ℕ) := if n%16 = 7 then 3 else 1

def evenCost (n : ℕ) := evenUpper n / 2 - evenLower n / 2

def laneCost (lo hi shift : ℕ) := (hi+shift)/8 - (lo+shift)/8

def oddCost (n : ℕ) := laneCost n.sqrt (oddUpper n) (offset n) +
  laneCost n.sqrt (oddUpper n) (8-offset n)

def twoCost (n : ℕ) := evenCost n + oddCost n

def singleCost (n : ℕ) := n.sqrt/2 - evenLower n/2

private theorem lane_card (lo hi shift m : ℕ) (mp : 0 < m) :
    ((Ioc lo hi).filter (fun z => (z+shift)%m = 0)).card =
      (hi+shift)/m - (lo+shift)/m := by
  let I := Ioc ((lo+shift)/m) ((hi+shift)/m)
  have card : ((Ioc lo hi).filter (fun z => (z+shift)%m=0)).card = I.card := by
    apply card_bij' (fun z _ => (z+shift)/m) (fun i _ => m*i-shift)
    · intro z hz
      obtain ⟨⟨low,high⟩,fits⟩ := (Finset.mem_filter.mp hz).imp Finset.mem_Ioc.mp id
      have eq := Nat.div_add_mod (z+shift) m
      apply mem_Ioc.mpr
      refine ⟨(Nat.div_lt_iff_lt_mul mp).mpr ?_, Nat.div_le_div_right (by omega)⟩
      rw [mul_comm]
      omega
    · intro i hi'
      obtain ⟨low,high⟩ := mem_Ioc.mp hi'
      have gt := (Nat.div_lt_iff_lt_mul mp).mp low
      have le := (Nat.le_div_iff_mul_le mp).mp high
      rw [mul_comm i m] at gt le
      have eq : m*i-shift+shift = m*i := by omega
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by rw [eq]; simp⟩
    · intro z hz
      have fits := (mem_filter.mp hz).2
      have eq := Nat.div_add_mod (z+shift) m
      omega
    · intro i hi'
      have gt := (Nat.div_lt_iff_lt_mul mp).mp (mem_Ioc.mp hi').1
      rw [mul_comm i m] at gt
      have eq : m*i-shift+shift=m*i := by omega
      rw [eq, Nat.mul_div_cancel_left _ mp]
  simpa [I] using card

private theorem lanes {n : ℕ} (cong : n%8=7) (u : ℕ) :
    (u^2 ≡ n+2 [MOD 16]) ↔
      (u+offset n)%8=0 ∨ (u+(8-offset n))%8=0 := by
  have table : ∀ x y : Fin 16, x.val%8=7 →
      ((y.val^2)%16 = (x.val+2)%16 ↔
        (y.val+offset x.val)%8=0 ∨ (y.val+(8-offset x.val))%8=0) := by decide +kernel
  have one := table ⟨n%16, Nat.mod_lt _ (by decide)⟩ ⟨u%16, Nat.mod_lt _ (by decide)⟩
  have oct : (n%16)%8=n%8 := Nat.mod_mod_of_dvd n (by decide)
  have mod16 := Nat.mod_modEq u 16
  have mod8 := mod16.of_dvd (by decide : 8∣16)
  change u^2%16=(n+2)%16 ↔ _
  simpa only [Fin.val_mk,oct,cong, true_implies,offset,Nat.mod_mod,
    show (u%16)^2%16=u^2%16 from mod16.pow 2,
    show (n%16+2)%16=(n+2)%16 from (Nat.mod_modEq n 16).add_right 2,
    show ∀ s, (u%16+s)%8 = (u+s)%8 from fun s => mod8.add_right s] using one

/-- Exact full-scan sizes. Each of the two odd lanes advances by eight. -/
theorem counts {n : ℕ} (cong : n%8=7) :
    (evenYs n).card = evenCost n ∧ (oddUs n).card = oddCost n := by
  constructor
  · simpa [evenYs, evenCost] using lane_card (evenLower n) (evenUpper n) 0 2 (by decide)
  · let lane := fun s : ℕ => (Ioc n.sqrt (oddUpper n)).filter fun u => (u+s)%8=0
    have shift : offset n=3 ∨ offset n=1 := by unfold offset; split <;> simp
    have setEq : oddUs n = lane (offset n) ∪ lane (8-offset n) := by
      ext u
      simp [oddUs, lane, lanes cong, and_or_left]
    have dis : Disjoint (lane (offset n)) (lane (8-offset n)) := by
      apply disjoint_left.mpr
      intro u hu hv
      have one := (mem_filter.mp hu).2
      have two := (mem_filter.mp hv).2
      rcases shift with shift | shift <;> rw [shift] at one two <;> omega
    rw [setEq, card_union_of_disjoint dis, oddCost, laneCost, laneCost,
      lane_card _ _ _ 8 (by decide), lane_card _ _ _ 8 (by decide)]

theorem single_count (n : ℕ) :
    ((Ioc (evenLower n) n.sqrt).filter (fun y => y%2=0)).card = singleCost n := by
  simpa [singleCost] using lane_card (evenLower n) n.sqrt 0 2 (by decide)

private theorem scale {n d s k : ℕ} (dp : 0 < d) (sp : 0 < s)
    (kl : k^2*d ≤ 1000000^2*s) (kh : 1000000^2*s ≤ (k+1)^2*d) :
    let x := (s*n/d).sqrt
    k*n.sqrt < 1000000*(x+1) ∧ 1000000*x < (k+1)*(n.sqrt+1) := by
  let x := (s*n/d).sqrt
  have low : x^2*d ≤ s*n := (Nat.le_div_iff_mul_le dp).mp (Nat.sqrt_le' _)
  have high : s*n < (x+1)^2*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_sqrt' _)
  have lowR := Nat.mul_le_mul_left s (Nat.sqrt_le' n)
  have highR := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_sqrt' n) sp
  refine ⟨PrimeFactors.WedgeChartBudget.compare_scales (m:=s) (n:=d) (by decide) kl ?_,
    PrimeFactors.WedgeChartBudget.compare_scales (m:=d) (n:=s) (by omega) kh ?_⟩
  · rw [mul_comm d]
    exact lowR.trans_lt high
  · rw [mul_comm d]
    exact low.trans_lt highR

private theorem lane_round {lo hi : ℕ} (le : lo ≤ hi) (s : ℕ) :
    8*laneCost lo hi s + lo ≤ hi+7 ∧ hi ≤ 8*laneCost lo hi s + lo+7 := by
  have order : (lo+s)/8 ≤ (hi+s)/8 := Nat.div_le_div_right (by omega)
  unfold laneCost
  omega

/-- The discrepancy between the root count and the weighted interval
lengths is at most ten after multiplication by four. -/
private theorem rounding (n : ℕ) :
    4*twoCost n + 2*evenLower n + n.sqrt ≤ 2*evenUpper n + oddUpper n + 10 ∧
    2*evenUpper n + oddUpper n ≤ 4*twoCost n + 2*evenLower n + n.sqrt + 10 := by
  have evenLe : evenLower n ≤ evenUpper n := Nat.sqrt_le_sqrt (by omega)
  have oddLe : n.sqrt ≤ oddUpper n := Nat.sqrt_le_sqrt (by omega)
  have evenOrder : evenLower n/2 ≤ evenUpper n/2 := Nat.div_le_div_right evenLe
  have evenError : 2*evenCost n + evenLower n ≤ evenUpper n+1 ∧
      evenUpper n ≤ 2*evenCost n + evenLower n+1 := by unfold evenCost; omega
  have first := lane_round oddLe (offset n)
  have second := lane_round oddLe (8-offset n)
  unfold twoCost oddCost
  omega

/-- The bounds use r+1 on the lower side and r on the upper side, so the
percentages also hold relative to the unrounded real square root. -/
theorem ratio {n : ℕ} (large : 10000000 ≤ n.sqrt) :
    (5788*(n.sqrt+1) < 100000*twoCost n ∧ 100000*twoCost n < 5789*n.sqrt) ∧
    (14644*(n.sqrt+1) < 100000*singleCost n ∧ 100000*singleCost n < 14645*n.sqrt) := by
  obtain ⟨al, ah⟩ := scale (n:=n) (d:=2) (s:=1) (k:=707106) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  simp only [one_mul] at al ah
  change 707106*n.sqrt < 1000000*(evenLower n+1) at al
  change 1000000*evenLower n < 707107*(n.sqrt+1) at ah
  obtain ⟨bl, bh⟩ := scale (n:=n) (d:=7) (s:=4) (k:=755928) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  change 755928*n.sqrt < 1000000*(evenUpper n+1) at bl
  change 1000000*evenUpper n < 755929*(n.sqrt+1) at bh
  obtain ⟨cl, ch⟩ := scale (n:=n) (d:=7) (s:=9) (k:=1133893) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  change 1133893*n.sqrt < 1000000*(oddUpper n+1) at cl
  change 1000000*oddUpper n < 1133894*(n.sqrt+1) at ch
  obtain ⟨lo, hi⟩ := rounding n
  have sr : evenLower n ≤ n.sqrt := Nat.sqrt_le_sqrt (Nat.div_le_self ..)
  unfold singleCost
  omega

/-- Between 5.788% and 5.789% of the real radius in per-candidate square
tests, versus 14.644% to 14.645% for the single even-coordinate chart. -/
theorem full_size {n : ℕ} (big : 2^2047 ≤ n) :
    (5788*(n.sqrt+1) < 100000*twoCost n ∧ 100000*twoCost n < 5789*n.sqrt) ∧
    (14644*(n.sqrt+1) < 100000*singleCost n ∧ 100000*singleCost n < 14645*n.sqrt) := by
  apply ratio
  exact Nat.le_sqrt'.mpr ((by decide +kernel : 10000000^2 ≤ (2:ℕ)^2047).trans big)

/-- Optimal continuous split for charts with densities one half and one
quarter. The variable part of four times the cost is 2y+u where u=2y−x.
The minimizing cut has y=2x, which forces 7y²=4n and 7u²=9n. -/
theorem optimal_split {n x y : ℝ} (pos : 0 ≤ n) (yn : 0 ≤ y) (xy : x ≤ y)
    (form : n = 2*y^2-x^2) :
    Real.sqrt (7*n) ≤ 2*y+(2*y-x) ∧
    (Real.sqrt (7*n) = 2*y+(2*y-x) ↔ y=2*x) ∧
    (y=2*x → 7*y^2=4*n ∧ 7*(2*y-x)^2=9*n) := by
  have identity : (2*y+(2*y-x))^2 - 7*n = 2*(y-2*x)^2 := by rw [form]; ring
  have norm := Real.sq_sqrt (by positivity : 0 ≤ 7*n)
  have nonneg : 0 ≤ 2*y+(2*y-x) := by linarith only [yn,xy]
  have bound := (sq_le_sq₀ (Real.sqrt_nonneg (7*n)) nonneg).mp (by nlinarith only [identity,norm,sq_nonneg (y-2*x)])
  refine ⟨bound, ⟨?_, ?_⟩, ?_⟩
  · intro eq
    rw [eq] at norm
    have z : (y-2*x)^2=0 := by linarith only [norm,identity]
    linarith only [sq_eq_zero_iff.mp z]
  · intro eq
    apply le_antisymm bound
    apply (sq_le_sq₀ nonneg (Real.sqrt_nonneg _)).mp
    have z : y-2*x=0 := by linarith only [eq]
    rw [z, zero_pow (by decide), mul_zero] at identity
    linarith only [identity,norm]
  · rintro rfl
    rw [form]
    constructor <;> ring

private theorem control_of_endpoints {n a b c d even odd single : ℕ}
    (ha : (n/2).sqrt = a) (hb : (4*n/7).sqrt = b) (hc : n.sqrt = c) (hd : (9*n/7).sqrt = d)
    (he : b/2-a/2 = even)
    (ho : laneCost c d (offset n) + laneCost c d (8-offset n) = odd)
    (hs : c/2-a/2 = single) :
    (evenCost n, oddCost n, twoCost n, singleCost n) = (even, odd, even+odd, single) := by
  simp only [twoCost, evenCost, oddCost, singleCost, evenLower, evenUpper, oddUpper,
    ha, hb, hc, hd, he, ho, hs]

/-- The matched controls charge both charts in their entirety, without
early termination on a represented input. -/
theorem controls :
    (evenCost 568759, oddCost 568759, twoCost 568759, singleCost 568759) = (19,26,45,111) ∧
    (evenCost 830903, oddCost 830903, twoCost 830903, singleCost 830903) = (22,30,52,133) := by
  constructor
  · exact control_of_endpoints (n:=568759) (a:=533) (b:=570) (c:=754) (d:=855)
      (even:=19) (odd:=26) (single:=111)
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact control_of_endpoints (n:=830903) (a:=644) (b:=689) (c:=911) (d:=1033)
      (even:=22) (odd:=30) (single:=133)
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (Nat.eq_sqrt'.mpr ⟨by decide +kernel, by decide +kernel⟩).symm
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeFactors.PositiveTwoChartBudget
