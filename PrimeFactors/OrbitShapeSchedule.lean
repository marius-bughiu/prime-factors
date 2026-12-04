import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Exact comparison cost for distinguishing observable tails and periods
by a predetermined subset of pairs from indices 0 through T.
A cell (i,d) compares indices i and i+d. -/
namespace PrimeFactors.OrbitShapeSchedule

open Finset

abbrev Cell := ℕ × ℕ
def Valid (T : ℕ) (c : Cell) := 0<c.2 ∧ c.1+c.2≤T
def Hit (μ period : ℕ) (c : Cell) := μ≤c.1 ∧ period∣c.2

/-- Agreement on Q must imply agreement on every valid comparison. -/
def Preserves (T M : ℕ) (Q : Finset Cell) := ∀ μ period ν κ : ℕ,
  μ≤M → ν≤M → 0<period → 0<κ →
  (∀ c∈Q, Hit μ period c ↔ Hit ν κ c) →
  ∀ c, Valid T c → (Hit μ period c ↔ Hit ν κ c)

/-- A forced row comprises the last half of its available lags. -/
noncomputable def row (T i : ℕ) : Finset Cell :=
  (Ioc ((T-i)/2) (T-i)).image (fun d => (i,d))

noncomputable def early (T M : ℕ) : Finset Cell := (range M).biUnion (row T)

/-- Terminal comparisons use the last two thirds of the residual lag range. -/
noncomputable def terminal (T M : ℕ) : Finset Cell :=
  (Ioc ((T-M)/3) (T-M)).image (fun d => (T-d,d))

noncomputable def schedule (T M : ℕ) := early T M ∪ terminal T M

private theorem row_iff {T i j d : ℕ} : (j,d)∈row T i ↔ i=j ∧ (T-i)/2<d ∧ d≤T-i := by
  simp [row, eq_comm, and_left_comm, and_comm, and_assoc]

private theorem early_iff {T M i d : ℕ} : (i,d)∈early T M ↔ i<M ∧ (T-i)/2<d ∧ d≤T-i := by
  simp only [early,mem_biUnion,mem_range,row_iff]
  constructor
  · rintro ⟨j,h,rfl,w⟩
    exact ⟨h,w⟩
  · rintro ⟨h,w⟩
    exact ⟨i,h,rfl,w⟩

private theorem terminal_iff {T M i d : ℕ} : (i,d)∈terminal T M ↔
    i=T-d ∧ (T-M)/3<d ∧ d≤T-M := by
  simp [terminal, eq_comm, and_left_comm, and_comm, and_assoc]

private theorem terminal_wide {T M d : ℕ} (dpos : (T-M)/3<d) (top : d≤T) :
    (T-d,d)∈schedule T M := by
  apply mem_union.mpr
  by_cases small : d≤T-M
  · exact Or.inr (terminal_iff.mpr ⟨rfl,dpos,small⟩)
  · exact Or.inl (early_iff.mpr ⟨by omega,by omega,by omega⟩)

theorem schedule_valid {T M : ℕ} (bounded : M≤T) {c : Cell} (mem : c∈schedule T M) : Valid T c := by
  obtain ⟨i,d⟩ := c
  rcases mem_union.mp mem with left | right
  · obtain ⟨_,_,_⟩ := early_iff.mp left
    unfold Valid
    dsimp
    omega
  · obtain ⟨rfl,_,_⟩ := terminal_iff.mp right
    unfold Valid
    dsimp
    omega

private theorem largest_multiple {l n : ℕ} (positive : 0<l) (fits : l≤n) :
    ∃ d, l∣d ∧ l≤d ∧ d≤n ∧ n<d+l := by
  refine ⟨l*(n/l), dvd_mul_right .., Nat.le_mul_of_pos_right _ (Nat.div_pos fits positive), ?_, ?_⟩
  · rw [mul_comm]
    exact Nat.div_mul_le_self ..
  · have eq := Nat.mod_add_div n l
    have := Nat.mod_lt n positive
    omega

/-- The divisibility profile on the last two thirds of a finite range
distinguishes every possible positive period that fits in that range. -/
private theorem late_divisor {n l h : ℕ} (positive : 0<l) (fits : l≤n)
    (same : ∀ d, n/3<d → d≤n → l∣d → h∣d) : h∣l := by
  by_cases high : n/3<l
  · exact same l high fits dvd_rfl
  · obtain ⟨d,hd,low,top,next⟩ := largest_multiple positive fits
    have last := same d (by omega) top hd
    have prev := same (d-l) (by omega) (by omega) (Nat.dvd_sub hd dvd_rfl)
    have diff := Nat.dvd_sub last prev
    rwa [show d-(d-l)=l by omega] at diff

private theorem enabled_row {T M μ period : ℕ} (early_tail : μ<M) (live : μ+period≤T) (lp : 0<period) :
    ∃ d, (μ,d)∈schedule T M ∧ Hit μ period (μ,d) := by
  obtain ⟨d,hd,low,top,next⟩ := largest_multiple lp (show period≤T-μ by omega)
  exact ⟨d, mem_union_left _ (early_iff.mpr ⟨early_tail,by omega,top⟩), le_rfl,hd⟩

private theorem enabled {T M μ period : ℕ} (tail : μ≤M) (live : μ+period≤T) (lp : 0<period) :
    ∃ c∈schedule T M, Hit μ period c := by
  rcases lt_or_eq_of_le tail with lt | rfl
  · obtain ⟨d,mem,hit⟩ := enabled_row lt live lp
    exact ⟨_,mem,hit⟩
  · obtain ⟨d,hd,low,top,next⟩ := largest_multiple lp (show period≤T-μ by omega)
    exact ⟨_, terminal_wide (M:=μ) (by omega) (by omega), (by omega : μ≤T-d), hd⟩

private theorem live_of_hit {T μ period : ℕ} {c : Cell} (valid : Valid T c)
    (hit : Hit μ period c) : μ+period≤T := by
  have div := Nat.le_of_dvd valid.1 hit.2
  exact (Nat.add_le_add hit.1 div).trans valid.2

/-- A live shape agreeing with a second shape on the schedule has the
same tail and period as the second shape. -/
theorem recover {T M μ period ν κ : ℕ} (bounded : M≤T) (mu : μ≤M) (nu : ν≤M)
    (lp : 0<period) (kp : 0<κ) (live : μ+period≤T)
    (same : ∀ c∈schedule T M, Hit μ period c ↔ Hit ν κ c) : μ=ν ∧ period=κ := by
  obtain ⟨c,mem,hit⟩ := enabled mu live lp
  have live' := live_of_hit (schedule_valid bounded mem) ((same c mem).mp hit)
  have tail_le {μ period ν κ : ℕ} (mt : μ≤M) (nt : ν≤M) (fits : μ+period≤T) (pos : 0<period)
      (agree : ∀ c∈schedule T M, Hit μ period c → Hit ν κ c) : ν≤μ := by
    rcases lt_or_eq_of_le mt with lt | rfl
    · obtain ⟨d,hm,hit⟩ := enabled_row lt fits pos
      exact (agree _ hm hit).1
    · exact nt
  have eq := le_antisymm (tail_le nu mu live' kp (fun c hm => (same c hm).mpr))
    (tail_le mu nu live lp (fun c hm => (same c hm).mp))
  subst ν
  refine ⟨rfl, Nat.dvd_antisymm ?_ ?_⟩
  · apply late_divisor (n:=T-μ) kp (by omega)
    intro d inrange top hd
    have mem := terminal_wide (T:=T) (M:=M) (d:=d) (by omega) (by omega)
    exact ((same _ mem).mpr ⟨by dsimp;omega,hd⟩).2
  · apply late_divisor (n:=T-μ) lp (by omega)
    intro d inrange top hd
    have mem := terminal_wide (T:=T) (M:=M) (d:=d) (by omega) (by omega)
    exact ((same _ mem).mp ⟨by dsimp;omega,hd⟩).2

theorem sufficient {T M : ℕ} (bounded : M≤T) : Preserves T M (schedule T M) := by
  intro μ period ν κ mu nu lp kp same c valid
  constructor
  · intro hit
    obtain ⟨rfl,rfl⟩ := recover bounded mu nu lp kp (live_of_hit valid hit) same
    exact hit
  · intro hit
    obtain ⟨rfl,rfl⟩ := recover bounded nu mu kp lp (live_of_hit valid hit) (fun d hd => (same d hd).symm)
    exact hit

/-- If the second shape can only lose comparisons, preservation requires
a queried cell detecting any observable loss. -/
private theorem distinguishing {T M μ ν p q : ℕ} {Q : Finset Cell}
    (pres : Preserves T M Q) (mu : μ≤M) (nu : ν≤M) (pp : 0<p) (qp : 0<q)
    (nested : ∀ c, Hit ν q c → Hit μ p c) {w : Cell} (valid : Valid T w)
    (yes : Hit μ p w) (no : ¬Hit ν q w) :
    ∃ c∈Q, Hit μ p c ∧ ¬Hit ν q c := by
  by_contra! same
  have eq := pres μ p ν q mu nu pp qp (fun c h => ⟨same c h,nested c⟩) w valid
  exact no (eq.mp yes)

/-- Neighboring tails with the same period force each late lag in every
row strictly before M. Only that one cell distinguishes the shapes. -/
theorem mandatory_early {T M : ℕ} {Q : Finset Cell} (legal : ∀ c∈Q, Valid T c)
    (pres : Preserves T M Q) : early T M ⊆ Q := by
  rintro ⟨i,d⟩ mem
  obtain ⟨iM,late,top⟩ := early_iff.mp mem
  have dp : 0<d := by omega
  have allowed : Valid T (i,d) := ⟨dp,by dsimp;omega⟩
  have no : ¬Hit (i+1) d (i,d) := fun h => (Nat.not_succ_le_self i) h.1
  obtain ⟨⟨j,e⟩, inQ, yes, lost⟩ := distinguishing pres iM.le iM dp dp
    (fun c h => ⟨(Nat.le_succ i).trans h.1,h.2⟩) allowed ⟨le_rfl,dvd_rfl⟩ no
  have ij : i=j := by
    have low := yes.1
    have high : ¬i+1≤j := fun h => lost ⟨h,yes.2⟩
    change i≤j at low
    omega
  subst j
  have ev := legal (i,e) inQ
  obtain ⟨ep,bound⟩ := ev
  change 0<e at ep
  change i+e≤T at bound
  obtain ⟨v,hv⟩ := yes.2
  change e=d*v at hv
  have vp : 0<v := by by_contra! h; simp [show v=0 by omega] at hv; omega
  have vlt : v<2 := Nat.lt_of_mul_lt_mul_left (show d*v<d*2 by omega)
  have ed : e=d := by simpa [show v=1 by omega] using hv
  simpa [ed] using inQ

/-- After all tails end, each lag greater than one third of the remaining
range is required somewhere. Periods d and 2d force just this lag. -/
theorem mandatory_lag {T M d : ℕ} {Q : Finset Cell} (legal : ∀ c∈Q, Valid T c)
    (pres : Preserves T M Q) (late : (T-M)/3<d) (top : d≤T-M) :
    ∃ c∈Q, M≤c.1 ∧ c.2=d := by
  have dp : 0<d := by omega
  have no : ¬ Hit M (2*d) (M,d) := by
    intro h
    have bound := Nat.le_of_dvd dp h.2
    omega
  obtain ⟨⟨i,e⟩,mem,yes,lost⟩ := distinguishing pres le_rfl le_rfl dp (by omega : 0<2*d)
    (fun c h => ⟨h.1,(dvd_mul_left d 2).trans h.2⟩) (w:=(M,d)) ⟨dp,by dsimp;omega⟩
    ⟨le_rfl,dvd_rfl⟩ no
  have mi : M ≤ i := yes.1
  obtain ⟨ep,bound⟩ := legal (i,e) mem
  change 0<e at ep
  change i+e≤T at bound
  obtain ⟨v,hv⟩ := yes.2
  change e=d*v at hv
  have vp : 0<v := by by_contra! h; simp [show v=0 by omega] at hv; omega
  have vlt : v<3 := Nat.lt_of_mul_lt_mul_left (show d*v<d*3 by omega)
  have not_two : v≠2 := by
    intro eq
    apply lost ⟨mi,?_⟩
    change 2*d ∣ e
    rw [hv,eq,Nat.mul_comm]
  exact ⟨_,mem,mi,by simpa only [show v=1 by omega,mul_one] using hv⟩

private theorem early_disjoint {T M : ℕ} {S : Finset Cell}
    (late : ∀ c∈S, M≤c.1) : Disjoint (early T M) S := by
  apply disjoint_left.mpr
  rintro ⟨i,d⟩ h mem
  exact (not_le_of_gt (early_iff.mp h).1) (late _ mem)

theorem early_card (T M : ℕ) :
    (early T M).card = ∑ i ∈ range M, ((T-i+1)/2) := by
  rw [early,card_biUnion]
  · apply sum_congr rfl
    intro i _
    rw [row,card_image_of_injective _ (fun j k h => congrArg Prod.snd h),Nat.card_Ioc]
    omega
  · intro j _ k _ different
    apply disjoint_left.mpr
    rintro ⟨i,d⟩ left right
    exact different ((row_iff.mp left).1.trans (row_iff.mp right).1.symm)

/-- Size of the exhibited comparison menu, using n=T−M. -/
theorem schedule_card {T M : ℕ} (bounded : M≤T) :
    (schedule T M).card = (∑ i ∈ range M, ((T-i+1)/2)) + ((T-M)-(T-M)/3) := by
  rw [schedule,card_union_of_disjoint,early_card,terminal,
    card_image_of_injective _ (fun j k h => congrArg Prod.snd h),Nat.card_Ioc]
  apply early_disjoint
  rintro ⟨i,d⟩ mem
  obtain ⟨eq,_,top⟩ := terminal_iff.mp mem
  dsimp
  omega

/-- Exact optimum over *all* predetermined legal menus. The mandatory
early cells are disjoint from the additional mandatory later-row lags. -/
theorem optimal {T M : ℕ} (bounded : M≤T) {Q : Finset Cell}
    (legal : ∀ c∈Q, Valid T c) (pres : Preserves T M Q) :
    (schedule T M).card ≤ Q.card := by
  let R := Q.filter (fun c => M≤c.1)
  have sub : Ioc ((T-M)/3) (T-M) ⊆ R.image Prod.snd := by
    intro d hd
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hd
    obtain ⟨c,mem,large,eq⟩ := mandatory_lag legal pres lo hi
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem,large⟩,eq⟩
  have count := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ioc] at count
  rw [schedule_card bounded, ←early_card]
  calc
    _ ≤ (early T M).card+R.card := Nat.add_le_add_left count _
    _ = (early T M ∪ R).card := (card_union_of_disjoint
      (early_disjoint (fun _ h => (mem_filter.mp h).2))).symm
    _ ≤ Q.card := card_le_card (union_subset (mandatory_early legal pres) (filter_subset ..))

private theorem clipped {T μ p : ℕ} {c : Cell} (valid : Valid T c) :
    Hit (min μ T) p c ↔ Hit μ p c := by
  have earlier : c.1<T := by have := valid.1; have := valid.2; omega
  unfold Hit
  have tail : min μ T ≤ c.1 ↔ μ ≤ c.1 := by omega
  rw [tail]

/-- At horizon T a longer initial tail gives no equality. Thus the
restriction M≤T in the cost formula loses no observable shapes. -/
theorem cap_tail {Q : Finset Cell} {T M : ℕ} (legal : ∀ c∈Q, Valid T c) :
    Preserves T M Q ↔ Preserves T (min M T) Q := by
  constructor
  · intro h μ p ν q mh nh pp qp same
    exact h μ p ν q (mh.trans (min_le_left ..)) (nh.trans (min_le_left ..)) pp qp same
  · intro h μ p ν q mh nh pp qp same c v
    have result := h (min μ T) p (min ν T) q (min_le_min mh le_rfl) (min_le_min nh le_rfl)
      pp qp (fun x mem => by simpa only [clipped (legal x mem)] using same x mem) c v
    simpa only [clipped v] using result

private theorem half_sum (T : ℕ) :
    (∑ i ∈ range T, ((i+2)/2)) = (T+1)^2/4 := by
  induction T using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h _ =>
    rw [sum_range_succ,sum_range_succ,h]
    change (n+1)^2/4 + (n+2)/2 + (n+3)/2 = (n+3)^2/4
    rw [show (n+3)^2=(n+1)^2+4*(n+2) by ring]
    omega

/-- Without an effective tail bound the minimum cost is quadratic. -/
theorem unrestricted_card (T : ℕ) : (schedule T T).card = (T+1)^2/4 := by
  rw [schedule_card le_rfl]
  simp only [Nat.sub_self,Nat.zero_div,Nat.add_zero]
  rw [← half_sum T, ← sum_range_reflect (fun j => (j+2)/2) T]
  apply sum_congr rfl
  intro i hi
  have bound := mem_range.mp hi
  omega

/-- In the unrestricted case each cell of the displayed optimal menu is
individually mandatory. No other minimum-size legal menu exists. -/
theorem unrestricted_required {T : ℕ} {Q : Finset Cell} (legal : ∀ c∈Q, Valid T c)
    (pres : Preserves T T Q) : schedule T T ⊆ Q := by
  have empty : terminal T T = ∅ := by simp [terminal]
  rw [schedule,empty,union_empty]
  exact mandatory_early legal pres

end PrimeFactors.OrbitShapeSchedule
