import PrimeFactors.TiltedLifted

/-! Drop the shift constraints at exactly j coordinates, even if fewer
than j have failed. A common translation on four nonpivot digits pays
for incomplete periods in proportion to the actual block widths. -/
namespace PrimeFactors.TiltedFractional
open Finset TiltedPivotScores

variable {ι : Type*}

/-- Extend the genuine failures to the end of the schedule group. -/
theorem pad [DecidableEq ι] {xs : List ι} {failed : ι → Bool} {j : ℕ}
    (nd : xs.Nodup) (low : (xs.filter failed).length ≤ j) (high : j ≤ xs.length) :
    ∃ marked : ι → Bool, (∀ i ∈ xs, failed i = true → marked i = true) ∧
      (xs.filter marked).length = j := by
  let S := (xs.filter failed).toFinset
  have sub : S ⊆ xs.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
  have l : S.card ≤ j := by
    unfold S
    rwa [List.toFinset_card_of_nodup (nd.filter _)]
  have h : j ≤ xs.toFinset.card := by rwa [List.toFinset_card_of_nodup nd]
  obtain ⟨T,st,ts,e⟩ := exists_subsuperset_card_eq sub l h
  refine ⟨fun i => decide (i ∈ T),fun i hi f => decide_eq_true (st
    (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hi,f⟩))),?_⟩
  rw [← List.toFinset_card_of_nodup (nd.filter _), List.toFinset_filter]
  convert e using 2
  ext i
  simp only [mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hi => ⟨ts hi,hi⟩⟩

/-- The pivot is recomputed *after* padding. It is the first unmarked
eligible prime, and the empty choice imposes no square condition. -/
theorem repivot {xs : List ι} {eligible square marked : ι → Bool}
    (chosen : ∀ i, xs.find? (fun x => eligible x && !marked x) = some i →
      square i = true) :
    reflected eligible square marked xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    rw [reflected]
    by_cases h : (eligible i && !marked i) = true
    · rw [if_pos h]
      exact chosen i (List.find?_cons_of_pos h)
    · rw [if_neg h]
      apply ih
      intro k hk
      apply chosen k
      simp [List.find?_cons, h, hk]

/-- At marked positions any digit is allowed. At all others invoke the
shift identity and, at the recomputed pivot, the square-only identity. -/
theorem padded_score {xs : List ι} {eligible ordinary square marked failed : ι → Bool}
    {j : ℕ} (includes : ∀ i ∈ xs, failed i = true → marked i = true)
    (count : (xs.filter marked).length = j)
    (good : ∀ i ∈ xs, failed i = false → marked i = false → ordinary i = true)
    (chosen : ∀ i, xs.find? (fun x => eligible x && !marked x) = some i →
      square i = true) :
    score eligible square ordinary xs ≤ j := by
  rw [←count]
  apply score_le_failures _ (repivot chosen)
  intro i hi ok
  have h := includes i hi
  exact good i hi (by cases f : failed i <;> simp_all) ok

/-- The smallest j coordinate sizes give a uniform lower bound on
the product of the j dropped moduli, in any arrangement of failures. -/
theorem smallest {s t : List ℕ} (sub : s.Sublist t) (ord : t.Pairwise (· ≤ ·)) :
    (t.take s.length).prod ≤ s.prod := by
  induction sub with
  | slnil => simp
  | @cons l₁ l₂ a h ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    refine le_trans ?_ (ih tail)
    cases e : l₁.length with
    | zero => simp
    | succ k =>
      have hk : k < l₂.length := by have := h.length_le; omega
      rw [List.take_succ_cons, List.prod_cons, List.take_succ_eq_append_getElem hk,
        List.prod_append, List.prod_singleton, mul_comm]
      exact Nat.mul_le_mul_left _ (head _ (List.getElem_mem hk))
  | cons₂ _ _ ih =>
    rw [List.length_cons,List.take_succ_cons,List.prod_cons,List.prod_cons]
    exact Nat.mul_le_mul_left _ (ih (List.pairwise_cons.mp ord).2)

/-- With period p after dropping digits, round the giant step down.
The stated width pays for one initial translation plus all c remainders. -/
theorem rounded {p B Q c W D : ℕ} (pp : 0 < p) (bp : 0 < B)
    (small : p*B ≤ Q) (room : D*B+(c+1)*Q ≤ W*c*B) :
    let U := W/p*p
    p ∣ U ∧ U ≤ W ∧ D+p ≤ U*c := by
  refine ⟨dvd_mul_left ..,Nat.div_mul_le_self ..,?_⟩
  have b := Nat.mod_add_div W p
  have r := Nat.mod_lt W pp
  have w : W ≤ W/p*p+p := by rw [mul_comm (W/p)]; omega
  apply le_of_mul_le_mul_right _ bp
  nlinarith only [room, Nat.mul_le_mul_left (c+1) small,
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right c w)]

theorem single {p B Q W D : ℕ} (bp : 0 < B)
    (small : p*B ≤ Q) (room : D*B+Q ≤ W*B) : D+p ≤ W := by
  apply le_of_mul_le_mul_right _ bp
  nlinarith

variable {G : Type*} [AddGroup G] [Fintype G]

/-- Each prefix has residue u modulo R. The suffix read at position t
gets translated by the same phase h for every prefix. -/
noncomputable def visits (N R u : ℕ) (key : ℕ → G) (W : G → ℕ) (h : G) : ℕ :=
  ∑ t ∈ range N, if u+R*t < W (key t-h) then 1 else 0

/-- Sum over every translation. Each suffix character occurs once at
each position, and each individual width costs at most W/R + 1. -/
theorem average (N R u : ℕ) (pos : 0 < R) (key : ℕ → G) (W : G → ℕ) :
    R*(∑ h, visits N R u key W h) ≤ ∑ z, (W z+R) := by
  unfold visits
  rw [sum_comm]
  have changeKey (t : ℕ) :
      (∑ h : G, if u+R*t < W (key t-h) then 1 else 0 : ℕ) =
        ∑ z : G, if u+R*t < W z then 1 else 0 :=
    (Equiv.subLeft (key t)).sum_comp (fun z => if u+R*t < W z then 1 else 0)
  simp_rw [changeKey]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro z _
  rw [←card_filter]
  have cap : ((range N).filter fun t => u+R*t < W z) ⊆ range (W z/R+1) := by
    intro t ht
    have low := (mem_filter.mp ht).2
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le pos, mul_comm]
    omega
  have h := card_le_card cap
  rw [card_range] at h
  exact (Nat.mul_le_mul_left R h).trans (by
    rw [mul_add,mul_one,mul_comm R]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _)

/-- One common phase works for all prefixes and all score widths.
The histogram algorithm can choose any minimizing phase. -/
theorem one_phase (S : Finset ι) (N R : ℕ) (pos : 0 < R) (u : ι → ℕ)
    (key : ι → ℕ → G) (W : ι → G → ℕ) :
    ∃ h : G, Fintype.card G * (R * ∑ i ∈ S, visits N R (u i) (key i) (W i) h) ≤
      ∑ i ∈ S, ∑ z, (W i z+R) := by
  have all := sum_le_sum (s := S) (fun i _ => average N R (u i) pos (key i) (W i))
  rw [←Finset.mul_sum, sum_comm] at all
  have sum : (∑ h : G, Fintype.card G *
      (R * ∑ i ∈ S, visits N R (u i) (key i) (W i) h)) ≤
      ∑ _h : G, ∑ i ∈ S, ∑ z, (W i z+R) := by
    rw [←Finset.mul_sum,←Finset.mul_sum,sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_left _ all
  obtain ⟨h,_,ok⟩ := exists_le_of_sum_le univ_nonempty sum
  exact ⟨h,ok⟩

open TiltedSwap (height selected period limit)
open TiltedPrefix (Block previous)
set_option maxRecDepth 10000
set_option exponentiation.threshold 4096

abbrev Q : ℕ := 17*19*23*29*31*37
abbrev K : ℕ := 293*281*277*269
abbrev base : ℕ := 2^422
abbrev span : ℕ := 2*height-2

/-- All five lifted coordinates exceed the other selected prime sizes. -/
noncomputable def sizes : List ℕ :=
  (selected.reverse.drop 5) ++ [19^2,23^2,29^2,31^2,37^2]

noncomputable def dropBound (j : ℕ) := (sizes.take j).prod

/-- A prime congruent to one modulo four keeps the old first-digit
translation. Only the center above zero loses r−1 possible lifts. -/
noncomputable def poly (X : ℕ) : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | r :: rs =>
    let (o,a) := poly X rs
    let fine := Q%r == 0
    let n := if fine then r*r else r
    let pivot := if fine then r*(r-1)/2+1 else (r+1)/2
    let good := if fine then
        if r%4 == 3 then r*((3*r+3)/4)-2*(r-1) else r*((3*r+1)/4)-(r-1)
      else r-(r+1)/4
    let A := good+(n-good)*X
    (A*o, if r%4 == 3 then pivot*o+(n-pivot)*X*a else A*a)

noncomputable def cumulative (j : ℕ) :=
  16*((poly base selected).2 % (base^(j+1)) % (base-1))

abbrev GroupPlan := ℕ × ℕ × ℕ

/-- Last score, number of blocks and width in units of M. -/
noncomputable def plan : List GroupPlan :=
  -- BEGIN GROUPS
  [(3, 1, 2250866),
   (4, 2, 1124338),
   (5, 14, 160613),
   (6, 96, 23423),
   (7, 577, 3897),
   (8, 3465, 649),
   (9, 19219, 117),
   (10, 112428, 20),
   (11, 749520, 3),
   (56, 2248559, 1)]
  -- END GROUPS

noncomputable def valid (c₀ w₀ : ℕ) : List GroupPlan → List Block → Bool
  | [], [] => true
  | (j,c,w)::rest, (k,_,_,_)::tails =>
    let B := dropBound j
    decide (j = k ∧ c₀ < c ∧ w < w₀ ∧ 0 < B ∧
      span*B+period*Q*(if c=1 then 1 else c+1) ≤ period*w*c*B ∧ period*w*c < limit)
       && valid c w rest tails
  | _, _ => false

noncomputable def numerator (prior : ℕ) : List GroupPlan → ℕ
  | [] => 0
  | (j,_,w)::rest => (cumulative j-prior)*w + numerator (cumulative j) rest

noncomputable def giants (prior : ℕ) : List GroupPlan → List Block → ℕ
  | (_,c,_)::rest, (_,_,G,_)::tails =>
    G*(c-prior)*2^360 + giants c rest tails
  | _, _ => 0

noncomputable abbrev prefixes := cumulative 56 / K
noncomputable abbrev babies := (numerator 0 plan+Q-1)/Q+prefixes
noncomputable abbrev total := babies+giants 0 plan TiltedPhases.plan

/-- Count by the first digit. A unit digit pays for all r lifts.
A center uncovered by either unit branch has just one lift. -/
noncomputable def localCount (r : ℕ) : ℕ × ℕ :=
  let digits := List.range r
  let sq := digits.map (fun x => x*x%r)
  let a := fun x => x != 0 && sq.contains x
  let f := fun x => if a x then r else if x == 0 then 1 else 0
  let both := fun x =>
    let z := if r%4 == 3 then (x+1)%r else (x+r-1)%r
    if a x || !sq.contains z then r else if x == 0 || z == 0 then 1 else 0
  ((digits.map f).sum,(digits.map both).sum)

theorem local_sizes :
    localCount 29 = (407,610) ∧ localCount 31 = (466,684) ∧
    localCount 37 = (667,1000) := by
  decide +kernel

theorem shape :
    selected.reverse.take 5 = [19,23,29,31,37] ∧
    sizes.Pairwise (· ≤ ·) ∧ sizes.prod*17 = period*Q ∧
    K ∣ period ∧ Nat.Coprime K (period*Q/K) ∧
    [293,281,277,269].all (fun r => selected.contains r && (r%4==1)) = true ∧
    period*Q < base-1 ∧ cumulative 56*17 = 16*period*Q ∧
    K ∣ cumulative 56 ∧ prefixes < 2^388 := by
  decide +kernel

theorem price :
    valid 0 limit plan TiltedPhases.plan = true ∧
    total = 17105778213865140761546548737553920755290880609084969695610423938413768934664891307729581229327078609415108080324941246965 ∧
    10000*total < 9609*TiltedLifted.total ∧ 165*total < 10*previous := by
  decide +kernel

theorem example_row :
    49660561*54378113 = 2700447597701393 ∧
    110*(49660561+54378113) = 11444254140 ∧
    11444254140 = -((-14688602940:ℤ)+24*385^2*912) ∧
    110%11 = 0 ∧ 110%5 = 0 ∧ 110%7 ≠ 0 ∧
    7^2*17 = 833 ∧ (4*385/833)*833 = 833 ∧ 912 = 833+79 := by
  decide +kernel

end PrimeFactors.TiltedFractional
