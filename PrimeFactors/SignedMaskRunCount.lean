import PrimeFactors.SignedMaskEncoding

/-! Count ternary words on fixed binary positions, with no adjacent nonzero
digits. Each forced zero separates the two adjacent runs, so the exact count
is the product of their individual counts. -/
namespace PrimeFactors.SignedMaskRunCount

open Finset SignedBinaryWeight SignedMaskEncoding
set_option exponentiation.threshold 4096

def Separated {P : Finset ℕ} (f : ↥P → Fin 3) : Prop :=
  ∀ i j : ↥P, j.val=i.val+1 → f i=0 ∨ f j=0

private theorem apart_members {xs : List Digit} (order : xs.Pairwise (fun a b => a.1+2≤b.1))
    {x y : Digit} (hx : x∈xs) (hy : y∈xs) : y.1≠x.1+1 := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp hx with ex|inx
    · subst x
      rcases List.mem_cons.mp hy with ey|iny
      · subst y; omega
      · have := first y iny; omega
    · rcases List.mem_cons.mp hy with ey|iny
      · subst y; have := first x inx; omega
      · exact ih tail inx iny

theorem code_separated (keep : ℕ→Bool) (n : ℕ) : Separated (code keep n).2 := by
  intro i j next
  by_contra! h
  obtain ⟨x,hx,xe⟩ := code_nonzero keep n i h.1
  obtain ⟨y,hy,ye⟩ := code_nonzero keep n j h.2
  exact apart_members (target_spec n).2.2.1 hx hy (by omega)

private def step (c : ℕ×ℕ) : ℕ×ℕ := (c.1+2*c.2,c.1)

private def block : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | n+1 => step (block n)

/-- Exact number of nonadjacent signed words on an uninterrupted run. -/
def run (n : ℕ) : ℕ := (block n).1

@[simp] theorem run_zero : run 0=1 := rfl
@[simp] theorem run_one : run 1=3 := rfl
theorem run_rec (n : ℕ) : run (n+2)=run (n+1)+2*run n := rfl

private noncomputable def addDigit (d : Fin 3) (S : Finset (List (Fin 3))) :=
  S.image (List.cons d)

private noncomputable def wordSets (P : Finset ℕ) : ℕ→Finset (List (Fin 3)) × Finset (List (Fin 3))
  | 0 => ({[]},{[]})
  | n+1 =>
    let (a,b) := wordSets P n
    let zero := addDigit 0 a
    (if n∈P then zero ∪ addDigit 1 b ∪ addDigit 2 b else zero, zero)

/-- Counts of all valid words and of words ending in zero (including the empty word). -/
def counts (P : Finset ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,1)
  | n+1 =>
    let c := counts P n
    if n∈P then step c else (c.1,c.1)

private theorem add_card (d : Fin 3) (s : Finset (List (Fin 3))) :
    (addDigit d s).card=s.card :=
  card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)

private theorem add_disjoint {i j : Fin 3} (ne : i≠j) (s t : Finset (List (Fin 3))) :
    Disjoint (addDigit i s) (addDigit j t) := by
  apply Finset.disjoint_left.mpr
  intro z hz h'z
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  obtain ⟨y,_,eq⟩ := mem_image.mp h'z
  exact ne (List.cons.inj eq.symm).1

private theorem counts_spec (P : Finset ℕ) (n : ℕ) :
    (wordSets P n).1.card=(counts P n).1 ∧ (wordSets P n).2.card=(counts P n).2 := by
  induction n with
  | zero => simp [wordSets,counts]
  | succ n ih =>
    by_cases h : n∈P
    · simp only [wordSets,counts,h,if_true,step,card_union_of_disjoint
        (disjoint_union_left.mpr ⟨add_disjoint (by decide : (0:Fin 3)≠2) _ _,
          add_disjoint (by decide : (1:Fin 3)≠2) _ _⟩),
        card_union_of_disjoint (add_disjoint (by decide : (0:Fin 3)≠1) _ _),add_card,ih.1,ih.2]
      exact ⟨by ring,trivial⟩
    · simp [wordSets,counts,h,add_card,ih.1]

private noncomputable def digitAt {P : Finset ℕ} (f : ↥P→Fin 3) (i : ℕ) : Fin 3 :=
  if h : i∈P then f ⟨i,h⟩ else 0

private noncomputable def record {P : Finset ℕ} (f : ↥P→Fin 3) : ℕ→List (Fin 3)
  | 0 => []
  | n+1 => digitAt f n :: record f n

private theorem next_zero {P : Finset ℕ} {f : ↥P→Fin 3} (ok : Separated f) (n : ℕ) :
    digitAt f n=0 ∨ digitAt f (n+1)=0 := by
  by_cases a : n∈P
  · by_cases b : n+1∈P
    · simpa [digitAt,a,b] using ok ⟨n,a⟩ ⟨n+1,b⟩ rfl
    · simp [digitAt,b]
  · simp [digitAt,a]

private theorem record_valid {P : Finset ℕ} {f : ↥P→Fin 3} (ok : Separated f) (n : ℕ) :
    record f n∈(wordSets P n).1 ∧
    ((n=0 ∨ digitAt f (n-1)=0) → record f n∈(wordSets P n).2) := by
  induction n with
  | zero => simp [record,wordSets]
  | succ n ih =>
    have zero := mem_image_of_mem (List.cons (0:Fin 3)) ih.1
    have nonzero (v : Fin 3) (hn : digitAt f n≠0) : v::record f n∈addDigit v (wordSets P n).2 := by
      apply mem_image_of_mem
      apply ih.2
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ((next_zero ok k).resolve_right hn)
    constructor
    · by_cases hin : n∈P
      · simp only [record,wordSets,hin,if_true,mem_union]
        generalize eq : digitAt f n = v
        fin_cases v
        · exact Or.inl (Or.inl zero)
        · exact Or.inl (Or.inr (nonzero 1 (by rw [eq]; decide)))
        · exact Or.inr (nonzero 2 (by rw [eq]; decide))
      · simpa [record,wordSets,hin,digitAt,addDigit] using zero
    · intro h
      have z : digitAt f n=0 := by simpa using h
      simpa only [record,wordSets,z] using zero

private theorem read_at {P : Finset ℕ} (f g : ↥P→Fin 3) {n : ℕ}
    (eq : record f n=record g n) (i : ℕ) (small : i<n) : digitAt f i=digitAt g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨head,tail⟩ := List.cons.inj eq
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ small) with rfl|lt
    · exact head
    · exact ih tail lt

theorem count_le {P : Finset ℕ} {w : ℕ} (inside : P⊆range w)
    (T : Finset (↥P→Fin 3)) (valid : ∀ f∈T, Separated f) : T.card≤(counts P w).1 := by
  have inj : Function.Injective (fun f : ↥P→Fin 3 => record f w) := by
    intro f g eq
    funext i
    simpa [digitAt,i.property] using read_at f g eq i.val (mem_range.mp (inside i.property))
  rw [←card_image_of_injective T inj,←(counts_spec P w).1]
  apply card_le_card
  intro y hy
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
  exact (record_valid (valid f hf) w).1

/-- The current uninterrupted run and all earlier runs. A forced zero closes
the current run, including a possible empty run. -/
private def chunks (P : Finset ℕ) : ℕ→ℕ×List ℕ
  | 0 => (0,[])
  | n+1 =>
    let c := chunks P n
    if n∈P then (c.1+1,c.2) else (0,c.1::c.2)

private def runs (P : Finset ℕ) (w : ℕ) := (chunks P w).1::(chunks P w).2

private theorem product_spec (P : Finset ℕ) (w : ℕ) :
    (counts P w).1=run (chunks P w).1 * (((chunks P w).2).map run).prod ∧
    (counts P w).2=(block (chunks P w).1).2 * (((chunks P w).2).map run).prod := by
  induction w with
  | zero => simp [counts,chunks,block]
  | succ n ih =>
    by_cases h : n∈P
    · simp only [counts,chunks,h,if_true,step,ih.1,ih.2,run,block]
      constructor <;> ring_nf
    · simp [counts,chunks,h,block,ih.1]

private theorem run_data (P : Finset ℕ) (w : ℕ) :
    (chunks P w).1+(chunks P w).2.sum=((range w).filter (·∈P)).card ∧
    (chunks P w).2.length+((range w).filter (·∈P)).card=w := by
  induction w with
  | zero => simp [chunks]
  | succ n ih =>
    by_cases h : n∈P <;> simp [chunks,h,range_succ,filter_insert] <;> omega

private theorem full_filter {P : Finset ℕ} {w : ℕ} (inside : P⊆range w) :
    (range w).filter (·∈P)=P := by
  ext i
  simp only [mem_filter,and_iff_right_iff_imp]
  exact fun hi => inside hi

private theorem runs_spec {P : Finset ℕ} {w : ℕ} (inside : P⊆range w) :
    (counts P w).1=((runs P w).map run).prod ∧ (runs P w).sum=P.card ∧
    (runs P w).length=w-P.card+1 := by
  obtain ⟨sz,len⟩ := run_data P w
  rw [full_filter inside] at sz len
  simp only [runs,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons]
  exact ⟨(product_spec _ _).1,sz,by omega⟩

private theorem run_bound (m : ℕ) : 2*run m≤3*2^m := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ => rw [run_rec]; simp only [pow_succ] at h₁ ⊢; omega

private theorem product_bound (ls : List ℕ) :
    (ls.map run).prod*2^ls.length≤2^ls.sum*3^ls.length := by
  induction ls with
  | nil => simp
  | cons m ls ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,pow_succ,pow_add]
    calc
      _ = (2*run m)*((ls.map run).prod*2^ls.length) := by ring
      _ ≤ (3*2^m)*(2^ls.sum*3^ls.length) := Nat.mul_le_mul (run_bound m) ih
      _ = _ := by ring

/-- Cleared-denominator bound for every fixed pattern of allowed sites.
There are at most w-|P|+1 runs. -/
theorem general {P : Finset ℕ} {w : ℕ} (inside : P⊆range w)
    (T : Finset (↥P→Fin 3)) (valid : ∀ f∈T, Separated f) :
    T.card*2^(w-P.card+1)≤2^P.card*3^(w-P.card+1) := by
  obtain ⟨num,total,len⟩ := runs_spec inside
  have cmp := Nat.mul_le_mul_right (2^(w-P.card+1)) (count_le inside T valid)
  rw [num] at cmp
  exact cmp.trans (by simpa only [total,len] using product_bound (runs P w))

private theorem counts_mono {P Q : Finset ℕ} (sub : P⊆Q) (w : ℕ) :
    (counts P w).1≤(counts Q w).1 ∧ (counts P w).2≤(counts Q w).2 := by
  induction w with
  | zero => simp [counts]
  | succ w ih =>
    by_cases p : w∈P
    · simp only [counts,p,sub p,if_true,step]
      exact ⟨by omega,ih.1⟩
    · by_cases q : w∈Q <;> simp [counts,p,q,step] <;> omega

private theorem direct_bound {P : Finset ℕ} {w : ℕ} (inside : P⊆range w) :
    (counts P w).1*2^(w-P.card+1)≤2^P.card*3^(w-P.card+1) := by
  obtain ⟨num,total,len⟩ := runs_spec inside
  simpa only [num,total,len] using product_bound (runs P w)

theorem padded_bound {P : Finset ℕ} (inside : P⊆range 1024) {L : ℕ} (low : P.card≤L)
    (hi : L≤1024) (T : Finset (↥P→Fin 3)) (valid : ∀ f∈T, Separated f) :
    T.card*2^(1024-L+1)≤2^L*3^(1024-L+1) := by
  obtain ⟨Q,sub,qu,sz⟩ := exists_subsuperset_card_eq inside low (by simpa using hi)
  have size := direct_bound qu
  rw [sz] at size
  exact (Nat.mul_le_mul_right _ ((count_le inside T valid).trans (counts_mono sub 1024).1)).trans size

theorem bounded_682 {P : Finset ℕ} (inside : P⊆range 1024) (few : P.card≤682)
    (T : Finset (↥P→Fin 3)) (valid : ∀ f∈T, Separated f) : T.card<2^883 := by
  obtain ⟨Q,sub,qu,sz⟩ := exists_subsuperset_card_eq inside few (by simp)
  have size := direct_bound qu
  rw [sz] at size
  have comp := (count_le inside T valid).trans (counts_mono sub 1024).1
  omega

private theorem run_step_bound (m : ℕ) : run (m+1)≤3*run m := by
  have inv (n : ℕ) : (block n).2≤(block n).1 := by
    cases n with
    | zero => decide
    | succ i => change (block i).1≤(block i).1+2*(block i).2; omega
  change (block m).1+2*(block m).2≤3*(block m).1
  have := inv m
  omega

private theorem run_advance (n t : ℕ) : run (n+t)≤3^t*run n := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ ≤ 3*run (n+t) := run_step_bound _
      _ ≤ 3*(3^t*run n) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

/-- Two nonempty runs can be replaced by one singleton and one longer run
without decreasing the count. -/
theorem splice (m n : ℕ) : run (m+1)*run (n+1)≤3*run (m+n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.mul_comm]
  | one =>
    change run (m+1)*5≤3*run (m+2)
    rw [run_rec]
    have := run_step_bound m
    omega
  | more n h₀ h₁ =>
    rw [show n+2+1=(n+1)+2 by omega,run_rec (n+1),show m+(n+2)+1=(m+n+1)+2 by omega,run_rec (m+n+1)]
    rw [show m+(n+1)+1=(m+n+1)+1 by omega] at h₁
    nlinarith only [h₀,h₁]

private theorem join_all (k : ℕ) (ls : List ℕ) (positive : ∀ n∈ls, 0<n) :
    run (k+1)*(ls.map run).prod≤3^ls.length*run (k+1+ls.sum-ls.length) := by
  induction ls generalizing k with
  | nil => simp
  | cons n rest ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (positive n List.mem_cons_self).ne'
    have join := splice k j
    have tail := ih (k+j) (fun v hv => positive _ (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons,pow_succ]
    rw [show k+1+(j+1+rest.sum)-(rest.length+1)=k+j+1+rest.sum-rest.length by omega]
    calc
      _ = (run (k+1)*run (j+1))*(rest.map run).prod := by ring
      _ ≤ (3*run (k+j+1))*(rest.map run).prod := Nat.mul_le_mul_right _ join
      _ = 3*(run (k+j+1)*(rest.map run).prod) := by ring
      _ ≤ 3*(3^rest.length*run (k+j+1+rest.sum-rest.length)) := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

private theorem positive_parts (ls : List ℕ) :
    ((ls.filter (fun n => decide (0<n))).map run).prod=(ls.map run).prod ∧
    (ls.filter (fun n => decide (0<n))).sum=ls.sum := by
  induction ls with
  | nil => simp
  | cons n ls ih =>
    cases n with
    | zero => simp [ih]
    | succ n => simp [ih]

/-- At least as many retained as forced positions: the sharp worst-case
upper count is one independent sign-or-zero choice for each forced site
and one run accommodating all remaining retained sites. -/
theorem concentrated {P : Finset ℕ} {w : ℕ} (inside : P⊆range w)
    (many : w-P.card≤P.card) : (counts P w).1≤3^(w-P.card)*run (P.card-(w-P.card)) := by
  let ls := runs P w
  let pos := ls.filter (fun n => decide (0<n))
  let holes := w-P.card
  obtain ⟨num,total,len⟩ := runs_spec inside
  have mass : pos.sum=P.card := (positive_parts ls).2.trans total
  have parts : (pos.map run).prod=(counts P w).1 := (positive_parts ls).1.trans num.symm
  have length : pos.length≤holes+1 := (List.length_filter_le _ _).trans_eq len
  have join := join_all 0 pos (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
  change holes≤P.card at many
  simp only [zero_add,run_one,mass,parts] at join
  have arg : 1+P.card-pos.length=(P.card-holes)+(holes+1-pos.length) := by omega
  rw [arg] at join
  have adv := run_advance (P.card-holes) (holes+1-pos.length)
  have cap := join.trans (Nat.mul_le_mul_left (3^pos.length) adv)
  rw [←Nat.mul_assoc,←pow_add,show pos.length+(holes+1-pos.length)=holes+1 by omega,pow_succ] at cap
  change (counts P w).1≤3^holes*run (P.card-holes)
  nlinarith only [cap]

private theorem long_run (m : ℕ) : 8*run (m+2)≤11*2^(m+2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [show n+2+2=(n+2)+2 by omega,run_rec (n+2)]
    rw [show n+1+2=(n+2)+1 by omega,pow_succ (2:ℕ) (n+2)] at h₁
    rw [pow_succ (2:ℕ) (n+2+1),pow_succ (2:ℕ) (n+2)]
    omega

private theorem numeric {x y : ℕ} (bound : x≤3^341*y) (top : 8*y≤11*2^342) :
    x<2^883 := by omega

theorem bounded_683 {P : Finset ℕ} (inside : P⊆range 1024) (few : P.card≤683)
    (T : Finset (↥P→Fin 3)) (valid : ∀ f∈T, Separated f) : T.card<2^883 := by
  obtain ⟨Q,sub,qu,sz⟩ := exists_subsuperset_card_eq inside few (by simp)
  have size := concentrated qu (by rw [sz]; decide)
  rw [sz] at size
  have comp := (count_le inside T valid).trans ((counts_mono sub 1024).1.trans size)
  have top := long_run 340
  rw [show 340+2=342 by decide] at top
  rw [show 1024-683=341 by decide,show 683-341=342 by decide] at comp
  exact numeric comp top

/-- The finite set generated by the two-state recurrence. Digits appear from
the highest position downwards. This set concerns abstract signed words;
a further arithmetic promise can restrict which of them occur. -/
noncomputable def words (P : Finset ℕ) (w : ℕ) := (wordSets P w).1

theorem words_card (P : Finset ℕ) (w : ℕ) : (words P w).card=(counts P w).1 :=
  (counts_spec P w).1

/-- Singleton runs alternating with forced zeros, then a final long run. -/
noncomputable def extremal (h m : ℕ) : Finset ℕ :=
  (range (2*h+m)).filter (fun j : ℕ => j % 2 = 0 ∨ 2 * h ≤ j)

private noncomputable def active (P : Finset ℕ) (w : ℕ) := ((range w).filter (·∈P)).card

private theorem active_succ (P : Finset ℕ) (w : ℕ) :
    active P (w+1)=active P w+(if w∈P then 1 else 0) := by
  by_cases h : w∈P <;> simp [active,range_succ,filter_insert,h]

private theorem alternating_start {P : Finset ℕ} (h : ℕ)
    (pairs : ∀ i<h, 2*i∈P ∧ 2*i+1∉P) :
    counts P (2*h)=(3^h,3^h) ∧ active P (2*h)=h := by
  induction h with
  | zero => simp [counts,active]
  | succ h ih =>
    obtain ⟨prior,mass⟩ := ih (fun i hi => pairs i (by omega))
    obtain ⟨inside,outside⟩ := pairs h (by omega)
    rw [show 2*(h+1)=(2*h+1)+1 by ring,active_succ,active_succ,mass]
    simp only [counts,inside,outside,if_true,if_false,prior,step,pow_succ]
    constructor
    · apply Prod.ext <;> dsimp only <;> ring
    · trivial

private theorem final_run {P : Finset ℕ} {a c : ℕ} (start : counts P a=(c,c)) (m : ℕ)
    (all : ∀ i<m, a+i∈P) :
    counts P (a+m)=(c*(block m).1,c*(block m).2) ∧ active P (a+m)=active P a+m := by
  induction m with
  | zero => simp [start,block]
  | succ m ih =>
    obtain ⟨prior,mass⟩ := ih (fun i hi => all i (by omega))
    rw [Nat.add_succ,active_succ,mass]
    simp only [counts,all m (by omega),if_true,prior,block,step]
    constructor
    · apply Prod.ext <;> dsimp only; ring
    · omega

/-- The concentrated bound is attained for every pair of nonnegative
parameters: exactly h+m positions are retained among 2h+m positions. -/
theorem extremal_spec (h m : ℕ) :
    (extremal h m).card=h+m ∧ (words (extremal h m) (2*h+m)).card=3^h*run m := by
  let P := extremal h m
  have pairs (i : ℕ) (hi : i<h) : 2*i∈P ∧ 2*i+1∉P := by
    simp [P,extremal]; omega
  have all (i : ℕ) (hi : i<m) : 2*h+i∈P := by simp [P,extremal,hi]
  obtain ⟨base,mass⟩ := alternating_start h pairs
  obtain ⟨final,used⟩ := final_run base m all
  rw [mass] at used
  have inside : P⊆range (2*h+m) := filter_subset _ _
  rw [active,full_filter inside] at used
  exact ⟨used,(words_card P _).trans (congrArg Prod.fst final)⟩

private theorem run_lower (m : ℕ) : 2^m≤run m := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h₀ h₁ => rw [run_rec]; simp only [pow_succ] at h₁ ⊢; omega

/-- The optimum has exactly 883 binary digits. -/
theorem sharp_control :
    (extremal 341 342).card=683 ∧ (words (extremal 341 342) 1024).card=3^341*run 342 ∧
    2^882≤3^341*run 342 ∧ 3^341*run 342<2^883 := by
  obtain ⟨mass,count⟩ := extremal_spec 341 342
  have lower := run_lower 342
  have upper := long_run 340
  rw [show 340+2=342 by decide] at upper
  have realBounds (y : ℕ) (lo : 2^342≤y) (hi : 8*y≤11*2^342) :
      2^882≤3^341*y ∧ 3^341*y<2^883 := ⟨by omega,numeric le_rfl hi⟩
  exact ⟨mass,count,realBounds _ lower upper⟩

/-- At width eight, three separated runs of length two lose assignments
compared with the two singletons and four-site final run. -/
theorem small_control :
    (counts {0,2,4,5,6,7} 8).1=189 ∧ (counts {0,1,3,4,6,7} 8).1=125 := by decide

end PrimeFactors.SignedMaskRunCount
