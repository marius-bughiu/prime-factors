import PrimeFactors.JacobiEighthParity

/-! Coefficients remaining in the literal sum of weighted Jacobi prefixes after
cancelling equal indexed terms in characteristic two. -/
namespace PrimeFactors.PlusGridMaskTermCost

open Finset
abbrev Bit := ZMod 2

/-- Endpoint after rounding the numerator down at denominator 32K. -/
def edge (N K b : ℕ) := b*N/(32*K)
private def u (i : ℕ) := 8*i+1
private def v (i : ℕ) := 8*i+7
private def mirror (K b : ℕ) := 16*K-b

private noncomputable def block (K : ℕ) (w f : ℕ → Bit) (i : ℕ) : Bit :=
  w (u i)*f (u i) + w (v i)*f (v i) +
    (1+w (u i))*f (mirror K (u i)) + (1+w (v i))*f (mirror K (v i))

/-- `w b` is the coefficient of the lower endpoint; its reflected sibling
has coefficient `1+w b`. Each sibling pair therefore supplies one endpoint. -/
noncomputable def weighted (K : ℕ) (w f : ℕ → Bit) : Bit := ∑ i∈range K, block K w f i

noncomputable def coefficient (N K : ℕ) (w : ℕ → Bit) (t : ℕ) : Bit :=
  weighted K w (fun b => if t≤edge N K b then 1 else 0)

noncomputable def support (N K : ℕ) (w : ℕ → Bit) : Finset ℕ :=
  (Ioc 0 (edge N K (16*K))).filter fun t => coefficient N K w t=1

private theorem edge_mono (N K : ℕ) : Monotone (edge N K) :=
  fun _ _ le => Nat.div_le_div_right (Nat.mul_le_mul_right N le)

/-- Literal prefix expansion for any mod-two sequence, including the parity
of a signed Jacobi symbol. This also covers tied rounded endpoints. -/
theorem expansion (N K : ℕ) (w f : ℕ → Bit) :
    weighted K w (fun b => ∑ t∈Ioc 0 (edge N K b), f t) = ∑ t∈support N K w, f t := by
  let T := Ioc 0 (edge N K (16*K))
  let present (t b : ℕ) : Bit := if t ≤ edge N K b then 1 else 0
  have replace {b : ℕ} (cap : b≤16*K) : (∑ t∈Ioc 0 (edge N K b), f t) =
      ∑ t∈T,present t b*f t := by
    have hi := edge_mono N K cap
    have same : T.filter (fun t => t≤edge N K b)=Ioc 0 (edge N K b) := by
      ext t
      simp only [T,mem_filter,mem_Ioc]
      omega
    simp only [present,ite_mul,one_mul,zero_mul,←sum_filter,same]
  calc
    _ = ∑ i∈range K, ∑ t∈T, block K w (present t) i*f t := by
      unfold weighted
      apply sum_congr rfl
      intro i hi
      have cap := mem_range.mp hi
      simp only [block,replace (show u i≤16*K by dsimp [u]; omega),
        replace (show v i≤16*K by dsimp [v]; omega),replace (b:=mirror K (u i)) (Nat.sub_le (16*K) (u i)),
        replace (b:=mirror K (v i)) (Nat.sub_le (16*K) (v i)),mul_sum,sum_add_distrib,add_mul,mul_assoc]
    _ = ∑ t∈T,coefficient N K w t*f t := by rw [sum_comm]; simp only [coefficient,weighted,sum_mul,present]
    _ = _ := by
      change _ = ∑ t∈T.filter (fun t => coefficient N K w t=1), f t
      rw [sum_filter]
      apply sum_congr rfl
      intro t _
      generalize coefficient N K w t = e
      fin_cases e <;> simp

/-- The two numerator intervals in one block, each open on its left. -/
def low (K k : ℕ) (upper : Bool) := if upper then mirror K (v k) else u k
def high (K k : ℕ) (upper : Bool) := if upper then mirror K (u k) else v k
noncomputable def interval (N K k : ℕ) (upper : Bool) :=
  Ioc (edge N K (low K k upper)) (edge N K (high K k upper))

private theorem row_value {N K k i t : ℕ} (w : ℕ → Bit) (ki : k<K) (ii : i<K) (side : Bool)
    (inside : t∈interval N K k side) :
    block K w (fun b => if t≤edge N K b then 1 else 0) i =
      if i<k then w (u i)+w (v i) else if i=k then w (u i) + (if side then 1 else 0) else 0 := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp inside
  have off {j : ℕ} (h : j≤low K k side) : (if t≤edge N K j then (1:Bit) else 0)=0 :=
    if_neg (not_le.mpr ((edge_mono N K h).trans_lt lo))
  have on {j : ℕ} (h : high K k side≤j) : (if t≤edge N K j then (1:Bit) else 0)=1 :=
    if_pos (hi.trans (edge_mono N K h))
  cases side <;> rcases lt_trichotomy i k with lt|rfl|gt <;>
    simp only [low,high,Bool.false_eq_true,if_false,if_true] at off on ⊢ <;>
    simp (disch := (dsimp [u,v,mirror]; omega)) only [block,on,off,if_pos,if_neg,
      mul_zero,mul_one,zero_add,add_zero] <;>
    ring_nf <;> try simp [show (2:Bit)=0 by decide]
  all_goals split_ifs <;> first | rfl | omega

/-- Common coefficient on the lower interval of block k. -/
noncomputable def lowerCoefficient (K k : ℕ) (w : ℕ → Bit) : Bit :=
  ∑ i∈range K, if i<k then w (u i)+w (v i) else if i=k then w (u i) else 0

/-- Coefficients are constant on each of the two intervals and opposite
between them. Rounding may make an interval empty. -/
theorem interval_coefficient {N K k t : ℕ} (w : ℕ → Bit) (hk : k<K) (side : Bool)
    (inside : t∈interval N K k side) : coefficient N K w t = lowerCoefficient K k w + (if side then 1 else 0) := by
  have correction (i : ℕ) : (if i<k then w (u i)+w (v i) else if i=k then w (u i) + (if side then 1 else 0) else 0) =
      (if i<k then w (u i)+w (v i) else if i=k then w (u i) else 0) +
        (if k=i then (if side then 1 else 0) else 0) := by
    split_ifs <;> first | rfl | omega | simp_all
  unfold coefficient weighted lowerCoefficient
  rw [sum_congr rfl (fun i hi => (row_value w hk (mem_range.mp hi) side inside).trans (correction i)),sum_add_distrib]
  simp [hk]

private theorem width {K k : ℕ} (hk : k<K) (side : Bool) : high K k side = low K k side+6 := by
  cases side <;> simp [high,low,u,v,mirror]; omega

private theorem interval_size {N K k : ℕ} (hk : k<K) (side : Bool) : 6*N/(32*K) ≤ (interval N K k side).card := by
  have pos : 0<32*K := by omega
  rw [interval,Nat.card_Ioc,width hk side]
  unfold edge
  rw [Nat.add_mul,Nat.add_div pos]
  omega

private theorem disjoint_blocks {N K i j : ℕ} (hi : i<K) (hj : j<K) (ne : i≠j) (s t : Bool) :
    Disjoint (interval N K i s) (interval N K j t) := by
  have sep : high K i s≤low K j t ∨ high K j t≤low K i s := by
    cases s <;> cases t <;> simp only [high,low,u,v,mirror,Bool.false_eq_true,if_false,if_true] <;> omega
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a,b⟩ := mem_Ioc.mp hx
  obtain ⟨c,d⟩ := mem_Ioc.mp hy
  rcases sep with h|h
  · exact (not_lt.mpr (b.trans (edge_mono N K h))) c
  · exact (not_lt.mpr (d.trans (edge_mono N K h))) a

/-- Sum of the shorter of the two candidate lengths in each block. -/
noncomputable def minimum (N K : ℕ) := ∑ k∈range K,
  min (interval N K k false).card (interval N K k true).card

/-- Every admissible coefficient vector contains a full interval per block. -/
theorem minimum_le (N K : ℕ) (w : ℕ → Bit) : minimum N K ≤ (support N K w).card := by
  let choose (k : ℕ) := decide (lowerCoefficient K k w ≠ 1)
  let keep (k : ℕ) := interval N K k (choose k)
  have inside (k : ℕ) (hk : k<K) : keep k⊆support N K w := by
    intro t ht
    have val := interval_coefficient w hk (choose k) ht
    have top : high K k (choose k) ≤ 16*K := by
      cases choose k <;> simp [high,v,mirror]; omega
    have floor := mem_Ioc.mp ht
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, floor.2.trans (edge_mono N K top)⟩,?_⟩
    rw [val]
    generalize h : lowerCoefficient K k w=e
    simp only [choose,h]
    fin_cases e <;> decide
  have joined : ((range K).biUnion keep).card = ∑ k∈range K,(keep k).card := by
    apply card_biUnion
    intro i hi j hj ne
    exact disjoint_blocks (mem_range.mp hi) (mem_range.mp hj) ne _ _
  have cover : (range K).biUnion keep ⊆ support N K w :=
    biUnion_subset.mpr fun k hk => inside k (mem_range.mp hk)
  calc
    _ ≤ ∑ k∈range K,(keep k).card := by
      apply sum_le_sum
      intro k _
      dsimp only [keep]
      cases choose k
      · exact min_le_left _ _
      · exact min_le_right _ _
    _ ≤ _ := joined ▸ card_le_card cover

/-- Uniform bound independent of the floor remainders and the input sequence. -/
theorem direct_support (N K : ℕ) (w : ℕ → Bit) : K*(6*N/(32*K)) ≤ (support N K w).card := by
  calc
    _ = ∑ _k∈range K, 6*N/(32*K) := by simp
    _ ≤ minimum N K := sum_le_sum (fun k hk => le_min (interval_size (mem_range.mp hk) false)
      (interval_size (mem_range.mp hk) true))
    _ ≤ _ := minimum_le N K w

/-- Apply the coefficient identity to the actual signed Jacobi sums. -/
theorem jacobi_expansion (N K : ℕ) (w : ℕ → Bit) :
    weighted K w (fun b => (JacobiEighthParity.characterSum N (edge N K b):Bit)) =
      ∑ t∈support N K w, (jacobiSym t N : Bit) := by
  simpa only [JacobiEighthParity.characterSum,Int.cast_sum] using
    expansion N K w (fun t => (jacobiSym t N : Bit))

/-- The only loss in the count relative to 3N/16 is less than K sites. -/
theorem rounding_loss (N : ℕ) {K : ℕ} (positive : 0<K) (w : ℕ → Bit) :
    3*N < 16*((support N K w).card+K) := by
  have count := direct_support N K w
  have rem := Nat.mod_lt (6*N) (show 0<32*K by omega)
  have eq := Nat.mod_add_div (6*N) (32*K)
  nlinarith only [count,rem,eq]

/-- A mask selecting both endpoints on the chosen side of each block. -/
noncomputable def pairedMask (side : ℕ → Bool) (b : ℕ) : Bit := if side (b/8) then 0 else 1

private theorem gap {a b t : ℕ} (ord : a≤b) :
    (if t≤a then (1:Bit) else 0)+(if t≤b then 1 else 0) = if t∈Ioc a b then 1 else 0 := by
  simp only [mem_Ioc]
  split_ifs <;> first | decide | omega

private theorem paired_row {N K k t : ℕ} (side : ℕ → Bool) :
    block K (pairedMask side) (fun b => if t≤edge N K b then 1 else 0) k =
      if t∈interval N K k (side k) then 1 else 0 := by
  have a : u k/8=k := by dsimp [u]; omega
  have b : v k/8=k := by dsimp [v]; omega
  have ord : u k≤v k := by dsimp [u,v]; omega
  have rev : mirror K (v k) ≤ mirror K (u k) := Nat.sub_le_sub_left ord _
  cases h : side k
  · simpa [interval,low,high,block,pairedMask,a,b,h,show (1:Bit)+1=0 by decide] using
      (gap (t:=t) (edge_mono N K ord))
  · simpa [interval,low,high,block,pairedMask,a,b,h,add_comm,show (1:Bit)+1=0 by decide] using
      (gap (t:=t) (edge_mono N K rev))

/-- Any choice of one of the two intervals in each block is exactly attainable
by a sibling mask, including all positions outside the chosen intervals. -/
theorem paired_support (N K : ℕ) (side : ℕ → Bool) :
    support N K (pairedMask side) = (range K).biUnion (fun k => interval N K k (side k)) := by
  classical
  ext t
  constructor
  · intro ht
    by_contra missing
    have zeros (i : ℕ) (hi : i∈range K) :
        block K (pairedMask side) (fun b => if t≤edge N K b then 1 else 0) i=0 := by
      rw [paired_row side,if_neg (fun h => missing (mem_biUnion.mpr ⟨i,hi,h⟩))]
    have value := (mem_filter.mp ht).2
    change (∑ i∈range K,block K (pairedMask side) (fun b => if t≤edge N K b then 1 else 0) i)=1 at value
    rw [sum_eq_zero zeros] at value
    exact zero_ne_one value
  · intro ht
    obtain ⟨k,hk,inside⟩ := mem_biUnion.mp ht
    have cap := mem_range.mp hk
    have floor := mem_Ioc.mp inside
    have top : high K k (side k) ≤ 16*K := by cases side k <;> simp [high,v,mirror]; omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,floor.2.trans (edge_mono N K top)⟩,?_⟩
    unfold coefficient weighted
    rw [sum_eq_single_of_mem k hk,paired_row side,if_pos inside]
    intro i hi ne
    rw [paired_row side,if_neg (fun h => disjoint_left.mp
      (disjoint_blocks (mem_range.mp hi) cap ne (side i) (side k)) h inside)]

/-- The minimum over arbitrary sibling choices, with every floor retained. -/
theorem attained (N K : ℕ) : ∃ w : ℕ → Bit, (support N K w).card=minimum N K := by
  let side (k : ℕ) := decide ((interval N K k true).card < (interval N K k false).card)
  refine ⟨pairedMask side,?_⟩
  rw [paired_support,card_biUnion (fun i hi j hj ne => disjoint_blocks (mem_range.mp hi) (mem_range.mp hj) ne (side i) (side j))]
  apply sum_congr rfl
  intro k _
  by_cases h : (interval N K k true).card < (interval N K k false).card
  · simp [side,h,min_eq_right h.le]
  · simp [side,h,min_eq_left (le_of_not_gt h)]

/-- With all lower endpoints selected the support is exactly the lower intervals. -/
theorem all_lower (N K : ℕ) : support N K (fun _ => 1) = (range K).biUnion (fun k => interval N K k false) := by
  exact paired_support N K (fun _ => false)

/-- Equality in the lower bound when N=32Km+1, for the all-lower mask. -/
theorem sharp (m : ℕ) {K : ℕ} (positive : 0<K) :
    (support (32*K*m+1) K (fun _ => 1)).card = K*6*m := by
  let N := 32*K*m+1
  have calc_edge {j : ℕ} (small : j<32*K) : edge N K j=j*m := by
    unfold edge
    rw [show j*N=j+32*K*(j*m) by dsimp only [N]; ring, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt small,zero_add]
  change (support N K _).card=_
  rw [all_lower,card_biUnion (fun i hi j hj ne => disjoint_blocks (mem_range.mp hi) (mem_range.mp hj) ne false false)]
  calc
    _ = ∑ _k∈range K, 6*m := by
      apply sum_congr rfl
      intro k hk
      have h := mem_range.mp hk
      rw [interval,Nat.card_Ioc,calc_edge (show high K k false<32*K by dsimp [high,v]; omega),
        calc_edge (show low K k false<32*K by dsimp [low,u]; omega),width h false,Nat.add_mul]
      omega
    _ = _ := by simp [Nat.mul_assoc]

/-- N=5·13, with either four lower endpoints or two lower and two reflected. -/
theorem control : (support 65 2 (fun _ => 1)).card=12 ∧
    (support 65 2 (fun b => if b=1 ∨ b=9 then 1 else 0)).card=16 := by
  constructor
  · exact sharp 1 (K:=2) (by decide)
  · decide +kernel

end PrimeFactors.PlusGridMaskTermCost
