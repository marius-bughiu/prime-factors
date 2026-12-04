import PrimeFactors.SignedWeightedMaskPopulation

/-! # Signed digit masks after multiplying the public product

A movable split reads the canonical digits of kN below a cutoff and encodes
the remaining upper integer. With the cutoff near 1024+log₂(k), equal upper
integers place the original products in an interval of width less than 2^1025. -/
namespace PrimeFactors.SignedScaledMaskPopulation
open Finset SignedBinaryWeight MixedPrefixSample PrimeGridWindowPopulation
open SignedMaskPopulation (Proper)
open SignedMaskEncoding (selected)
open private PrimeFactors.SignedMaskEncoding.trit PrimeFactors.SignedMaskEncoding.lower_sum
  from PrimeFactors.SignedMaskEncoding
open private PrimeFactors.PrimeGridWindowPopulation.bounds from PrimeFactors.PrimeGridWindowPopulation
open private PrimeFactors.SignedWeightedMaskPopulation.product_odd from PrimeFactors.SignedWeightedMaskPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] products eligible

namespace AtCut
noncomputable def low (h : ℕ) (f : ℕ→Bool) := (range h).filter (fun i => f i=true)
private noncomputable def high (h : ℕ) (xs : List Digit) :=
  (xs.filter fun x => h≤x.1).map (fun x => (x.1-h,x.2))

private theorem split (h : ℕ) (f : ℕ→Bool) (xs : List Digit) :
    value (xs.filter fun x => f x.1) = value (xs.filter fun x => decide (x.1∈low h f)) +
      (2:ℤ)^h*value ((high h xs).filter fun x => f (h+x.1)) := by
  induction xs with
  | nil => simp [value,high]
  | cons x xs ih =>
    by_cases small : x.1<h
    · have ge : ¬h≤x.1 := by omega
      cases eq : f x.1 <;> simp [low,small,ge,eq,List.filter_cons,high,value] at ih ⊢ <;> omega
    · have ge : h≤x.1 := by omega
      have idx : h+(x.1-h)=x.1 := by omega
      have bit : (2:ℤ)^h*term (x.1-h,x.2)=term x := by
        unfold term; rw [mul_left_comm,←pow_add,idx]
      cases eq : f x.1 <;> simp [low,small,ge,idx,eq,List.filter_cons,high,value,mul_add] at ih ⊢ <;> omega

private theorem error (h n : ℕ) : |(n:ℤ)-(2:ℤ)^h*value (high h (target n))|<2^h := by
  have eq := split h (fun _=>true) (target n)
  simp only [List.filter_true,(target_spec n).1] at eq
  have lowBound : |value ((target n).filter fun x => decide (x.1∈low h (fun _=>true)))|<(2:ℤ)^h := by
    apply SignedFourDigitWindow.abs_value_lt
    · exact ((target_spec n).2.2.1.filter _).imp (by intro a b gap; omega)
    · intro a ha
      simpa [low] using (List.mem_filter.mp ha).2
  rwa [show (n:ℤ)-(2:ℤ)^h*value (high h (target n))=
    value ((target n).filter fun x => decide (x.1∈low h (fun _=>true))) by omega]

noncomputable def upper (h n : ℕ) := (value (high h (target n))).toNat

private theorem high_value (h n : ℕ) : value (high h (target n))=(upper h n:ℤ) := by
  symm
  apply Int.toNat_of_nonneg
  have lo : (0:ℤ)≤n := Int.natCast_nonneg _
  have bound := (abs_lt.mp (error h n)).2
  by_contra! neg
  have bad := mul_le_mul_of_nonneg_left (show value (high h (target n))≤ -1 by omega)
    (by positivity : 0≤(2:ℤ)^h)
  rw [mul_neg_one] at bad
  omega

theorem near (h n : ℕ) : |(n:ℤ)-(2:ℤ)^h*(upper h n:ℤ)|<2^h := high_value h n ▸ error h n

/-- The upper integer needs at most one unit beyond the ordinary quotient. -/
theorem upper_le {h n u : ℕ} (width : n<2^(h+u)) : upper h n≤2^u := by
  have near := (abs_lt.mp (near h n)).1
  have cap : (n:ℤ)<(2:ℤ)^h*2^u := by rw [←pow_add]; exact_mod_cast width
  by_contra! big
  have bigger : (2:ℤ)^u+1≤upper h n := by exact_mod_cast big
  have m := mul_le_mul_of_nonneg_left bigger (by positivity : 0≤(2:ℤ)^h)
  rw [mul_add,mul_one] at m
  omega

abbrev Record (h : ℕ) (f : ℕ→Bool) := ℕ × (↥(low h f) → Fin 3)

noncomputable def record (h : ℕ) (f : ℕ→Bool) (n : ℕ) : Record h f :=
  (upper h n,fun i => PrimeFactors.SignedMaskEncoding.trit (target n) i.val)

/-- At any cutoff the code fixes the full masked sum, even at unbounded
input width. The high part is uniquely normalized from its signed value. -/
theorem reconstruct (h : ℕ) (f : ℕ→Bool) {n m : ℕ} (eq : record h f n=record h f m) :
    selected f n=selected f m := by
  have upperEq : upper h n=upper h m := congrArg Prod.fst eq
  have ordered (z : ℕ) : (high h (target z)).Pairwise (fun a b => a.1+2≤b.1) := by
    apply List.pairwise_map.mpr
    apply ((target_spec z).2.2.1.filter _).imp_of_mem
    intro a b ha hb gap
    have ah : h≤a.1 := of_decide_eq_true (List.mem_filter.mp ha).2
    have bh : h≤b.1 := of_decide_eq_true (List.mem_filter.mp hb).2
    dsimp; omega
  have word (z : ℕ) := SignedDigitResidueRead.target_of_separated _ (ordered z) (high_value h z)
  have he : high h (target n)=high h (target m) := (word n).symm.trans ((congrArg target upperEq).trans (word m))
  unfold SignedMaskEncoding.selected
  rw [split,split h f (target m),he]
  apply congrArg (·+_)
  rw [←PrimeFactors.SignedMaskEncoding.lower_sum _ _ (target_distinct n),
      ←PrimeFactors.SignedMaskEncoding.lower_sum _ _ (target_distinct m)]
  apply sum_congr rfl
  intro i hi
  have te := congrFun (congrArg Prod.snd eq) (⟨i,hi⟩ : ↥(low h f))
  change PrimeFactors.SignedMaskEncoding.trit (target n) i=PrimeFactors.SignedMaskEncoding.trit (target m) i at te
  rw [te]

theorem small_side (h : ℕ) (f : ℕ→Bool) : (low h f).card≤h/2 ∨ (low h (fun i=> !f i)).card≤h/2 := by
  have sum := filter_card_add_filter_neg_card_eq_card (s:=range h) (fun i=>f i=true)
  simp [low] at sum ⊢
  omega

end AtCut
noncomputable def hits (k : ℕ) (f : ℕ→Bool) := products.filter (fun n => Proper n (selected f (k*n)))

private theorem proper_flip (k n : ℕ) (f : ℕ→Bool) :
    Proper n (selected (fun i=> !f i) (k*n)) ↔ Proper n (selected f (k*n)) := by
  let s := selected f (k*n)
  have eq : ((k*n:ℕ):ℤ)-s= -(s-(k:ℤ)*n) := by push_cast; ring
  rw [SignedMaskEncoding.selected_complement]
  change (1<Int.gcd n (((k*n:ℕ):ℤ)-s) ∧ Int.gcd n (((k*n:ℕ):ℤ)-s)<n) ↔ _
  rw [eq,Int.gcd_neg,SignedWeightedMaskPopulation.gcd_shift]
  rfl

private theorem selected_bound {n W : ℕ} (width : n<2^W) (f : ℕ→Bool) :
    |selected f n|<(2:ℤ)^(W+1) := by
  have above := SignedDigitResidueRead.coefficient_height (target_spec n).2.2.1 (w:=W) (by
    rw [(target_spec n).1,abs_of_nonneg (Int.natCast_nonneg n)]
    exact_mod_cast width.le)
  apply SignedFourDigitWindow.abs_value_lt
  · exact ((target_spec n).2.2.1.filter _).imp (by intro a b gap; omega)
  · intro a ha
    exact Nat.lt_succ_of_le (above a (List.mem_filter.mp ha).1)

private theorem close {h k n m : ℕ} (kp : 0<k) (scale : 2^h≤k*2^1024)
    (same : AtCut.upper h (k*n)=AtCut.upper h (k*m)) : n<m+2^1025 := by
  have le := (abs_lt.mp (AtCut.near h (k*n))).2
  have ge := (abs_lt.mp (AtCut.near h (k*m))).1
  rw [same] at le
  push_cast at le ge
  have two : (2:ℤ)^h+(2:ℤ)^h≤(k:ℤ)*2^1025 := by
    have cap : (2:ℤ)^h≤(k:ℤ)*2^1024 := by exact_mod_cast scale
    rw [show (2:ℤ)^1025=2^1024+2^1024 by decide +kernel,mul_add]
    omega
  have less : (k:ℤ)*n<(k:ℤ)*(m+2^1025) := by rw [mul_add]; omega
  exact_mod_cast (lt_of_mul_lt_mul_left less (Int.natCast_pos.mpr kp).le)

/-- The open diameter permits a common integral center since every eligible
product is odd. This retains the four-product limit after division by k. -/
private theorem short_fiber (F : Finset ℕ) (s : ℤ) (small : |s|<(2:ℤ)^3069)
    (present : ∀ n∈F, n∈products ∧ Proper n s) (diam : ∀ n∈F, ∀ m∈F, n<m+2^1025) : F.card≤4 := by
  rcases F.eq_empty_or_nonempty with empty|ne
  · simp [empty]
  let m := F.min' ne
  have hm : m∈F := F.min'_mem ne
  apply SignedWeightedMaskPopulation.wide_fiber F s ((m:ℤ)+2^1024-1) small
  intro n hn
  obtain ⟨prod,proper⟩ := present n hn
  refine ⟨prod,proper,abs_lt.mpr ⟨?_,?_⟩⟩
  · have lower : m≤n := F.min'_le n hn
    omega
  · have up := diam n hn m hm
    obtain ⟨a,ha⟩ := PrimeFactors.SignedWeightedMaskPopulation.product_odd prod
    obtain ⟨b,hb⟩ := PrimeFactors.SignedWeightedMaskPopulation.product_odd (present m hm).1
    omega

private theorem mem_hits {k n : ℕ} {f : ℕ→Bool} : n∈hits k f ↔ n∈products ∧ Proper n (selected f (k*n)) :=
  mem_filter

attribute [local irreducible] hits

private theorem counted {h u k : ℕ} (kp : 0<k) (scale : 2^h≤k*2^1024)
    (width : ∀ n∈products, k*n<2^(h+u)) (bounded : h+u+1≤3069) (f : ℕ→Bool) :
    (hits k f).card≤4*((2^u+1)*3^(AtCut.low h f).card) := by
  let C (n : ℕ) := AtCut.record h f (k*n)
  have total := card_le_mul_card_image_of_maps_to (s:=hits k f)
    (t:=(range (2^u+1)) ×ˢ (univ : Finset (↥(AtCut.low h f) → Fin 3))) (f:=C)
    (by intro n hn; exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (AtCut.upper_le (width n (mem_hits.mp hn).1))),mem_univ _⟩) 4 (by
    intro b _
    let F := (hits k f).filter fun n => C n=b
    rcases F.eq_empty_or_nonempty with empty|⟨m,hm⟩
    · change F.card≤4; simp [empty]
    · have info {n} (hn : n∈F) : n∈products ∧ Proper n (selected f (k*n)) ∧ C n=b := by
        obtain ⟨hit,eq⟩ := mem_filter.mp hn
        exact ⟨(mem_hits.mp hit).1,(mem_hits.mp hit).2,eq⟩
      obtain ⟨prod,_,em⟩ := info hm
      apply short_fiber F (selected f (k*m)) ((selected_bound (width m prod) f).trans_le
        (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) bounded))
      · intro n hn
        obtain ⟨pn,proper,e⟩ := info hn
        exact ⟨pn,(AtCut.reconstruct h f (e.trans em.symm)) ▸ proper⟩
      · intro n hn m hm
        exact close kp scale (congrArg Prod.fst ((info hn).2.2.trans (info hm).2.2.symm)))
  simpa only [card_product,card_range,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using total

/-- A positive public multiplier and a movable power-of-two cutoff. The
storage exponent is at most half the cutoff for either mask orientation. -/
theorem at_cut {h u k : ℕ} (kp : 0<k) (scale : 2^h≤k*2^1024)
    (width : ∀ n∈products, k*n<2^(h+u)) (bounded : h+u+1≤3069) (f : ℕ→Bool) :
    (hits k f).card≤4*((2^u+1)*3^(h/2)) := by
  have go (g : ℕ→Bool) (few : (AtCut.low h g).card≤h/2) :=
    (counted kp scale width bounded g).trans (Nat.mul_le_mul_left 4
      (Nat.mul_le_mul_left (2^u+1) (Nat.pow_le_pow_right (by decide : 0<3) few)))
  rcases AtCut.small_side h f with few|few
  · exact go f few
  · have eq : hits k f=hits k (fun i=> !f i) := by
      ext n; simp only [mem_hits,proper_flip]
    rw [eq]
    exact go _ few

def capacity (e : ℕ) : ℕ := 4*((2^1025+1)*3^((1024+e)/2))

/-- At multiplier k the cutoff follows the dyadic size of k. Thus the
number of possible upper integers stays bounded independently of k. -/
theorem dyadic {k e : ℕ} (lower : 2^e≤k) (upper : k<2^(e+1))
    (small : e≤1018) (f : ℕ→Bool) : (hits k f).card≤capacity e := by
  apply at_cut (h:=1024+e) (u:=1025) (lt_of_lt_of_le (by positivity) lower) _ _ (by omega)
  · rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ lower
  · intro n hn
    have cap := Nat.mul_lt_mul_of_lt_of_le upper (PrimeFactors.PrimeGridWindowPopulation.bounds hn).2.le
      (by positivity : 0<2^2048)
    rw [←pow_add] at cap
    convert cap using 2; omega

/-- Every positive multiplier through a power-of-two limit obeys the same
bound, with the actual smaller cutoff available via `dyadic`. -/
theorem fixed {k b : ℕ} (kp : 0<k) (limit : k≤2^b) (small : b≤1018) (f : ℕ→Bool) :
    (hits k f).card≤capacity b := by
  have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) k
  have low := Nat.pow_log_le_self 2 kp.ne'
  have e : Nat.log 2 k≤b := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (low.trans limit)
  refine (dyadic low upper (e.trans small) f).trans ?_
  unfold capacity
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.add_le_add_left e 1024))))

/-- There are exactly 2^e positive multipliers in the complete e-th
dyadic band. The final multiplier 2^b is charged separately. -/
def below : ℕ→ℕ
  | 0 => 0
  | e+1 => below e+2^e*capacity e

def menuCapacity (b : ℕ) := below b+capacity b

private theorem dyadic_sum (E : ℕ→Finset ℕ) (M b : ℕ)
    (bound : ∀ k e, 2^e≤k → k<2^(e+1) → e≤b → (E k).card≤M*capacity e) :
    ((Icc 1 (2^b)).biUnion E).card≤M*menuCapacity b := by
  have before (j : ℕ) (jb : j≤b) : ((Ico 1 (2^j)).biUnion E).card≤M*below j := by
    induction j with
    | zero => simp [below]
    | succ j ih =>
      have xp : 0<(2:ℕ)^j := by positivity
      have band : Ico 1 (2^(j+1))=Ico 1 (2^j) ∪ Ico (2^j) (2^(j+1)) := by
        ext k; simp only [mem_union,mem_Ico,pow_succ]; omega
      have size := card_biUnion_le_card_mul (Ico (2^j) (2^(j+1))) E (M*capacity j)
        (fun k hk=>bound k j (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 (by omega))
      rw [Nat.card_Ico,pow_succ,show 2^j*2-2^j=2^j by omega] at size
      have distribute (A B : Finset ℕ) : (A∪B).biUnion E=A.biUnion E∪B.biUnion E := by
        ext n
        simp only [mem_union,mem_biUnion,exists_prop,or_and_right,exists_or]
      rw [band,distribute]
      refine (card_union_le ..).trans ((Nat.add_le_add (ih (by omega)) size).trans_eq ?_)
      simp only [below,mul_add]; ring
  have full : Icc 1 (2^b)=insert (2^b) (Ico 1 (2^b)) := by
    have := Nat.two_pow_pos b
    ext k; simp only [mem_Icc,mem_insert,mem_Ico]; omega
  have endCost := bound (2^b) b le_rfl (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)) le_rfl
  rw [full,biUnion_insert]
  refine (card_union_le ..).trans ((Nat.add_le_add endCost (before b le_rfl)).trans_eq ?_)
  rw [menuCapacity,mul_add,add_comm]

/-- Every multiplier can have its own finite menu, and the index and
multiplier can be selected using the entire product. -/
noncomputable def menu {ι : Type*} (K : ℕ) (I : Finset ι) (policy : ℕ→ι→ℕ→Bool) :=
  (Icc 1 K).biUnion fun k => I.biUnion fun i => hits k (policy k i)

theorem menu_count {ι : Type*} (K b : ℕ) (I : Finset ι) (policy : ℕ→ι→ℕ→Bool)
    (limit : K≤2^b) (small : b≤1018) : (menu K I policy).card≤I.card*menuCapacity b := by
  let E (k : ℕ) := I.biUnion fun i => hits k (policy k i)
  have subset : menu K I policy ⊆ (Icc 1 (2^b)).biUnion E := by
    intro n hn
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hn
    exact mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans limit⟩,h⟩
  apply (card_le_card subset).trans (dyadic_sum E I.card b ?_)
  intro k e lo hi eb
  exact card_biUnion_le_card_mul _ _ _ (fun i _ => dyadic lo hi (eb.trans small) (policy k i))

/-- Uniform probability for a predeclared mask at each multiplier, allowing
the successful k to be chosen after inspecting the full product. -/
theorem million (f : ℕ→ℕ→Bool) :
    2^149*((Icc 1 (2^20)).biUnion (fun k => hits k (f k))).card<eligible.card := by
  have cap := menu_count (2^20) 20 ({()}:Finset Unit) (fun k _=>f k) le_rfl (by decide)
  simp only [menu,singleton_biUnion,card_singleton,one_mul] at cap
  have num : 21000000*(2^149*menuCapacity 20)≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans_lt
    (num.trans_lt ChebyshevPrimeSample.eligible_count))

open SignedMaskPopulation (cyclic interval)
open private PrimeFactors.SignedMaskPopulation.parameters PrimeFactors.SignedMaskPopulation.param_mem
  PrimeFactors.SignedMaskPopulation.parameters_size PrimeFactors.SignedMaskPopulation.fromParam
  from PrimeFactors.SignedMaskPopulation

/-- All positive strides and all cyclic intervals at all menu multipliers. -/
noncomputable def cyclicHits (K : ℕ) := products.filter (fun n =>
  ∃ k∈Icc 1 K, ∃ d a b : ℕ, 0<d ∧ a≤d ∧ b≤d ∧ Proper n (selected (cyclic d a b) (k*n)))

private theorem clamp {d a b i t : ℕ} (width : i<t) :
    interval (min d t) (min a t) (min b t) i=interval d a b i := by
  have eq : i%min d t=i%d := by
    rcases le_total d t with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,Nat.mod_eq_of_lt width,Nat.mod_eq_of_lt (width.trans_le h)]
  have small := (Nat.mod_le i d).trans_lt width
  simp only [interval,eq,decide_eq_decide]
  omega

private theorem clamp_read {d a b n W : ℕ} (width : n<2^W) :
    selected (interval (min d (W+1)) (min a (W+1)) (min b (W+1))) n=
    selected (interval d a b) n := by
  have top := SignedDigitResidueRead.coefficient_height (target_spec n).2.2.1 (w:=W) (by
    rw [(target_spec n).1,abs_of_nonneg (Int.natCast_nonneg n)]
    exact_mod_cast width.le)
  unfold SignedMaskEncoding.selected
  congr 1
  apply List.filter_congr
  exact fun z hz => clamp (Nat.lt_succ_of_le (top z hz))

private theorem cyclic_subset (B K : ℕ) (limit : K≤2^B) :
    cyclicHits K⊆menu K (PrimeFactors.SignedMaskPopulation.parameters (2048+B+1))
      (fun _=>PrimeFactors.SignedMaskPopulation.fromParam) := by
  intro n hn
  rw [cyclicHits,mem_filter] at hn
  obtain ⟨prod,k,hk,d,a,b,_,ad,bd,hit⟩ := hn
  rw [menu,mem_biUnion]
  refine ⟨k,hk,?_⟩
  have w : k*n<2^(2048+B) := by
    rw [Nat.add_comm,pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt ((mem_Icc.mp hk).2.trans limit)
      (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2 (by positivity)
  let t := 2048+B+1
  have included {u v : ℕ} (sorted : u≤v) (upper : v≤d)
      (proper : Proper n (selected (interval d u v) (k*n))) :
      n∈(PrimeFactors.SignedMaskPopulation.parameters t).biUnion
        (fun z=>hits k (PrimeFactors.SignedMaskPopulation.fromParam z)) := by
    let entry : SignedMaskPopulation.Param := (min u t,min v t,min d t)
    have ok := (PrimeFactors.SignedMaskPopulation.param_mem (t:=t) (u:=entry)).mpr
      ⟨min_le_min_right _ sorted,min_le_min_right _ upper,min_le_right ..⟩
    refine mem_biUnion.mpr ⟨entry,ok,mem_hits.mpr ⟨prod,?_⟩⟩
    change Proper n (selected (interval (min d t) (min u t) (min v t)) (k*n))
    rwa [clamp_read w]
  by_cases ab : a≤b
  · have eq : cyclic d a b=interval d a b := funext fun _ => if_pos ab
    exact included ab bd (eq ▸ hit)
  · have eq : cyclic d a b=fun i=> !interval d b a i := funext fun _ => if_neg ab
    exact included (Nat.le_of_not_ge ab) ad ((proper_flip _ _ _).mp (eq ▸ hit))

/-- The factor, multiplier, period, start and end may all differ from
product to product. The term counting parameters includes periods above the
entire occupied range via the ordinary interval or its complement. -/
theorem cyclic_count (B K : ℕ) (limit : K≤2^B) (small : B≤1018) :
    (cyclicHits K).card≤(2048+B+4).choose 3*menuCapacity B := by
  have cap := (card_le_card (cyclic_subset B K limit)).trans (menu_count _ _ _ _ limit small)
  exact cap.trans (Nat.mul_le_mul_right _ (PrimeFactors.SignedMaskPopulation.parameters_size _))

theorem million_cyclic : 2^118*(cyclicHits (2^20)).card<eligible.card := by
  have num : 21000000*(2^118*((2048+20+4).choose 3*menuCapacity 20))≤2^2046 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (cyclic_count 20 (2^20) le_rfl (by decide)))).trans_lt
    (num.trans_lt ChebyshevPrimeSample.eligible_count))

end PrimeFactors.SignedScaledMaskPopulation
