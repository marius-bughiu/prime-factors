import PrimeFactors.SignedBandSquarePopulation
import PrimeFactors.SignedBandFermatPopulation

/-! # Square tests of bounded combined weight, with a free residual group

Choose any two disjoint subwords of the canonical nonadjacent signed binary
word. Their positions, sizes, and signs may vary across all inputs. For j
chosen positions there are at most (2050−j choose j)·4^j ordered value
pairs, including zeros. The square-fiber bound applies when both sums
are nonzero. -/
namespace PrimeFactors.SignedBandWeightPopulation
open Finset SignedBinaryWeight SignedMaskEncoding MixedPrefixSample PrimeGridWindowPopulation
open private PrimeFactors.SignedBandFermatPopulation.choices PrimeFactors.SignedBandFermatPopulation.choices_size
  PrimeFactors.SignedBandFermatPopulation.partialDigit from PrimeFactors.SignedBandFermatPopulation
open private PrimeFactors.SignedMaskEncoding.lower_sum PrimeFactors.SignedMaskEncoding.top
  PrimeFactors.SignedMaskEncoding.trit PrimeFactors.SignedMaskEncoding.trit_present
  PrimeFactors.SignedMaskEncoding.signedTrit from PrimeFactors.SignedMaskEncoding
open private PrimeFactors.SignedMaskRunCount.apart_members from PrimeFactors.SignedMaskRunCount
open private PrimeFactors.PrimeGridWindowPopulation.bounds from PrimeFactors.PrimeGridWindowPopulation
open private PrimeFactors.SignedBandSquarePopulation.fiber PrimeFactors.SignedBandSquarePopulation.fiber_size
  PrimeFactors.SignedBandSquarePopulation.read_size from PrimeFactors.SignedBandSquarePopulation
open scoped Classical
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
private noncomputable abbrev choices := PrimeFactors.SignedBandFermatPopulation.choices
private noncomputable abbrev bit := PrimeFactors.SignedBandFermatPopulation.partialDigit

private noncomputable def menus : ℕ → ℕ → Finset (ℤ×ℤ)
  | 0,0 => {(0,0)}
  | 0,_+1 => ∅
  | 1,0 => {(0,0)}
  | 1,1 => choices 0
  | 1,_+2 => ∅
  | _+2,0 => {(0,0)}
  | w+2,j+1 => menus (w+1) (j+1) ∪ ((menus w j) ×ˢ choices (w+1)).image (fun z=>z.1+z.2)

private def slots (w j : ℕ) := (w+1-j).choose j*4^j

private theorem slot_rec (w j : ℕ) :
    slots (w+1) (j+1)+slots w j*4=slots (w+2) (j+1) := by
  by_cases small : j≤w+1
  · have one : w+1+1-(j+1)=w+1-j := by omega
    have two : w+2+1-(j+1)=(w+1-j)+1 := by omega
    rw [slots,slots,slots,one,two,Nat.choose_succ_succ,pow_succ]; ring
  · have zero (n k : ℕ) (h : n<k) : n.choose k=0 := Nat.choose_eq_zero_of_lt h
    simp only [slots,zero _ _ (by omega : w+1+1-(j+1)<j+1),
      zero _ _ (by omega : w+1-j<j),zero _ _ (by omega : w+2+1-(j+1)<j+1),zero_mul,add_zero]

private theorem menu_size (w j : ℕ) : (menus w j).card≤slots w j := by
  induction w using Nat.twoStepInduction generalizing j with
  | zero => cases j <;> simp [menus,slots]
  | one =>
    rcases j with _|j
    · simp [menus,slots]
    rcases j with _|j
    · exact PrimeFactors.SignedBandFermatPopulation.choices_size 0
    · simp [menus,slots]
  | more w ih ih' =>
    cases j with
    | zero => simp [menus,slots]
    | succ j =>
      rw [←slot_rec]
      apply (card_union_le ..).trans (Nat.add_le_add (ih' _) (card_image_le.trans ?_))
      rw [card_product]
      exact Nat.mul_le_mul (ih _) (PrimeFactors.SignedBandFermatPopulation.choices_size _)

private noncomputable def used (x : ℕ→ℤ×ℤ) (w : ℕ) := (range w).filter (fun i=>x i≠0)

private theorem add_zero_bit (x : ℕ→ℤ×ℤ) (w : ℕ) (zero : x w=0) :
    (used x (w+1)).card=(used x w).card ∧ (∑ i∈range (w+1), x i)=∑ i∈range w, x i := by
  simp [used,range_succ,zero,filter_insert,sum_range_succ]

private theorem add_live_bit (x : ℕ→ℤ×ℤ) (w : ℕ) (live : x w≠0) :
    (used x (w+1)).card=(used x w).card+1 := by
  simp [used,range_succ,live,filter_insert]

private theorem covers (x : ℕ→ℤ×ℤ) (values : ∀ i, x i=0 ∨ x i∈choices i)
    (apart : ∀ i, x i=0 ∨ x (i+1)=0) (w : ℕ) :
    ∑ i∈range w,x i ∈ menus w (used x w).card := by
  induction w using Nat.twoStepInduction with
  | zero => simp [used,menus]
  | one =>
    by_cases zero : x 0=0
    · rw [(add_zero_bit x 0 zero).1]
      simp [used,menus,zero]
    · rw [add_live_bit x 0 zero]
      simpa [used,menus] using (values 0).resolve_left zero
  | more w ih ih' =>
    by_cases zero : x (w+1)=0
    · obtain ⟨len,eq⟩ := add_zero_bit x (w+1) zero
      rw [len,eq]
      generalize hj : (used x (w+1)).card=j at ih' ⊢
      cases j with
      | zero => cases w <;> simpa only [menus] using ih'
      | succ j => exact mem_union_left _ ih'
    · have blank := (apart w).resolve_right zero
      obtain ⟨len,eq⟩ := add_zero_bit x w blank
      rw [add_live_bit x (w+1) zero,len,sum_range_succ,eq]
      exact mem_union_right _ (mem_image.mpr ⟨(_, _),mem_product.mpr ⟨ih,(values _).resolve_left zero⟩,rfl⟩)

private noncomputable def piece (n : ℕ) (f g : ℕ→Bool) (i : ℕ) : ℤ×ℤ :=
  (if f i then bit n i else 0,if g i then bit n i else 0)

private theorem all_bits {n : ℕ} (width : n<2^2048) (f : ℕ→Bool) :
    selected f n=∑ i∈range 2049, if f i then bit n i else 0 := by
  let P := (range 2049).filter (fun i=>f i=true)
  have both : (target n).filter (fun x=>f x.1)=(target n).filter (fun x=>decide (x.1∈P)) := by
    apply List.filter_congr
    intro x hx
    have low : x.1<2049 := Nat.lt_succ_of_le (PrimeFactors.SignedMaskEncoding.top width x hx)
    simp [P,low]
  rw [selected,both,←PrimeFactors.SignedMaskEncoding.lower_sum _ _ (target_distinct n)]
  simp only [P,sum_filter,bit,PrimeFactors.SignedBandFermatPopulation.partialDigit]

private noncomputable abbrev trit (n i : ℕ) := PrimeFactors.SignedMaskEncoding.trit (target n) i

private theorem quiet {i n : ℕ} (f g : ℕ→Bool) (zero : trit n i=0) : piece n f g i=0 := by
  have b : bit n i=0 := by
    simp [bit,PrimeFactors.SignedBandFermatPopulation.partialDigit,zero,PrimeFactors.SignedMaskEncoding.signedTrit]
  simp [piece,b]

private theorem live_bits (n : ℕ) (f g : ℕ→Bool) (disjoint : ∀ i,f i=true → g i=false) (i : ℕ) :
    piece n f g i=0 ∨ piece n f g i∈choices i := by
  by_cases zero : trit n i=0
  · exact Or.inl (quiet f g zero)
  rcases (show trit n i=1 ∨ trit n i=2 by omega) with val|val <;>
    cases a : f i <;> cases b : g i <;>
    simp [piece,bit,choices,PrimeFactors.SignedBandFermatPopulation.choices,
      PrimeFactors.SignedBandFermatPopulation.partialDigit,PrimeFactors.SignedMaskEncoding.signedTrit,
      val,a,b] <;> exact Bool.noConfusion (b.symm.trans (disjoint i a))

private theorem apart (n : ℕ) (f g : ℕ→Bool) (i : ℕ) :
    piece n f g i=0 ∨ piece n f g (i+1)=0 := by
  by_cases left : trit n i=0
  · exact Or.inl (quiet _ _ left)
  by_cases right : trit n (i+1)=0
  · exact Or.inr (quiet _ _ right)
  obtain ⟨x,hx,xe⟩ := PrimeFactors.SignedMaskEncoding.trit_present _ left
  obtain ⟨y,hy,ye⟩ := PrimeFactors.SignedMaskEncoding.trit_present _ right
  exact False.elim (PrimeFactors.SignedMaskRunCount.apart_members (target_spec n).2.2.1 hx hy (by omega))

/-- Number of occupied product digits assigned to either group. -/
noncomputable def weight (n : ℕ) (f g : ℕ→Bool) :=
  (((target n).map Prod.fst).toFinset.filter (fun i=>f i || g i)).card

private theorem size_used (n : ℕ) (f g : ℕ→Bool) :
    (used (piece n f g) 2049).card≤weight n f g := by
  apply card_le_card
  intro i hi
  obtain ⟨_,live⟩ := mem_filter.mp hi
  have nz : trit n i≠0 := fun h=>live (quiet _ _ h)
  obtain ⟨x,hx,xe⟩ := PrimeFactors.SignedMaskEncoding.trit_present _ nz
  refine mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,xe⟩),?_⟩
  cases a : f i <;> cases b : g i <;> simp_all [piece]

private theorem reads {n : ℕ} (width : n<2^2048) (f g : ℕ→Bool) (disjoint : ∀ i,f i=true → g i=false) :
    ∃ j≤weight n f g, (selected f n,selected g n)∈menus 2049 j := by
  refine ⟨_,size_used n f g,?_⟩
  have obs : ∑ i∈range 2049,piece n f g i=(selected f n,selected g n) := by
    apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,piece,all_bits width]
  rw [←obs]
  exact covers _ (live_bits n f g disjoint) (apart n f g) _

/-- All disjoint assignments passing the nonzero square test. The omitted
digits can be arbitrary, and each eligible product is counted only once. -/
noncomputable def hits (K : ℕ) := products.filter (fun n=>∃ f g : ℕ→Bool,
  (∀ i,f i=true → g i=false) ∧ weight n f g≤K ∧ SignedBandSquarePopulation.Square n (selected f n) (selected g n))

private noncomputable def library (K : ℕ) := (range (K+1)).biUnion (menus 2049)

private theorem library_size (K : ℕ) : (library K).card≤∑ j∈range (K+1),slots 2049 j :=
  card_biUnion_le.trans (sum_le_sum fun j _=>menu_size _ j)

attribute [local irreducible] products hits library menus

theorem count (K : ℕ) : (hits K).card≤
    (∑ j∈range (K+1),(2050-j).choose j*4^j)*(3*2^433) := by
  let cases := (library K).biUnion (fun e=>PrimeFactors.SignedBandSquarePopulation.fiber e.1 e.2)
  have incl : hits K⊆cases := by
    intro n hn
    rw [hits,mem_filter] at hn
    obtain ⟨prod,f,g,separate,cost,sq⟩ := hn
    have width := (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
    obtain ⟨j,hj,both⟩ := reads width _ _ separate
    have keep : (selected f n,selected g n) ∈ library K := by
      rw [library,mem_biUnion]
      exact ⟨j,mem_range.mpr (by omega),both⟩
    exact mem_biUnion.mpr ⟨_,keep,mem_filter.mpr ⟨prod,PrimeFactors.SignedBandSquarePopulation.read_size width _ _,sq⟩⟩
  have fibers := card_biUnion_le_card_mul (library K) (fun e=>PrimeFactors.SignedBandSquarePopulation.fiber e.1 e.2)
    (n:=3*2^433) fun e _=>PrimeFactors.SignedBandSquarePopulation.fiber_size e.1 e.2
  exact (card_le_card incl).trans (fibers.trans (Nat.mul_le_mul_right _ (library_size K)))

private def running : ℕ→ℕ
  | 0 => 1
  | j+1 => running j + Nat.fast_choose (2050-(j+1)) (j+1)*4^(j+1)
private theorem running_eq (K : ℕ) :
    (∑ j∈range (K+1),(2050-j).choose j*4^j)=running K := by
  induction K with
  | zero => simp [running]
  | succ k ih => rw [sum_range_succ,ih,running,Nat.choose_eq_fast_choose]

private theorem price {e K : ℕ} (cost : 21000000*(2^e*(running K*(3*2^433)))≤2^2046) :
    2^e*(hits K).card<eligible.card := by
  have size := count K
  rw [running_eq] at size
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt
    (cost.trans_lt ChebyshevPrimeSample.eligible_count))

theorem weight128 : 2^657*(hits 128).card<eligible.card := price (by decide +kernel)
theorem weight224 : 2^163*(hits 224).card<eligible.card := price (by decide +kernel)
theorem weight256 : 2^19*(hits 256).card<eligible.card := price (by decide +kernel)

end PrimeFactors.SignedBandWeightPopulation
