import PrimeFactors.SignedBandDivisorBound
import PrimeFactors.SignedBandQuadratic
import PrimeFactors.PrimeGridWindowPopulation

/-! # Accidental square discriminants from two narrow signed bands

When both readouts are nonzero, a fixed pair of values admits at most the
divisor count of their absolute product in positive inputs. This counts
square tests directly on public products, with no promise on either prime.
Each band can use an arbitrary subset of three residue classes, including
three consecutive classes crossing the end of a period. -/
namespace PrimeFactors.SignedBandSquarePopulation
open Finset SignedBinaryWeight SignedMaskEncoding MixedPrefixSample PrimeGridWindowPopulation
open private PrimeFactors.SignedMaskEncoding.lower_sum PrimeFactors.SignedMaskEncoding.trit
  PrimeFactors.SignedMaskEncoding.signedTrit PrimeFactors.SignedMaskEncoding.top from PrimeFactors.SignedMaskEncoding
open private PrimeFactors.PrimeGridWindowPopulation.bounds from PrimeFactors.PrimeGridWindowPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] selected

private noncomputable def words (P : Finset ℕ) : Finset ℤ :=
  (univ : Finset (↥P → Fin 3)).image fun f =>
    ∑ i : ↥P, PrimeFactors.SignedMaskEncoding.signedTrit (f i)*2^i.val

private theorem words_size (P : Finset ℕ) : (words P).card≤3^P.card := by
  apply card_image_le.trans_eq
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]

private theorem member_word (P : Finset ℕ) (f : ℕ→Bool) (n : ℕ)
    (support : ∀ x∈target n, f x.1=true → x.1∈P) : selected f n∈words P := by
  let w := (target n).filter (fun x => f x.1)
  have short : (w.map Prod.fst).Sublist ((target n).map Prod.fst) :=
    (List.filter_sublist (p:=fun x : Digit=>f x.1) (l:=target n)).map _
  have unique := (target_distinct n).sublist short
  refine mem_image.mpr ⟨fun i => PrimeFactors.SignedMaskEncoding.trit w i.val,mem_univ _,?_⟩
  rw [Finset.sum_coe_sort P (fun i => PrimeFactors.SignedMaskEncoding.signedTrit
    (PrimeFactors.SignedMaskEncoding.trit w i)*(2:ℤ)^i),PrimeFactors.SignedMaskEncoding.lower_sum P w unique]
  rw [selected]
  change value (w.filter _) = value w
  congr 1
  apply List.filter_eq_self.mpr
  intro x hx
  obtain ⟨xt,xf⟩ := List.mem_filter.mp hx
  exact decide_eq_true (support x xt xf)

private noncomputable def sites (d r : ℕ) := (range 2049).filter (fun i => i%d=r)
private noncomputable def three (d a b c : ℕ) := sites d a ∪ (sites d b ∪ sites d c)

private theorem sites_size (d r : ℕ) : (sites d r).card≤2048/d+1 := by
  let R := range (2048/d+1)
  have sub : sites d r⊆R.image (fun i=>r+d*i) := by
    intro i hi
    obtain ⟨small,kept⟩ := mem_filter.mp hi
    have low := mem_range.mp small
    have j : i/d∈R := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show i≤2048 by omega)))
    exact mem_image.mpr ⟨_,j,by have := Nat.mod_add_div i d; omega⟩
  exact ((card_le_card sub).trans card_image_le).trans_eq (card_range _)

private theorem three_size (d a b c : ℕ) : (three d a b c).card≤3*(2048/d+1) := by
  exact ((card_union_le ..).trans (Nat.add_le_add (sites_size d a)
    ((card_union_le ..).trans (Nat.add_le_add (sites_size d b) (sites_size d c))))).trans_eq (by ring)

/-- No adjacency between the three residue choices is required. The mask
may also omit arbitrary positions in these classes, depending on the input. -/
def Supported (d a b c : ℕ) (f : ℕ→Bool) : Prop :=
  ∀ i≤2048, f i=true → i%d=a ∨ i%d=b ∨ i%d=c

private theorem single_read {n d a b c : ℕ} {f : ℕ→Bool} (width : n<2^2048)
    (band : Supported d a b c f) : selected f n∈words (three d a b c) := by
  apply member_word (three d a b c) f n
  intro x hx xf
  have height := PrimeFactors.SignedMaskEncoding.top width x hx
  have hr : x.1∈range 2049 := mem_range.mpr (by omega)
  rcases band x.1 height xf with h|h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hr,h⟩))

private theorem clamp {i d r : ℕ} (width : i≤2048) (eq : i%d=r) :
    i%(min d 2049)=min r 2049 := by
  have low : r≤2049 := by have := Nat.mod_le i d; omega
  rw [min_eq_left low]
  by_cases lim : d≤2049
  · rwa [min_eq_left lim]
  · have one := Nat.mod_eq_of_lt (by omega : i<d)
    rw [min_eq_right (by omega : 2049≤d),Nat.mod_eq_of_lt (by omega : i<2049),←one]
    exact eq

private abbrev Param := Fin 2050 × Fin 2050 × Fin 2050 × Fin 2050

private noncomputable def parameters (t : Param) : Finset ℕ :=
  three t.1.val t.2.1.val t.2.2.1.val t.2.2.2.val

private noncomputable def choices : Finset Param := univ

private theorem choices_size : choices.card=2050^4 := by
  simp only [choices,card_univ,Fintype.card_prod,Fintype.card_fin]; ring

attribute [local irreducible] Finset.univ

private theorem member_choices (x : Param) : x∈choices := by unfold choices; exact @Finset.mem_univ Param (inferInstance : Fintype Param) x

attribute [local irreducible] choices

private noncomputable def allWords (D : ℕ) :=
  (choices.filter (fun t => D≤t.1.val)).biUnion fun t => words (parameters t)

private def bound (D : ℕ) := 2050^4*3^(3*(2048/D+1))

private theorem all_words_size {D : ℕ} (pos : 0<D) : (allWords D).card≤bound D := by
  unfold allWords
  let T := choices.filter (fun t => D≤t.1.val)
  have cap : T.card≤2050^4 := (card_le_card (filter_subset ..)).trans_eq choices_size
  apply (card_biUnion_le_card_mul T _ (n:=3^(3*(2048/D+1))) ?_).trans (Nat.mul_le_mul_right _ cap)
  intro t ht
  change t∈choices.filter (fun t : Param => D≤t.1.val) at ht
  rw [mem_filter] at ht
  have d := ht.2
  exact (words_size _).trans (Nat.pow_le_pow_right (by decide)
    ((three_size ..).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_left d pos) _))))

private theorem menu_read {n d a b c D : ℕ} {f : ℕ→Bool} (width : n<2^2048)
    (small : D≤2049) (stride : D≤d) (band : Supported d a b c f) : selected f n∈allWords D := by
  have tag (v : ℕ) : min v 2049<2050 := by omega
  let t : Param := (⟨min d 2049,tag _⟩,⟨min a 2049,tag _⟩,⟨min b 2049,tag _⟩,⟨min c 2049,tag _⟩)
  rw [allWords,mem_biUnion]
  refine ⟨t,mem_filter.mpr ⟨member_choices _,le_min stride small⟩,?_⟩
  apply single_read (d:=min d 2049) (a:=min a 2049) (b:=min b 2049) (c:=min c 2049) width
  intro i hi h
  rcases band i hi h with eq|eq|eq
  · exact Or.inl (clamp hi eq)
  · exact Or.inr (Or.inl (clamp hi eq))
  · exact Or.inr (Or.inr (clamp hi eq))

/-- The selected support can be narrowed inside an interval of at most three
consecutive residue classes, including cyclic wraparound. -/
theorem supported_short {d a len : ℕ} {f : ℕ→Bool} (short : len≤3)
    (band : ∀ i≤2048, f i=true → ∃ j<len, i%d=(a+j)%d) :
    Supported d (a%d) ((a+1)%d) ((a+2)%d) f := by
  intro i hi live
  obtain ⟨j,hj,h⟩ := band i hi live
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The nonzero square test by itself. A subsequent gcd may be trivial or saturated. -/
def Square (n : ℕ) (s t : ℤ) := s*t≠0 ∧ ∃ w : ℤ, SignedBandQuadratic.discriminant n s t=w^2

private noncomputable def fiber (s t : ℤ) := products.filter (fun n =>
  (s*t).natAbs<2^4098 ∧ Square n s t)

attribute [local irreducible] products allWords words

private theorem fiber_size (s t : ℤ) : (fiber s t).card≤3*2^433 := by
  rcases (fiber s t).eq_empty_or_nonempty with empty|⟨n,hn⟩
  · simp [empty]
  · have one : n∈products ∧ (s*t).natAbs<2^4098 ∧ Square n s t := mem_filter.mp hn
    apply (SignedBandDivisorBound.square_fiber_positive one.2.2.1 (fiber s t) ?_ ?_).trans
      (SignedBandDivisorBound.below_4098 (Int.natAbs_pos.mpr one.2.2.1) one.2.1)
    · intro m hm
      have prod : m∈products := (mem_filter.mp hm).1
      exact (by decide : 0<2^2047).trans_le (PrimeFactors.PrimeGridWindowPopulation.bounds prod).1
    · intro m hm
      have sq : Square m s t := (mem_filter.mp hm).2.2
      exact sq.2

private theorem read_size {n : ℕ} (width : n<2^2048) (f g : ℕ→Bool) :
    (selected f n*selected g n).natAbs<2^4098 := by
  have one := selected_bound f width
  have two := selected_bound g width
  have size := (mul_le_mul_of_nonneg_right one.le (abs_nonneg (selected g n))).trans_lt
    (mul_lt_mul_of_pos_left two (by positivity))
  rw [←abs_mul,←pow_add] at size
  rw [←Int.natCast_natAbs] at size
  exact_mod_cast size

private theorem census (A : Finset ℕ) (P Q : Finset ℤ)
    (fits : ∀ n∈A, ∃ s∈P, ∃ t∈Q, n∈fiber s t) :
    A.card≤P.card*Q.card*(3*2^433) := by
  let lanes : Finset (ℤ×ℤ) := P ×ˢ Q
  let cases := lanes.biUnion (fun e => fiber e.1 e.2)
  have incl : A⊆cases := by
    intro n hn
    obtain ⟨s,hs,t,ht,h⟩ := fits n hn
    exact mem_biUnion.mpr ⟨(s,t),mem_product.mpr ⟨hs,ht⟩,h⟩
  have capacity := card_biUnion_le_card_mul lanes (fun e => fiber e.1 e.2)
    (n:=3*2^433) fun e _=>fiber_size e.1 e.2
  exact (card_le_card incl).trans (capacity.trans_eq (by simp only [lanes,card_product]))

/-- An eligible product may choose both its residue classes and which digits in
those classes to keep. The choices and strides can differ between the two bands. -/
def Read (D n : ℕ) (s : ℤ) : Prop := ∃ d a b c : ℕ, ∃ f : ℕ→Bool,
  D≤d ∧ Supported d a b c f ∧ s=selected f n

noncomputable def hits (D : ℕ) := products.filter fun n =>
  ∃ s t : ℤ, Read D n s ∧ Read D n t ∧ Square n s t

theorem count {D : ℕ} (pos : 0<D) (small : D≤2049) :
    (hits D).card≤(2050^4*3^(3*(2048/D+1)))^2*(3*2^433) := by
  have size := all_words_size pos
  rw [sq]
  apply (census _ (allWords D) (allWords D) ?_).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul size size))
  intro n hn
  rw [hits,mem_filter] at hn
  obtain ⟨prod,s,t,⟨d,a,b,c,f,hd,sf,rfl⟩,⟨e,u,v,w,g,he,sg,rfl⟩,square⟩ := hn
  have width := (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
  exact ⟨_,menu_read width small hd sf,_,menu_read width small he sg,
    mem_filter.mpr ⟨prod,read_size width f g,square⟩⟩

private theorem price {e m B : ℕ} (cap : m≤B) (small : 21000000*(2^e*B)≤2^2046) :
    2^e*m<eligible.card := Nat.lt_of_mul_lt_mul_left
  ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cap)).trans_lt (small.trans_lt ChebyshevPrimeSample.eligible_count))

theorem all_from32 : 2^880*(hits 32).card<eligible.card := by
  exact price (count (D:=32) (by decide) (by decide)) (by decide +kernel)

theorem all_from16 : 2^272*(hits 16).card<eligible.card := by
  exact price (count (D:=16) (by decide) (by decide)) (by decide +kernel)

/-- Both triples of residues are specified in advance, with submasks still
free to depend on the input. -/
noncomputable def fixed (d a b c e u v w : ℕ) := products.filter fun n =>
  ∃ f g : ℕ→Bool, Supported d a b c f ∧ Supported e u v w g ∧ Square n (selected f n) (selected g n)

theorem fixed32 (a b c u v w : ℕ) : 2^968*(fixed 32 a b c 32 u v w).card<eligible.card := by
  apply price (B:=3^195*3^195*(3*2^433))
  · have cap (i j k : ℕ) : (words (three 32 i j k)).card≤3^195 :=
      (words_size _).trans (Nat.pow_le_pow_right (by decide) (three_size 32 i j k))
    apply (census _ _ _ ?_).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (cap a b c) (cap u v w)))
    intro n hn
    rw [fixed,mem_filter] at hn
    obtain ⟨prod,f,g,sf,sg,square⟩ := hn
    have width := (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
    exact ⟨_,single_read width sf,_,single_read width sg,mem_filter.mpr ⟨prod,read_size width f g,square⟩⟩
  · decide +kernel

end PrimeFactors.SignedBandSquarePopulation
