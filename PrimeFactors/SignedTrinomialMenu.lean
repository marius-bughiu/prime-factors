import PrimeFactors.SignedTrinomialCenters
import PrimeFactors.SignedTrinomialRecovery

/-! From the product of two equal-width odd positive factors of signed
nonadjacent weight at most three, recover a divisor in at most twenty
candidates. The width and compatible pairs of centers are read from the
product. The promise supplies no exponents or signs to the candidate menu. -/
namespace PrimeFactors.SignedTrinomialMenu
open Finset SignedTrinomialCenters SignedTrinomialRecovery

/-- Genuine nonadjacent signed binary digits with a positive leading digit
and a units digit. For widths at least three, an odd number cannot have just
one signed digit, so these two forms exhaust weight at most three. -/
def Shape (k : ℕ) (p : ℤ) : Prop := InWidth k p ∧
  ((∃ (L : ℕ) (d : ℤ), 2 ≤ L ∧ UnitSign d ∧ p=2^L+d) ∨
    ∃ (L i : ℕ) (s d : ℤ), 2 ≤ i ∧ i+2 ≤ L ∧ UnitSign s ∧ UnitSign d ∧ p=2^L+s*2^i+d)

noncomputable def terminals (k : ℕ) : Finset ℤ := {2^k+1,2^(k+1)-1}

private theorem locate {k : ℕ} {p : ℤ} (shape : Shape k p) :
    p∈terminals k ∨ ∃ (c : Fin 4) (i : ℕ), 2 ≤ i ∧ i<k ∧ p=center k c+orientation c*2^i := by
  obtain ⟨width,bin | tri⟩ := shape
  · obtain ⟨L,d,apart,sd,eq⟩ := bin
    exact Or.inl (by simpa only [terminals,mem_insert,mem_singleton] using binomial width apart sd eq)
  · obtain ⟨L,i,s,d,low,apart,ss,sd,eq⟩ := tri
    obtain ⟨c,cp,_,_⟩ := from_digits width low apart ss sd eq
    have bound := leading width low apart ss sd eq
    exact Or.inr ⟨c,i,low,by rcases bound with h|h <;> omega,cp⟩

/-- The extra center pairs disappear when the product has residue three modulo four. -/
theorem pairs_cap (v : ℤ) : (pairs v).card ≤ 6 := by
  rcases eq_or_ne v 1 with rfl | n1
  · exact pair_counts.1.le
  rcases eq_or_ne v 3 with rfl | n3
  · rw [pair_counts.2]; decide
  have signs : ∀ i j : Fin 4, (digit i*digit j)%4=1 ∨ (digit i*digit j)%4=3 := by decide +kernel
  have empty : pairs v=∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    rintro ⟨a,b⟩ h
    have eq := (mem_filter.mp h).2.2
    exact (signs a b).elim (fun h => n1 (eq.symm.trans h)) (fun h => n3 (eq.symm.trans h))
  simp [empty]

private noncomputable def triple (k : ℕ) (N : ℤ) (c : Fin 4 × Fin 4) : Finset ℤ :=
  oriented N (center k c.1) (center k c.2) (orientation c.1) (orientation c.2)

/-- Integer candidates at one public width and product residue. -/
noncomputable def atWidth (k : ℕ) (N : ℤ) : Finset ℤ :=
  terminals k ∪ (pairs (N%4)).biUnion (triple k N)

theorem size_at (k : ℕ) (N : ℤ) : (atWidth k N).card ≤ 2+3*(pairs (N%4)).card := by
  have cap := card_biUnion_le_card_mul (pairs (N%4)) (triple k N) 3 (fun c _ => oriented_size N _ _ _ _)
  exact (card_union_le ..).trans ((Nat.add_le_add (show (terminals k).card ≤ 2 from card_le_two) cap).trans_eq (by rw [Nat.mul_comm]))

private theorem odd_center {k : ℕ} (width : 2 ≤ k) (c : Fin 4) : Odd (center k c) := by
  have d : Odd (digit c) := by fin_cases c <;> decide
  unfold center
  split <;> exact (Even.pow_of_ne_zero (show Even (2:ℤ) by decide) (by omega)).add_odd d

private theorem ordered_hit {k i j : ℕ} {N p q : ℤ} {c d : Fin 4} (width : 2 ≤ k) (low : 2 ≤ i) (low' : 2 ≤ j)
    (product : N=p*q) (positive : 0 ≤ p+q) (order : c ≤ d) (left : p=center k c+orientation c*2^i)
    (right : q=center k d+orientation d*2^j) : p∈atWidth k N ∨ q∈atWidth k N := by
  have mod : N ≡ digit c*digit d [ZMOD 4] := by
    rw [product,left,right]; exact (local_digit width low c).mul (local_digit width low' d)
  have pair : (c,d)∈pairs (N%4) := mem_filter.mpr ⟨mem_univ _,order,mod.symm⟩
  have sub : triple k N (c,d)⊆atWidth k N := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨(c,d),pair,h⟩)
  have signs (x : Fin 4) : UnitSign (orientation x) := by unfold UnitSign orientation; split <;> simp
  exact (oriented_hit product positive (odd_center width c) (odd_center width d) (signs c) (signs d) left right).imp
    (fun h => sub h) (fun h => sub h)

/-- A terminal candidate or a single compatible ordered triple covers the factors. -/
theorem hit_at {k : ℕ} {N p q : ℤ} (width : 2 ≤ k) (product : N=p*q) (P : Shape k p) (Q : Shape k q) :
    p∈atWidth k N ∨ q∈atWidth k N := by
  rcases locate P with h | ⟨c,i,li,_,left⟩
  · exact Or.inl (mem_union_left _ h)
  rcases locate Q with h | ⟨d,j,lj,_,right⟩
  · exact Or.inr (mem_union_left _ h)
  have pos : 0 ≤ p+q := by have a := P.1.1; have b := Q.1.1; have := (pow_pos (by decide : (0:ℤ)<2) k); omega
  rcases le_total c d with order | order
  · exact ordered_hit width li lj product pos order left right
  · exact (ordered_hit width lj li (product.trans (mul_comm p q)) (by omega) order right left).symm

/-- For equal-width factors the product alone gives the lower power's exponent. -/
theorem read_width {N p q k : ℕ} (product : N=p*q) (P : InWidth k p) (Q : InWidth k q) :
    N.log2/2=k := by
  obtain ⟨pl,pu⟩ := P
  obtain ⟨ql,qu⟩ := Q
  have lower : (2:ℕ)^(k+k) ≤ N := by
    rw [product,pow_add]; exact_mod_cast mul_le_mul pl ql (by positivity) (by positivity)
  have upper : N < (2:ℕ)^((k+1)+(k+1)) := by
    rw [product,pow_add]; exact_mod_cast mul_lt_mul_of_nonneg_of_pos pu qu.le (by positivity) (by positivity)
  have np : N≠0 := (lt_of_lt_of_le (pow_pos (by decide : 0<2) _) lower).ne'
  rw [Nat.log2_eq_log_two]
  have low := Nat.le_log_of_pow_le (by decide : 1<2) lower
  have high := Nat.log_lt_of_lt_pow np upper
  omega

/-- The only argument to this menu is the product. -/
noncomputable def menu (N : ℕ) : Finset ℤ := atWidth (N.log2/2) N

theorem size (N : ℕ) : (menu N).card ≤ 20 := (size_at _ _).trans (by have := pairs_cap ((N:ℤ)%4); omega)

theorem size_three {N : ℕ} (three : (N:ℤ)%4=3) : (menu N).card ≤ 14 := by
  have bound := size_at (N.log2/2) (N:ℤ)
  rw [three,pair_counts.2] at bound
  exact bound

/-- At every width with lower power at least four, testing the menu for proper
divisibility returns a true factor for every promised pair. -/
theorem recover {N p q k : ℕ} (width : 2 ≤ k) (product : N=p*q) (P : Shape k p) (Q : Shape k q) :
    (p:ℤ)∈checked N (menu N) ∨ (q:ℤ)∈checked N (menu N) := by
  have prodZ : (N:ℤ)=(p:ℤ)*q := by exact_mod_cast product
  have w := read_width product P.1 Q.1
  have pLow := P.1.1
  have qLow := Q.1.1
  have small := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) width
  unfold menu
  rw [w]
  rcases hit_at width prodZ P Q with ph | qh
  · exact Or.inl (mem_filter.mpr ⟨ph,by omega,by rw [prodZ]; nlinarith,⟨q,prodZ⟩⟩)
  · exact Or.inr (mem_filter.mpr ⟨qh,by omega,by rw [prodZ]; nlinarith,⟨p,prodZ.trans (mul_comm ..)⟩⟩)

/-- A finite cover of all promised words, useful for bounding their population
without enumerating the primes. -/
noncomputable def words (k : ℕ) : Finset ℤ := terminals k ∪
  ((univ : Finset (Fin 4)) ×ˢ Ico 2 k).image (fun z => center k z.1+orientation z.1*(2:ℤ)^z.2)

theorem mem_words {k : ℕ} {p : ℤ} (shape : Shape k p) : p∈words k := by
  rcases locate shape with t | ⟨c,i,lower,upper,eq⟩
  · exact mem_union_left _ t
  · exact mem_union_right _ (mem_image.mpr ⟨(c,i),mem_product.mpr ⟨mem_univ _,mem_Ico.mpr ⟨lower,upper⟩⟩,eq.symm⟩)

theorem words_size (k : ℕ) : (words k).card ≤ 2+4*(k-2) := by
  have bound : (words k).card ≤ 2+((univ : Finset (Fin 4)) ×ˢ Ico 2 k).card := (card_union_le ..).trans (Nat.add_le_add (show (terminals k).card ≤ 2 from card_le_two)
    (card_image_le (s:=(univ : Finset (Fin 4)) ×ˢ Ico 2 k)))
  simpa only [words,card_product,card_univ,Fintype.card_fin,Nat.card_Ico] using bound

/-- The promise restricted to the canonical sample of distinct 1024-bit primes
whose product has 2048 bits. Membership means that both factors admit
the stated two- or three-digit representation. -/
noncomputable def promised : Finset (ℕ × ℕ) := by
  classical
  exact MixedPrefixSample.eligible.filter (fun z => Shape 1023 z.1 ∧ Shape 1023 z.2)

attribute [local irreducible] MixedPrefixSample.ordered Shape words

/-- At most 4,086 factor words generate at most 8,349,741 unordered pairs,
before testing whether either member is prime. -/
theorem capacity : promised.card ≤ 8349741 := by
  classical
  let W := (words 1023).image Int.toNat
  have inW {p : ℕ} (h : Shape 1023 p) : p∈W := mem_image.mpr ⟨(p:ℤ),mem_words h,rfl⟩
  let orderedPair : Sym2 ℕ → ℕ × ℕ := Sym2.lift ⟨fun a b => (min a b,max a b),fun a b => by simp [min_comm,max_comm]⟩
  have sub : promised ⊆ W.sym2.image orderedPair := by
    rintro ⟨p,q⟩ h
    rw [promised,mem_filter] at h
    obtain ⟨elig,P,Q⟩ := h
    rw [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter] at elig
    have order : p<q := elig.2
    exact mem_image.mpr ⟨_,mk_mem_sym2_iff.mpr ⟨inW P,inW Q⟩,by simp [orderedPair,min_eq_left order.le,max_eq_right order.le]⟩
  have bound : W.card ≤ 4086 := card_image_le.trans (words_size 1023)
  calc
    promised.card ≤ (W.sym2.image orderedPair).card := card_le_card sub
    _ ≤ W.sym2.card := card_image_le
    _ = _ := card_sym2 W
    _ ≤ (4087:ℕ).choose 2 := Nat.choose_le_choose 2 (Nat.add_le_add_right bound 1)
    _ = 8349741 := by norm_num [Nat.choose_two_right]

set_option exponentiation.threshold 4096 in
/-- Strict upper bound on the share of the promised class in the eligible
sample. It does not bound accidental success outside the digit promise. -/
theorem fraction : 2^1998*promised.card < MixedPrefixSample.eligible.card := by
  have small : 21000000*(2^1998*8349741) ≤ 2^2046 := by decide +kernel
  exact (Nat.mul_le_mul_left _ capacity).trans_lt (Nat.lt_of_mul_lt_mul_left (small.trans_lt ChebyshevPrimeSample.eligible_count))

end PrimeFactors.SignedTrinomialMenu
