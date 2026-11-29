import PrimeFactors.QuadraticEulerPrefixPopulation
import PrimeFactors.QuadraticMomentExtrapolation
import PrimeFactors.QuadraticMomentGridRecurrence
import Mathlib.Combinatorics.Pigeonhole

/-! # Full-width products with identical pairs of 32-bit even-order readings

The fixed-width supply of primes uses the stated Bennett–Martin–O'Bryant–Rechnitzer
estimate. Pigeonholing complete sequence encodings costs at most 235 bits within
each prescribed common prime class. -/

namespace PrimeFactors.EvenMomentTranscriptPopulation

open Finset QuadraticEulerPrefixPopulation EvenMomentNewtonReadings QuadraticMomentPolynomial
open NegativeEightTamePair PeriodicMomentCongruence

noncomputable section

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

/-- The word for one sequence and the word for the sum of both sequences. -/
abbrev Word := Code 32 11 (fun r => 3*r+1) × Code 32 8 (fun r => 4*r+2)

/-- One word decodes both native-period readings for all nonnegative half-orders. -/
def Represents (N : ℕ) (word : Word) : Prop := ∀ v,
    values 4 N c4 v-decode word.1 v∈multiples 32 ∧
    values 8 N c8 v-(decode word.2 v-decode word.1 v)∈multiples 32

private theorem eligible {L : Finset ℕ} (sites : ∀ l∈L,l.Prime) {a N : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (member : N∈matchingProducts L a) :
    N%8=1 ∧ ¬IsSquare N := by
  obtain ⟨suffix,_,⟨p,q,_,pq,_,pp,qp,_,_,_,prod⟩,_,_⟩ := readings sites ha member
  have one : N%8=1 := by rw [←Nat.mod_mod_of_dvd N (by decide : 8∣9240),suffix]
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr pq.ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have ns : ¬IsSquare N := by
    rintro ⟨r,eq⟩
    have h := sf r ⟨1,by rw [←prod,eq]; simp⟩
    have unit := Nat.isUnit_iff.mp h
    have bound := Nat.le_mul_of_pos_right p qp.pos
    rw [unit] at eq
    have := pp.one_lt
    omega
  exact ⟨one,ns⟩

private theorem some_word {L : Finset ℕ} (sites : ∀ l∈L,l.Prime) {a N : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (member : N∈matchingProducts L a) :
    ∃ w : Word, Represents N w := by
  obtain ⟨one,ns⟩ := eligible sites ha member
  obtain ⟨s,t,both⟩ := QuadraticMomentExtrapolation.words_32 one ns
  exact ⟨(s,t),both⟩

/-- Every cover of the matching population by at most `2^b` finite words
has a large fiber in each fixed class. Coverage can be a relation, so it
does not require a computable encoding or a canonical word. -/
theorem code_fiber {C : Type*} [Fintype C] (Fits : ℕ → C → Prop)
    (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a b : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (budget : L.card≤995) (room : b+L.card≤1994)
    (size : Fintype.card C≤2^b) (cover : ∀ N∈matchingProducts L a, ∃ w, Fits N w) :
    ∃ S : Finset ℕ, S⊆matchingProducts L a ∧ 2^(1994-b-L.card)<S.card ∧
      ∃ w : C, ∀ N∈S, Fits N w := by
  classical
  let A := matchingProducts L a
  have supply : 2^(1994-L.card)<A.card := fixed_list_count bm ha budget
  obtain ⟨base,hbase⟩ := Finset.card_pos.mp (lt_trans (by positivity) supply)
  let encode (N : ℕ) : C := if h : N∈A then (cover N h).choose else (cover base hbase).choose
  have fits {N : ℕ} (h : N∈A) : Fits N (encode N) := by
    simpa only [encode,dif_pos h] using (cover N h).choose_spec
  have enough : (univ : Finset C).card*2^(1994-b-L.card)<A.card := by
    rw [card_univ]
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ size)
    rwa [←pow_add,show b+(1994-b-L.card)=1994-L.card by omega]
  obtain ⟨w,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=encode) (fun _ _ => mem_univ _) enough
  refine ⟨A.filter (fun N => encode N=w), filter_subset _ _, large,w,?_⟩
  intro N h
  obtain ⟨member,e⟩ := mem_filter.mp h
  exact e ▸ fits member

/-- For each common factor class and any fixed menu of at most 995 prime sites,
one pair of complete sequences occurs on this many distinct products in the
matching Euler population. The shared word can depend on both the class and menu. -/
theorem fixed_sites (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (sites : ∀ l∈L,l.Prime) (budget : L.card≤995) :
    ∃ S : Finset ℕ, S⊆matchingProducts L a ∧ 2^(1690-L.card)<S.card ∧
      ∃ w : Word, ∀ N∈S, Represents N w :=
  code_fiber Represents bm ha budget (by omega : 304+L.card≤1994) bits_32.2.2.le
    (fun _ h => some_word sites ha h)

/-- With no prescribed Euler sites, more than 2^1690 balanced full-width
products in each common prime class have identical readings at every even order. -/
theorem no_sites (bm : PrimeResidueRealization.BMOR) {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    ∃ S : Finset ℕ, S⊆matchingProducts ∅ a ∧ 2^1690<S.card ∧
      ∃ w : Word, ∀ N∈S, Represents N w := by
  simpa only [card_empty,Nat.sub_zero] using
    fixed_sites (L:=∅) bm ha (by simp) (by simp)

/-- Two products represented by the same word agree modulo 2^32 on both
rational readings, including order zero. -/
theorem common_readings {N M : ℕ} {w : Word} (h : Represents N w) (g : Represents M w) (v : ℕ) :
    values 4 N c4 v-values 4 M c4 v∈multiples 32 ∧
    values 8 N c8 v-values 8 M c8 v∈multiples 32 := by
  exact ⟨by simpa only [sub_sub_sub_cancel_right] using (multiples 32).sub_mem (h v).1 (g v).1,
    by simpa only [sub_sub_sub_cancel_right] using (multiples 32).sub_mem (h v).2 (g v).2⟩

/-- The exact sum of the two primes on the population under study. This
uses the least prime factor as a mathematical definition. -/
def primeFactorSum (N : ℕ) : ℕ := N.minFac + N/N.minFac

private theorem lower_factor {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p<q) :
    (p*q).minFac=p := by
  have large := Nat.le_mul_of_pos_right p qp.pos
  have prime := Nat.minFac_prime (by have := pp.one_lt; omega : p*q≠1)
  have small := Nat.minFac_le_of_dvd pp.two_le (dvd_mul_right p q)
  rcases prime.dvd_mul.mp (Nat.minFac_dvd (p*q)) with hp|hq
  · exact (Nat.prime_dvd_prime_iff_eq prime pp).mp hp
  · have := (Nat.prime_dvd_prime_iff_eq prime qp).mp hq
    omega

theorem primeFactorSum_eq {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p<q) :
    primeFactorSum (p*q)=p+q := by
  rw [primeFactorSum,lower_factor pp qp pq,Nat.mul_div_cancel_left _ pp.pos]

/-- Each true factor sum has at most 2^1020 products in this fixed class.
The pair consisting of the sum and the smaller prime determines the product;
the interval for that prime contains exactly 2^1020 integers in its class. -/
theorem factor_sum_count {L S : Finset ℕ} {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7)
    (sites : ∀ l∈L,l.Prime) (sub : S⊆matchingProducts L a) :
    S.card ≤ (S.image primeFactorSum).card * 2^1020 := by
  let code (N : ℕ) := (primeFactorSum N, N.minFac/8-2^1020)
  have bounds {N : ℕ} (mem : N∈S) :
      2^1023≤N.minFac ∧ N.minFac<2^1024 ∧ N.minFac%8=a := by
    obtain ⟨p,q,lo,pq,hi,pp,qp,_,pclass,_,rfl⟩ := (readings sites ha (sub mem)).2.2.1
    rw [lower_factor pp qp pq]
    exact ⟨lo,pq.trans hi,pclass⟩
  have box : S.card ≤ ((S.image primeFactorSum) ×ˢ range (2^1020)).card := by
    apply card_le_card_of_injOn code
    · intro N mem
      refine mem_product.mpr ⟨mem_image.mpr ⟨N,mem,rfl⟩,mem_range.mpr ?_⟩
      change N.minFac/8-2^1020<2^1020
      have limits := bounds mem
      omega
    · intro N n M m equal
      have same : primeFactorSum N=primeFactorSum M := congrArg Prod.fst equal
      have idx := congrArg (Prod.snd (α:=ℕ) (β:=ℕ)) equal
      change N.minFac/8-2^1020=M.minFac/8-2^1020 at idx
      obtain ⟨lo,_,cls⟩ := bounds n
      obtain ⟨lo',_,cls'⟩ := bounds m
      have small : N.minFac=M.minFac := by omega
      have large : N/N.minFac=M/M.minFac := by unfold primeFactorSum at same; omega
      calc N = (N/N.minFac)*N.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd _)).symm
           _ = (M/M.minFac)*M.minFac := by rw [large,small]
           _ = M := Nat.div_mul_cancel (Nat.minFac_dvd _)
  simpa only [card_product,card_range] using box

/-- A transcript shared by more than 2^(e+1020) products in one class has
more than 2^e distinct true factor sums among those products. -/
theorem many_factor_sums {L S : Finset ℕ} {a e : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7)
    (sites : ∀ l∈L,l.Prime) (sub : S⊆matchingProducts L a) (many : 2^(e+1020)<S.card) :
    2^e < (S.image primeFactorSum).card := by
  rw [pow_add] at many
  by_contra! few
  exact (not_le.mpr many) ((factor_sum_count ha sites sub).trans (Nat.mul_le_mul_right _ few))

/-- One common 32-bit transcript already occurs across more than 2^670
distinct true factor sums in each common prime class. -/
theorem distinct_sums_32 (bm : PrimeResidueRealization.BMOR) {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    ∃ S : Finset ℕ, S⊆matchingProducts ∅ a ∧ 2^1690<S.card ∧
      2^670<(S.image primeFactorSum).card ∧ ∃ w : Word, ∀ N∈S, Represents N w := by
  obtain ⟨S,sub,many,common⟩ := no_sites bm ha
  exact ⟨S,sub,many,many_factor_sums ha (by simp) sub many,common⟩

/-- The two actual native Bernoulli readings modulo 2^32 agree at every half-order. -/
def SameReadings (N M : ℕ) : Prop := ∀ v,
    values 4 N c4 v-values 4 M c4 v∈multiples 32 ∧
    values 8 N c8 v-values 8 M c8 v∈multiples 32

/-- The 235-bit paired grid encoding gives a stronger population bound.
The same family shares all the selected Euler tests and both sequences
at every even order. -/
theorem fixed_sites_235 (bm : PrimeResidueRealization.BMOR) {L : Finset ℕ} {a : ℕ}
    (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) (sites : ∀ l∈L,l.Prime) (budget : L.card≤995) :
    ∃ S : Finset ℕ, S⊆matchingProducts L a ∧ 2^(1759-L.card)<S.card ∧
      ∀ N∈S, ∀ M∈S, SameReadings N M := by
  let Fits (N : ℕ) (w : PairedGridEncoding.Word) :=
    PairedGridEncoding.Represents w (values 4 N c4) (values 8 N c8)
  have cover (N : ℕ) (h : N∈matchingProducts L a) : ∃ w, Fits N w := by
    obtain ⟨one,ns⟩ := eligible sites ha h
    exact QuadraticMomentGridRecurrence.encode_235 one ns
  obtain ⟨S,sub,many,w,shared⟩ := code_fiber Fits bm ha budget (by omega : 235+L.card≤1994)
    PairedGridEncoding.word_count.2.2.le cover
  refine ⟨S,sub,many,?_⟩
  intro N n M m
  obtain ⟨nOne,nNS⟩ := eligible sites ha (sub n)
  obtain ⟨mOne,mNS⟩ := eligible sites ha (sub m)
  exact PairedGridEncoding.determines (QuadraticMomentGridRecurrence.recurs_32 nOne nNS)
    (QuadraticMomentGridRecurrence.recurs_32 mOne mNS) (shared N n) (shared M m)

/-- Without prescribed Euler sites, one complete pair of 32-bit sequences
in each prime class occurs across more than 2^739 distinct exact factor sums. -/
theorem distinct_sums_235 (bm : PrimeResidueRealization.BMOR) {a : ℕ} (ha : a=1 ∨ a=3 ∨ a=5 ∨ a=7) :
    ∃ S : Finset ℕ, S⊆matchingProducts ∅ a ∧ 2^1759<S.card ∧
      2^739<(S.image primeFactorSum).card ∧ ∀ N∈S, ∀ M∈S, SameReadings N M := by
  obtain ⟨S,sub,many,common⟩ := fixed_sites_235 (L:=∅) bm ha (by simp) (by simp)
  simp only [card_empty,Nat.sub_zero] at many
  exact ⟨S,sub,many,many_factor_sums ha (by simp) sub many,common⟩

end

end PrimeFactors.EvenMomentTranscriptPopulation
