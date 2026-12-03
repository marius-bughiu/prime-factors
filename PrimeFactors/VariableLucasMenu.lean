import PrimeFactors.VariableLucasGrowth
import PrimeFactors.TraceThreeLucasPopulation

/-! Any menu of bounded ordinary Lucas tests shares a single tail of
large common divisors of signed prime neighbors. -/
namespace PrimeFactors.VariableLucasMenu

open Finset MixedPrefixSample VariableLucasRank
open scoped Classical
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open private largeDivisors divisor_budget from PrimeFactors.RationalFermatPassPopulation
open private rawBox restorePair mem_rawBox raw_tail from PrimeFactors.TraceThreeLucasPopulation

set_option exponentiation.threshold 8192

abbrev Parameters := ℤ×ℤ

/-- Count a full-size product once if any allowed pair of parameters passes. -/
noncomputable def hits (M : Finset Parameters) := eligible.filter fun z =>
  ∃s∈M, z.1*z.2∣term s.1 s.2 (VariableLucasRank.index (discriminant s.1 s.2) (z.1*z.2))

private theorem mem_hits {M : Finset Parameters} {z : ℕ×ℕ} : z∈hits M ↔ z∈eligible ∧
    ∃s∈M, z.1*z.2∣term s.1 s.2 (VariableLucasRank.index (discriminant s.1 s.2) (z.1*z.2)) := mem_filter

attribute [local irreducible] hits MixedPrefixSample.eligible MixedPrefixSample.primes rawBox restorePair

private noncomputable def pool (T : ℕ) := (rawBox (2*X) T).biUnion restorePair

private theorem pool_size {T : ℕ} (tp : 0<T) : T*(pool T).card≤4*(2*X)^2 := by
  have cap (z : ℕ×ℕ) (_ : z∈rawBox (2*X) T) : (restorePair z).card≤4 := by
    simp only [restorePair,card_product]
    exact Nat.mul_le_mul (card_le_two) (card_le_two)
  have size := card_biUnion_le_card_mul _ _ 4 cap
  have tail : T*(rawBox (2*X) T).card≤(2*X)^2 := by
    simpa only [rawBox] using raw_tail T (2*X) tp
  calc _ ≤ T*((rawBox (2*X) T).card*4) := Nat.mul_le_mul_left T size
       _ = 4*(T*(rawBox (2*X) T).card) := by ring
       _ ≤ _ := Nat.mul_le_mul_left 4 tail

private theorem index_bounds (D : ℤ) {p : ℕ} (hp : p∈primes) :
    0<VariableLucasRank.index D p ∧ VariableLucasRank.index D p≤2*X ∧
    p∈({VariableLucasRank.index D p+1,VariableLucasRank.index D p-1}:Finset ℕ) := by
  obtain ⟨⟨lo,hi⟩,_⟩ := mem_primes.mp hp
  have big : 2<X := by decide +kernel
  simp only [mem_insert,mem_singleton,VariableLucasRank.index]
  split <;> omega

private theorem mem_pool {T p q : ℕ} (D : ℤ) (pm : p∈primes) (qm : q∈primes)
    (over : T<(VariableLucasRank.index D p).gcd (VariableLucasRank.index D q)) : (p,q)∈pool T := by
  obtain ⟨pl,pu,pn⟩ := index_bounds D pm
  obtain ⟨ql,qu,qn⟩ := index_bounds D qm
  unfold pool
  refine mem_biUnion.mpr ⟨(VariableLucasRank.index D p,VariableLucasRank.index D q),mem_rawBox ⟨pl,pu⟩ ⟨ql,qu⟩ over,?_⟩
  unfold restorePair
  exact mem_product.mpr ⟨pn,qn⟩

private noncomputable def smallTerms (s : Parameters) (T : ℕ) := (Icc 1 T).biUnion fun j =>
  largeDivisors (term s.1 s.2 j) ×ˢ largeDivisors (term s.1 s.2 j)

private theorem small_size {s : Parameters} {b : ℕ} (T : ℕ) (pc : |s.1|≤(2:ℤ)^b) (qc : |s.2|≤(2:ℤ)^b)
    (positive : ∀j,0<j → 0<term s.1 s.2 j) :
    (smallTerms s T).card≤T*(((b+1)*T)/1023)^2 := by
  have single (j : ℕ) (hj : j∈Icc 1 T) :
      (largeDivisors (term s.1 s.2 j) ×ˢ largeDivisors (term s.1 s.2 j)).card≤(((b+1)*T)/1023)^2 := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    have budget : (largeDivisors (term s.1 s.2 j)).card≤((b+1)*j)/1023 := by
      have pos := positive j lo
      simpa only [pow_one,one_pow,Nat.add_sub_cancel,mul_one] using
        (divisor_budget (a:=term s.1 s.2 j+1) (b:=1) (B:=(b+1)*j) (e:=1) (by decide)
          (by omega) (VariableLucasGrowth.bound pc qc lo) (by decide))
    rw [card_product,←sq]
    exact Nat.pow_le_pow_left (budget.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ hi))) 2
  exact (card_biUnion_le_card_mul _ _ _ single).trans_eq (by simp [Nat.card_Icc])

/-- Separate the menu cost for small indices from the four possible signed
neighbors for large common indices. The latter cost is paid only once. -/
theorem split {M : Finset Parameters} {b T : ℕ} (tp : 0<T)
    (height : ∀s∈M, |s.1|≤(2:ℤ)^b ∧ |s.2|≤(2:ℤ)^b)
    (positive : ∀s∈M, ∀j,0<j → 0<term s.1 s.2 j)
    (valid : ∀s∈M, ∀p∈primes, (s.2:ZMod p)≠0 ∧ (discriminant s.1 s.2:ZMod p)≠0) :
    T*(hits M).card ≤ T*(M.card*(T*(((b+1)*T)/1023)^2))+4*(2*X)^2 := by
  let small:=M.biUnion (fun s=>smallTerms s T)
  have sub : hits M ⊆ small ∪ pool T := by
    intro z hz
    obtain ⟨elig,s,hs,test⟩ := mem_hits.mp hz
    obtain ⟨pm,qm,lt⟩ := eligible_props elig
    obtain ⟨pl,_,pp⟩ := prime_props pm
    obtain ⟨ql,_,qp⟩ := prime_props qm
    have two : 2<X := by decide +kernel
    let D:=discriminant s.1 s.2
    let j:=(VariableLucasRank.index D z.1).gcd (VariableLucasRank.index D z.2)
    by_cases cap : j≤T
    · have jp : 0<j := Nat.gcd_pos_of_pos_left _ (index_bounds D pm).1
      have vp := valid s hs z.1 pm
      have vq := valid s hs z.2 qm
      have div := common_term s.1 s.2 pp qp lt.ne (by omega) (by omega) vp.1 vq.1 vp.2 vq.2 test
      have nz := (positive s hs j jp).ne'
      apply mem_union_left
      refine mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jp,cap⟩,mem_product.mpr ⟨?_,?_⟩⟩⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_mul_right ..).trans div,nz⟩,by omega⟩
      · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,(dvd_mul_left ..).trans div,nz⟩,by omega⟩
    · exact mem_union_right _ (mem_pool D pm qm (lt_of_not_ge cap))
  have card : small.card≤M.card*(T*(((b+1)*T)/1023)^2) := card_biUnion_le_card_mul _ _ _ (fun s hs=>
    small_size T (height s hs).1 (height s hs).2 (positive s hs))
  have total := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right card _))
  exact (Nat.mul_le_mul_left T total).trans (by rw [Nat.mul_add];exact Nat.add_le_add_left (pool_size tp) _)

end PrimeFactors.VariableLucasMenu
