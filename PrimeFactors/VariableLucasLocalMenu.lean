import PrimeFactors.VariableLucasMenu
import PrimeFactors.NeighborRadixPopulation

/-! # Population count when just one prime divides the ordinary Lucas term

At a fixed small common index g the divisible prime is a large divisor
of U_g. The partner lies in one of two progressions modulo g. -/
namespace PrimeFactors.VariableLucasLocalMenu

open Finset MixedPrefixSample VariableLucasRank VariableLucasMenu
open scoped Classical
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private mem_primes from PrimeFactors.MixedPrefixSample
open private largeDivisors divisor_budget from PrimeFactors.RationalFermatPassPopulation
open private lifts lifts_card mem_lifts from PrimeFactors.NeighborRadixPopulation
open private pool pool_size mem_pool index_bounds from PrimeFactors.VariableLucasMenu

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The factor-aware common index is exact even at one chosen prime.
Neither a hit nor a miss at the partner is assumed. -/
theorem local_iff (P Q : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (po : 2<p)
    (pn : (Q:ZMod p)≠0) (pd : (discriminant P Q:ZMod p)≠0) (qd : (discriminant P Q:ZMod q)≠0) :
    p∣term P Q (VariableLucasRank.index (discriminant P Q) (p*q)) ↔ p∣term P Q
      ((VariableLucasRank.index (discriminant P Q) p).gcd (VariableLucasRank.index (discriminant P Q) q)) := by
  obtain ⟨r,rp,criterion⟩:=local_rank P Q pp po pn pd
  rw [criterion,criterion]
  exact ⟨fun h=>Nat.dvd_gcd rp (transfer _ pp qp pd qd rp h),fun h=>h.trans (common_dvd_index _ pp qp pd qd)⟩

/-- A sorted prime pair counts once when either true prime divides the term
for at least one menu entry. Full passes also belong to this set. -/
noncomputable def localHits (M : Finset Parameters) := eligible.filter fun z =>
  ∃s∈M, let v:=term s.1 s.2 (VariableLucasRank.index (discriminant s.1 s.2) (z.1*z.2))
        z.1∣v ∨ z.2∣v

private theorem mem_hits {M : Finset Parameters} {z : ℕ×ℕ} : z∈localHits M ↔ z∈eligible ∧
    ∃s∈M,z.1∣term s.1 s.2 (VariableLucasRank.index (discriminant s.1 s.2) (z.1*z.2)) ∨
      z.2∣term s.1 s.2 (VariableLucasRank.index (discriminant s.1 s.2) (z.1*z.2)) := mem_filter

attribute [local irreducible] localHits eligible primes pool

private def slots (j : ℕ) := (X-1)/j+1

private theorem span {j : ℕ} (jp : 0<j) : X≤slots j*j ∧ slots j*j≤X+j := by
  have x : 0<X:=by decide +kernel
  have h:=Nat.mod_add_div (X-1) j
  have m:=Nat.mod_lt (X-1) jp
  dsimp only [slots];rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm ((X-1)/j)]
  omega

private noncomputable def partners (j : ℕ) := lifts X j (slots j) 1 ∪ lifts X j (slots j) (-1)

private theorem partner {q j : ℕ} (qm : q∈primes) (D : ℤ) (jp : 0<j) (div : j∣VariableLucasRank.index D q) :
    q∈partners j := by
  obtain ⟨⟨lo,hi⟩,pr⟩:=mem_primes.mp qm
  rw [←Int.natCast_dvd_natCast,index] at div
  split at div
  · apply mem_union_left;apply mem_lifts jp lo hi (span jp).1
    rwa [Int.modEq_iff_dvd,←Int.natCast_one,←Nat.cast_sub (by have:=pr.pos;omega)]
  · apply mem_union_right;apply mem_lifts jp lo hi (span jp).1
    rwa [Int.modEq_iff_dvd,sub_neg_eq_add,←Int.natCast_one,←Nat.cast_add]

private def sorted (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)

private noncomputable def cells (s : Parameters) (j : ℕ) :=
  ((largeDivisors (term s.1 s.2 j)) ×ˢ partners j).image sorted

private theorem cells_card {s : Parameters} {b j T : ℕ} (jp : 0<j) (jt : j≤T)
    (pc : |s.1|≤(2:ℤ)^b) (qc : |s.2|≤(2:ℤ)^b) (pos : 0<term s.1 s.2 j) :
    (cells s j).card≤2*(b+1)*(X+T)/1023 := by
  have budget : (largeDivisors (term s.1 s.2 j)).card≤((b+1)*j)/1023 := by
    simpa only [pow_one,one_pow,Nat.add_sub_cancel,mul_one] using
      (divisor_budget (a:=term s.1 s.2 j+1) (b:=1) (B:=(b+1)*j) (e:=1) (by decide)
        (by omega) (VariableLucasGrowth.bound pc qc jp) (by decide))
  have pack := (Nat.le_div_iff_mul_le (by decide : 0<1023)).mp budget
  have opts : (partners j).card≤2*slots j := (card_union_le ..).trans (by
    rw [two_mul];exact Nat.add_le_add (lifts_card ..) (lifts_card ..))
  have bound : (cells s j).card≤(largeDivisors (term s.1 s.2 j)).card*(2*slots j) :=
    card_image_le.trans (by rw [card_product];exact Nat.mul_le_mul_left _ opts)
  apply (Nat.le_div_iff_mul_le (by decide : 0<1023)).mpr
  calc _ ≤ ((largeDivisors (term s.1 s.2 j)).card*1023)*(2*slots j) := by
         simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right 1023 bound
       _ ≤ ((b+1)*j)*(2*slots j) := Nat.mul_le_mul_right _ pack
       _ = (2*(b+1))*(slots j*j) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ ((span jp).2.trans (Nat.add_le_add_left jt X))

private theorem even_index {p : ℕ} (pm : p∈primes) (D : ℤ) : 2∣VariableLucasRank.index D p := by
  obtain ⟨lo,_,pp⟩:=prime_props pm
  have three : 3<X:=by decide +kernel
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  unfold VariableLucasRank.index;split <;> omega

/-- Both possible local hits share the same pool of large signed-neighbor
gcds. At small g the cost of the term's divisors grows linearly with g,
while the partner count falls inversely with g. -/
theorem split {M : Finset Parameters} {b T : ℕ} (tp : 0<T)
    (height : ∀s∈M, |s.1|≤(2:ℤ)^b ∧ |s.2|≤(2:ℤ)^b)
    (positive : ∀s∈M,∀j,0<j → 0<term s.1 s.2 j)
    (valid : ∀s∈M,∀p∈primes,(s.2:ZMod p)≠0 ∧ (discriminant s.1 s.2:ZMod p)≠0) :
    T*(localHits M).card ≤ T*(M.card*((T/2)*(2*(b+1)*(X+T)/1023)))+4*(2*X)^2 := by
  let bucket (s : Parameters) := (Icc 1 (T/2)).biUnion fun i=>cells s (2*i)
  let small:=M.biUnion bucket
  have sub : localHits M ⊆ small ∪ pool T := by
    intro z hz;obtain ⟨eligiblePair,s,hs,test⟩:=mem_hits.mp hz
    obtain ⟨pm,qm,lt⟩:=eligible_props eligiblePair
    let D:=discriminant s.1 s.2
    let g:=(VariableLucasRank.index D z.1).gcd (VariableLucasRank.index D z.2)
    by_cases cap : g≤T
    · have gp : 0<g := Nat.gcd_pos_of_pos_left _ (index_bounds D pm).1
      have even : 2∣g := Nat.dvd_gcd (even_index pm D) (even_index qm D)
      obtain ⟨i,hi⟩:=even
      apply mem_union_left
      refine mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
      rw [←hi]
      have one {p q : ℕ} (pMem : p∈primes) (qMem : q∈primes)
          (geq : g=(VariableLucasRank.index D p).gcd (VariableLucasRank.index D q))
          (hit : p∣term s.1 s.2 (VariableLucasRank.index D (p*q))) :
          (p,q)∈largeDivisors (term s.1 s.2 g) ×ˢ partners g := by
        obtain ⟨pl,_,pp⟩:=prime_props pMem
        obtain ⟨_,_,qp⟩:=prime_props qMem
        have big : 2<X := by decide +kernel
        have div:= (local_iff s.1 s.2 pp qp (by omega) (valid s hs p pMem).1
          (valid s hs p pMem).2 (valid s hs q qMem).2).mp hit
        rw [←geq] at div
        exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,div,(positive s hs g gp).ne'⟩,by omega⟩,
          partner qMem D gp (geq ▸ Nat.gcd_dvd_right ..)⟩
      rcases test with left|right
      · exact mem_image.mpr ⟨_,one pm qm rfl left,Prod.ext (min_eq_left lt.le) (max_eq_right lt.le)⟩
      · rw [mul_comm] at right
        exact mem_image.mpr ⟨_,one qm pm (Nat.gcd_comm ..) right,Prod.ext (min_eq_right lt.le) (max_eq_left lt.le)⟩
    · exact mem_union_right _ (mem_pool (T:=T) D pm qm (lt_of_not_ge cap))
  have cap : small.card≤M.card*((T/2)*(2*(b+1)*(X+T)/1023)) := by
    apply card_biUnion_le_card_mul;intro s hs
    have single (i) (hi : i∈Icc 1 (T/2)) : (cells s (2*i)).card≤2*(b+1)*(X+T)/1023 := by
      obtain ⟨lo,hi⟩:=mem_Icc.mp hi
      exact cells_card (by omega) (by omega) (height s hs).1 (height s hs).2 (positive s hs _ (by omega))
    exact (card_biUnion_le_card_mul _ _ _ single).trans_eq (by simp [Nat.card_Icc])
  have total := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right cap _))
  exact (Nat.mul_le_mul_left T total).trans (by rw [Nat.mul_add];exact Nat.add_le_add_left (pool_size tp) _)

end PrimeFactors.VariableLucasLocalMenu
