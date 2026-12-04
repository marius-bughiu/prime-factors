import PrimeFactors.PascalValuationBlocks
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.Polynomial.Expand

/-! The reduced denominator of the periodic indicator of the unit columns
in Pascal row N−1, over the rationals. -/
namespace PrimeFactors.PascalMaskDenominator

open Finset Polynomial
open scoped Polynomial

/-- Polynomial whose coefficients are the zero-one indicator of a finite set. -/
noncomputable def word (S : Finset ℕ) : ℚ[X] := ∑ i ∈ S, X^i

private theorem coeff_word (S : Finset ℕ) (j : ℕ) :
    (word S).coeff j = if j∈S then 1 else 0 := by
  classical
  simp [word, finset_sum_coeff, coeff_X_pow]

private theorem eval_word (S : Finset ℕ) : (word S).eval 1 = S.card := by
  simp [word, Polynomial.eval_finset_sum]

/-- Every nonempty proper indicator of a prime-length word is coprime to
the cyclotomic polynomial. All coefficients of that polynomial are equal. -/
theorem short_coprime {q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (sub : S ⊆ range q) (on : S.Nonempty) (off : ∃ j<q, j∉S) :
    IsCoprime (cyclotomic q ℚ) (word S) := by
  classical
  letI : Fact q.Prime := ⟨hq⟩
  apply (cyclotomic.irreducible_rat hq.pos).coprime_iff_not_dvd.mpr
  rintro ⟨f, eq⟩
  obtain ⟨i, hi⟩ := on
  obtain ⟨j, js, hj⟩ := off
  have wn : word S ≠ 0 := by
    intro z
    have := coeff_word S i
    simp [hi,z] at this
  have fn : f ≠ 0 := fun h => wn (by simp [eq,h])
  have deg : (word S).natDegree ≤ q-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have : k∉S := fun ks => by have := mem_range.mp (sub ks); omega
    simp [coeff_word,this]
  rw [eq,natDegree_mul (cyclotomic_ne_zero q ℚ) fn,natDegree_cyclotomic,
    Nat.totient_prime hq] at deg
  have con := eq_C_of_natDegree_eq_zero (p:=f) (by omega)
  have read (k : ℕ) (ks : k<q) :
      (word S).coeff k = f.coeff 0 := by
    conv_lhs => rw [eq,con,coeff_mul_C,cyclotomic_prime]
    change (word (range q)).coeff k * f.coeff 0=_
    simp [coeff_word,ks]
  have yes := read i (mem_range.mp (sub hi))
  have no := read j js
  simp [coeff_word,hi,hj] at yes no
  linarith

/-- The denominator after cancellation for a word of q entries repeated
p times per entry and then repeated periodically. -/
noncomputable def denominator (p q : ℕ) : ℚ[X] :=
  (X-1) * expand ℚ p (cyclotomic q ℚ)

theorem reduced {p q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (sub : S ⊆ range q) (on : S.Nonempty) (off : ∃ j<q, j∉S) :
    IsCoprime (denominator p q) (expand ℚ p (word S)) := by
  have rep := (short_coprime hq sub on off).map (expand ℚ p).toRingHom
  apply IsCoprime.mul_left _ rep
  have irre : Irreducible ((X:ℚ[X])-1) := by simpa using irreducible_X_sub_C (1:ℚ)
  apply irre.coprime_iff_not_dvd.mpr
  rw [← C_1, dvd_iff_isRoot, IsRoot.def]
  change (expand ℚ p (word S)).eval 1 ≠ 0
  rw [expand_eq_comp_X_pow, eval_comp]
  simp [eval_word,on.ne_empty]

theorem denominator_degree {p q : ℕ} (hp : 0<p) (hq : q.Prime) :
    (denominator p q).natDegree = p*q-p+1 := by
  have cn := (expand_injective hp).ne (cyclotomic_ne_zero q ℚ)
  have xn : (X:ℚ[X])-1 ≠ 0 := by simpa using (irreducible_X_sub_C (1:ℚ)).ne_zero
  rw [denominator,natDegree_mul xn (by simpa using cn),natDegree_expand,
    natDegree_cyclotomic,Nat.totient_prime hq]
  simp only [← C_1, natDegree_X_sub_C]
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm q p]
  omega

private theorem original_denominator {p q : ℕ} (hq : q.Prime) :
    word (range p) * denominator p q = X^(p*q)-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have eq := congrArg (expand ℚ p) (cyclotomic_prime_mul_X_sub_one ℚ q)
  simp only [map_mul,map_sub,map_one,map_pow,expand_X,←pow_mul] at eq
  rw [denominator,←mul_assoc]
  change ((∑ i ∈ range p, (X:ℚ[X])^i)*(X-1)) * _=_
  rw [geom_sum_mul,mul_comm,eq]

/-- A rational generating-function representation has precisely the
multiples of the reduced denominator as its possible denominators. -/
theorem allowed {p q : ℕ} (hp : 0<p) (hq : q.Prime) {S : Finset ℕ}
    (sub : S ⊆ range q) (on : S.Nonempty) (off : ∃ j<q, j∉S) (V : ℚ[X]) :
    (∃ U : ℚ[X], (word (range p)*expand ℚ p (word S))*V=(X^(p*q)-1)*U) ↔
      denominator p q ∣ V := by
  have gn : word (range p) ≠ 0 := by
    intro z
    have := coeff_word (range p) 0
    simp [hp,z] at this
  rw [←original_denominator (p:=p) hq]
  constructor
  · rintro ⟨U,eq⟩
    rw [mul_assoc,mul_assoc] at eq
    exact (reduced hq sub on off).dvd_of_dvd_mul_left ⟨U,mul_left_cancel₀ gn eq⟩
  · rintro ⟨W,rfl⟩
    refine ⟨expand ℚ p (word S)*W,?_⟩
    ring

private noncomputable def blocks (p q : ℕ) := (range q).filter (fun j => ¬ p ∣ (q-1).choose j)

private theorem units_at {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (valid : k<p*q) :
    ((p*q-1).choose k).Coprime (p*q) ↔ ¬p ∣ (q-1).choose (k/p) := by
  have miss := (hq.coprime_iff_not_dvd.mpr (NodalPascalSpectrum.larger_misses hq hp.pos lt valid)).symm
  rw [Nat.coprime_mul_iff_right,and_iff_left miss,Nat.coprime_comm,hp.coprime_iff_not_dvd,
    NodalPascalSpectrum.digit hp hq.pos]

private theorem live_blocks {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    (blocks p q).Nonempty ∧ ∃ j<q, j∉blocks p q := by
  have rs : 0<q%p := Nat.pos_of_ne_zero (fun e =>
    ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e)).not_lt lt)
  have rp := Nat.mod_lt q hp.pos
  have rep : q=p*(q/p)+q%p := by rw [Nat.add_comm,Nat.mod_add_div]
  have h := (PascalValuationBlocks.first hp lt rep rs rp).2.1
  rw [NodalPascalSpectrum.digit hp hq.pos,Nat.mul_div_cancel_left _ hp.pos] at h
  exact ⟨⟨0,by simp [blocks,hq.pos,hp.not_dvd_one]⟩,q%p,rp.trans lt,by simp [blocks,h]⟩

/-- Every selected quotient has exactly p possible remainders in the
product-defined Pascal unit word. -/
theorem period_word {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    word (PascalValuationBlocks.units (p*q)) =
      word (range p)*expand ℚ p (word (blocks p q)) := by
  classical
  let S := blocks p q
  have box : word (PascalValuationBlocks.units (p*q)) =
      ∑ z ∈ range p ×ˢ S, (X:ℚ[X])^(z.1+p*z.2) := by
    unfold word
    apply sum_bij' (fun k _ => (k%p,k/p)) (fun z _ => z.1+p*z.2)
    · intro k hk
      obtain ⟨valid, unit⟩ := mem_filter.mp hk
      have bound := mem_range.mp valid
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),
        mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [Nat.mul_comm] using bound)),
        (units_at hp hq lt bound).mp unit⟩⟩
    · rintro ⟨i,j⟩ hz
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      obtain ⟨js,unit⟩ := mem_filter.mp hj
      have il := mem_range.mp hi
      have upper := Nat.mul_le_mul_left p (show j+1≤q from mem_range.mp js)
      rw [Nat.mul_add,Nat.mul_one] at upper
      have bound : i+p*j<p*q := by omega
      have div : (i+p*j)/p=j := by rw [Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt il,zero_add]
      exact mem_filter.mpr ⟨mem_range.mpr bound,(units_at hp hq lt bound).mpr (by rwa [div])⟩
    · intro k _
      exact Nat.mod_add_div k p
    · rintro ⟨i,j⟩ hz
      have il := mem_range.mp (mem_product.mp hz).1
      apply Prod.ext
      · exact (Nat.add_mul_mod_self_left i p j).trans (Nat.mod_eq_of_lt il)
      · rw [Nat.add_mul_div_left _ _ hp.pos,Nat.div_eq_of_lt il,zero_add]
    · intro k _
      simp [Nat.mod_add_div]
  rw [box,sum_product,word,word,map_sum]
  simp only [map_pow,expand_X,Finset.sum_mul,Finset.mul_sum,← pow_mul,←pow_add,S]
  exact sum_comm

/-- A rational polynomial annihilates the repeated Pascal unit
mask cyclically exactly when it is a multiple of this explicit polynomial. -/
theorem pascal_annihilator {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (V : ℚ[X]) :
    X^(p*q)-1 ∣ word (PascalValuationBlocks.units (p*q))*V ↔ denominator p q ∣ V := by
  rw [period_word hp hq lt]
  obtain ⟨on,off⟩ := live_blocks hp hq lt
  exact allowed hp.pos hq (filter_subset _ _) on off V

/-- The least possible degree of a nonzero cyclic annihilator over ℚ. -/
theorem least_order {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    IsLeast {d : ℕ | ∃ V : ℚ[X], V≠0 ∧ V.natDegree=d ∧
      X^(p*q)-1 ∣ word (PascalValuationBlocks.units (p*q))*V} (p*q-p+1) := by
  have deg := denominator_degree hp.pos hq
  have dn : denominator p q ≠ 0 := by
    intro eq
    rw [eq,natDegree_zero] at deg
    omega
  refine ⟨⟨denominator p q,dn,deg,(pascal_annihilator hp hq lt _).mpr dvd_rfl⟩,?_⟩
  rintro _ ⟨V,vn,rfl,dv⟩
  rw [←deg]
  exact natDegree_le_of_dvd ((pascal_annihilator hp hq lt _).mp dv) vn

end PrimeFactors.PascalMaskDenominator
