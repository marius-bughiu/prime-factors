import PrimeFactors.OddGridHarmonics
import PrimeFactors.SampledSieve
import Mathlib.Tactic

/-! # The number of competitors with a short additive relation

At a fixed true pair and a fixed product, choosing a competing first ending
determines its partner. A short relation then makes that first ending a root
of one quadratic. All counts below concern endings at the given width. -/

namespace PrimeFactors.OddGridHarmonicExceptions

open Finset OddGridHarmonics
open scoped Classical

private theorem card_harmonics {R : ℕ} (odd : Odd R) : (harmonics R).card ≤ R+1 := by
  let f (t : ℕ) : ℤ := -(R:ℤ)+2*(t:ℤ)
  have covers : harmonics R ⊆ (range (R+1)).image f := by
    intro i hi
    have ⟨le,io⟩:=mem_harmonics.mp hi
    obtain ⟨z,hz⟩:=io
    obtain ⟨w,hw⟩:=odd
    have nonneg : 0 ≤ i+R := by omega
    let x := (i+R).toNat/2
    have cast : ((i+R).toNat:ℤ)=i+R := Int.toNat_of_nonneg nonneg
    have xi : 2*(x:ℤ)=i+R := by dsimp only [x]; omega
    refine mem_image.mpr ⟨x,mem_range.mpr (by omega),?_⟩
    dsimp [f]; omega
  exact (card_le_card covers).trans (card_image_le.trans_eq (card_range _))

private theorem coeff_ne {R l : ℕ} (small : R<l) {i : ℤ} (hi : i∈harmonics R) : (i:ZMod l)≠0 := by
  intro zero
  have ⟨le,io⟩:=mem_harmonics.mp hi
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  have bound : |i|<(l:ℤ) := abs_lt.mpr ⟨by omega,by omega⟩
  have z:=Int.eq_zero_of_abs_lt_dvd dv bound
  obtain ⟨k,hk⟩:=io
  omega

private theorem at_most_two {F : Type*} [Field F] [Fintype F] [DecidableEq F] (A B C : F) (nz : A≠0) :
    (univ.filter (fun x : F => A*x^2+B*x+C=0)).card≤2 := by
  classical
  let S:=univ.filter (fun x : F => A*x^2+B*x+C=0)
  by_cases existsRoot : S.Nonempty
  · obtain ⟨y,hy⟩:=existsRoot
    have fy:= (mem_filter.mp hy).2
    have incl : S⊆{y,-B/A-y} := by
      intro x hx
      have fx: A*x^2+B*x+C=0 := (mem_filter.mp hx).2
      have both : (x-y)*(A*(x+y)+B)=0 := by linear_combination fx-fy
      rcases mul_eq_zero.mp both with eq|other
      · simp [(sub_eq_zero.mp eq)]
      · have val : x+y= -B/A := (eq_div_iff nz).mpr (by linear_combination other)
        simp [show x= -B/A-y by linear_combination val]
    exact (card_le_card incl).trans (card_insert_le .. |>.trans (by simp))
  · change S.card≤2
    rw [not_nonempty_iff_eq_empty.mp existsRoot,card_empty]; decide

/-- A nonzero quadratic, including the linear and nonzero constant
degeneracies, has at most two roots in a finite field. -/
theorem quadratic_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F] (A B C : F)
    (nonzero : A≠0 ∨ B≠0 ∨ C≠0) :
    (univ.filter (fun x : F => A*x^2+B*x+C=0)).card≤2 := by
  classical
  by_cases a : A=0
  · subst A
    by_cases b : B=0
    · have c : C≠0 := by tauto
      simp [b,c]
    · have subset : (univ.filter (fun x : F => 0*x^2+B*x+C=0))⊆{-C/B} := by
        intro x hx
        have h: 0*x^2+B*x+C=0 := (mem_filter.mp hx).2
        apply mem_singleton.mpr
        exact (eq_div_iff b).mpr (by linear_combination h)
      exact (card_le_card subset).trans (by simp)
  · exact at_most_two A B C a

/-- Each relation in a finite list compares a first ending and its
product-determined partner with a constant. If at least one of the two
ending coefficients is nonzero, at most two endings satisfy that relation. -/
theorem linear_family {F I : Type*} [Field F] [Fintype F] [DecidableEq F] (T : Finset I)
    (u v w : I→F) (r : F) (rn : r≠0) (valid : ∀ i∈T, u i≠0 ∨ w i≠0)
    (S : Finset F) (cover : ∀x∈S, x≠0 ∧ ∃i∈T, u i*x+v i+w i*(r/x)=0) :
    S.card≤2*T.card := by
  classical
  let roots (i : I) := univ.filter fun x : F => u i*x^2+v i*x+w i*r=0
  have incl : S⊆T.biUnion roots := by
    intro x hx
    obtain ⟨nz,i,hi,eq⟩:=cover x hx
    apply mem_biUnion.mpr
    refine ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change u i*x^2+v i*x+w i*r=0
    field_simp [nz] at eq
    linear_combination eq
  have atMost (i : I) (hi : i∈T) : (roots i).card≤2 := by
    apply quadratic_bound
    rcases valid i hi with a|c
    · exact Or.inl a
    · exact Or.inr (Or.inr (mul_ne_zero c rn))
  exact (card_le_card incl).trans ((card_biUnion_le_card_mul T roots 2 atMost).trans_eq (Nat.mul_comm ..))

/-- All competing first remainders for which the short-harmonic condition
fails. The field value zero is excluded because factor endings are units. -/
noncomputable def exceptional {l : ℕ} [Fact l.Prime] (R : ℕ) (a b : ZMod l) :=
  univ.filter (fun c : ZMod l => c≠0 ∧ ¬NoRelation R a b c (a*b/c))

/-- Each ordered coefficient quadruple gives at most two possible first remainders.
The estimate is uniform in the true pair, its public product and the prime width. -/
theorem card_exceptional {l R : ℕ} [Fact l.Prime] (small : R<l) (odd : Odd R) (a b : ZMod l) :
    (exceptional R a b).card≤2*(R+1)^4 := by
  classical
  let H:=harmonics R
  let Q:=H ×ˢ (H ×ˢ (H ×ˢ H))
  let roots (v : ℤ×ℤ×ℤ×ℤ) := univ.filter (fun c : ZMod l =>
    (v.2.2.1:ZMod l)*c^2+((v.1:ZMod l)*a+(v.2.1:ZMod l)*b)*c+(v.2.2.2:ZMod l)*(a*b)=0)
  have cover : exceptional R a b ⊆ Q.biUnion roots := by
    intro c inS
    obtain ⟨nz,h⟩ := (mem_filter.mp inS).2
    unfold NoRelation at h
    push_neg at h
    obtain ⟨i,j,k,m,hi,hj,hk,hm,eq⟩:=h
    apply mem_biUnion.mpr
    refine ⟨(i,j,k,m),?_,?_⟩
    · exact mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,mem_product.mpr ⟨hk,hm⟩⟩⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (k:ZMod l)*c^2+((i:ZMod l)*a+(j:ZMod l)*b)*c+(m:ZMod l)*(a*b)=0
      field_simp [nz] at eq
      linear_combination eq
  have each (v) (hv : v∈Q) : (roots v).card≤2 := by
    have hk: v.2.2.1∈harmonics R := (mem_product.mp (mem_product.mp (mem_product.mp hv).2).2).1
    exact at_most_two _ _ _ (coeff_ne small hk)
  calc
    _ ≤ Q.card*2 := (card_le_card cover).trans (card_biUnion_le_card_mul Q roots 2 each)
    _ = 2*H.card^4 := by simp only [Q,card_product]; ring
    _ ≤ 2*(R+1)^4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (card_harmonics odd) _)

end PrimeFactors.OddGridHarmonicExceptions
