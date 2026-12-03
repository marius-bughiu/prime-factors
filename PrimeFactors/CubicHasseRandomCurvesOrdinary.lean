import PrimeFactors.CubicHasseRandomCurvesPopulation

/-! A short elementary root bound for the generic j line, giving an
ordinary model in every prime characteristic greater than three. -/
noncomputable section
namespace PrimeFactors.CubicHasseRandomCurvesOrdinary
open Polynomial Finset CubicHasseRandomCurves CubicHasseRandomCurvesPopulation
open scoped Classical Polynomial
open private choose_unit from PrimeFactors.TranslatedHasse
open private four_twenty from PrimeFactors.CubicHasseRandomCurvesPopulation
variable {p : ℕ} [Fact p.Prime]

def term (p h i : ℕ) [Fact p.Prime] : ZMod p :=
  (h.choose i:ZMod p)*(((X+1)^i*X^(3*(h-i)):(ZMod p)[X]).coeff (2*h))

def start (h : ℕ) := (h+2)/3
def residual (p h : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑j∈range (h/2-start h+1),monomial j (term p h (start h+j))

private theorem support {h : ℕ} (small : h<p) {i : ℕ} (le : i≤h) :
    term p h i≠0 ↔ start h ≤ i ∧ i ≤ h/2 := by
  rw [term,coeff_mul_X_pow',mul_ne_zero_iff,and_iff_right (choose_unit small le)]
  split_ifs with fits
  · rw [coeff_X_add_one_pow]
    by_cases sized : 2*h-3*(h-i) ≤ i
    · exact iff_of_true (choose_unit (by omega) sized) (by unfold start;omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
      simp only [ne_self_iff_false,false_iff];unfold start;omega
  · simp only [ne_self_iff_false,false_iff];unfold start;omega

private theorem diagonal (h : ℕ) (u : ZMod p) :
    own h (u,u)=∑i∈range (h+1),term p h i*u^i := by
  have shape : poly (u,u)=C u*(X+1)+X^3:=by simp [poly];ring
  rw [own,shape,add_pow,finset_sum_coeff]
  apply sum_congr rfl;intro i _
  rw [mul_pow,←map_pow,←pow_mul]
  have eq : (C (u^i)*(X+1)^i*X^(3*(h-i)))*(h.choose i:(ZMod p)[X])=
      C ((h.choose i:ZMod p)*u^i)*((X+1)^i*X^(3*(h-i))) := by
    simp [C_eq_natCast];ring
  rw [eq,coeff_C_mul,term];ring

/-- Only powers from ceil(h/3) through floor(h/2) occur in this
single-parameter Hasse polynomial. -/
theorem remove_power {h : ℕ} (small : h<p) (two : 2≤h) (u : ZMod p) :
    own h (u,u)=u^(start h)*(residual p h).eval u := by
  have fits : start h≤h/2:=by dsimp [start];omega
  rw [diagonal,residual,eval_finset_sum,mul_sum]
  simp only [eval_monomial]
  apply sum_bij_ne_zero (fun i _ _=>i-start h)
  · intro i hi nz
    have si:=(support small (mem_range_succ_iff.mp hi)).mp (left_ne_zero_of_mul nz)
    exact mem_range.mpr (by omega)
  · intro i hi ni j hj nj e
    have si:=(support small (mem_range_succ_iff.mp hi)).mp (left_ne_zero_of_mul ni)
    have sj:=(support small (mem_range_succ_iff.mp hj)).mp (left_ne_zero_of_mul nj)
    omega
  · intro j hj _
    have bound:=mem_range.mp hj
    refine ⟨start h+j,mem_range.mpr (by omega),?_,by omega⟩
    rename_i non
    intro z;apply non
    rw [pow_add] at z
    linear_combination z
  · intro i hi nz
    have si:=(support small (mem_range_succ_iff.mp hi)).mp (left_ne_zero_of_mul nz)
    rw [Nat.add_sub_of_le si.1,←mul_left_comm,←pow_add,Nat.add_sub_of_le si.1]

theorem residual_degree {h : ℕ} (small : h<p) (two : 2≤h) :
    (residual p h).natDegree=h/2-start h ∧ residual p h≠0 := by
  have fits : start h≤h/2:=by dsimp [start];omega
  have eq (j : ℕ) : (residual p h).coeff j=
      if j<h/2-start h+1 then term p h (start h+j) else 0:=by
    simp [residual,finset_sum_coeff,coeff_monomial]
  have non : (residual p h).coeff (h/2-start h)≠0:=by
    rw [eq,if_pos (by omega),Nat.add_sub_of_le fits]
    exact (support small (by omega)).mpr ⟨fits,le_rfl⟩
  refine ⟨le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_) (le_natDegree_of_ne_zero non),?_⟩
  · intro j gt;rw [eq,if_neg (by omega)]
  · rintro e;simp [e] at non

/-- The nonexceptional rational j-values inject into the roots of a
degree floor(h/2)−ceil(h/3) polynomial. -/
theorem geometric_cap (large : 3<p) :
    (ss p).card≤((p-1)/2)/2-start ((p-1)/2)+2 := by
  let h:=(p-1)/2
  obtain ⟨k,e⟩:=(Fact.out : p.Prime).odd_of_ne_two (by omega)
  have he : p=2*h+1:=by dsimp [h];omega
  have two : 2≤h:=by omega
  have sm : h<p:=by omega
  obtain ⟨four,twenty⟩:=four_twenty large
  let E : Finset (ZMod p) := {0,1}
  let J := ss p \ E
  let c (j : ZMod p) := (row j 1).1
  have diag (j : ZMod p) (hj : j∈J) : row j 1=(c j,c j) ∧ c j≠0 := by
    have ne:=(mem_sdiff.mp hj).2
    simp only [E,mem_insert,mem_singleton,not_or] at ne
    have good:=row_good four twenty j (u:=1) one_ne_zero
    have eq : row j 1=(c j,c j):=by simp [c,row,ne.1,ne.2]
    exact ⟨eq,fun zero=>good (by rw [eq,zero];simp [delta])⟩
  have bound : J.card≤(residual p h).roots.toFinset.card:=by
    apply card_le_card_of_injOn c
    · intro j hj
      have vv:=(mem_filter.mp (mem_sdiff.mp hj).1).2
      change own h (row j 1)=0 at vv
      rw [(diag j hj).1,remove_power sm two,mul_eq_zero,or_iff_right (pow_ne_zero _ (diag j hj).2)] at vv
      exact Multiset.mem_toFinset.mpr ((mem_roots (residual_degree sm two).2).mpr vv)
    · intro j hj t ht eq
      calc j=label (row j 1):=(row_label four twenty j one_ne_zero).symm
           _=label (row t 1):=by rw [(diag j hj).1,(diag t ht).1,eq]
           _=t:=row_label four twenty t one_ne_zero
  have card:=(residual p h).card_roots'
  have r:= (residual p h).roots.toFinset_card_le
  have cover : ss p⊆J∪E:=by intro j hj;by_cases e : j∈E <;> simp [e,J,hj]
  have sub:=card_le_card cover
  have un:=card_union_le J E
  have small : E.card≤2:=card_le_two
  rw [(residual_degree sm two).1] at card
  change (ss p).card≤h/2-start h+2
  omega

theorem ordinary (large : 3<p) : (ss p).card<p := by
  have := geometric_cap large
  omega

end PrimeFactors.CubicHasseRandomCurvesOrdinary
