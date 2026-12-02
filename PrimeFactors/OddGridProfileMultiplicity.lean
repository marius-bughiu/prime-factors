import PrimeFactors.OddPrefixShiftKernel
import PrimeFactors.OddGridFlatCounts

/-! # Exact multiplicities on an odd grid, including composite widths

We fix the product of two unit endings. Every non-flat profile has exactly
four possible ordered first endings. The two flat profiles instead select
all the square roots of the appropriate signed product. -/

namespace PrimeFactors.OddGridProfileMultiplicity

open Finset OddPrefixShiftKernel
open scoped Classical

variable {d : ℕ} [NeZero d]
abbrev U (d : ℕ) := (ZMod d)ˣ

noncomputable def word (a b : U d) (j : ZMod d) : ZMod 2 := column a j + column b j

/-- Every first ending in the observation class, the second ending being
fixed by the public product. -/
noncomputable def candidates (a b : U d) : Finset (U d) :=
  univ.filter fun c => word a b = word c (a*b/c)

private theorem twice (x : ZMod 2) : x+x=0 := by
  rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

private theorem skew (odd : Odd d) (a : U d) (j : ZMod d) :
    column a j + column (-a) j = if j=0 then 0 else 1 := by
  by_cases zero : j=0
  · simp [zero,column]
  · rw [if_neg zero]
    have nz : j*a.val≠0 := by
      intro vanish
      apply zero
      simpa only [mul_assoc,Units.mul_inv,mul_one,zero_mul] using
        congrArg (fun z : ZMod d => z*(a⁻¹).val) vanish
    letI : NeZero (j*a.val) := ⟨nz⟩
    simp only [column,Units.val_neg,mul_neg,ZMod.val_neg_of_ne_zero]
    rw [←Nat.cast_add,Nat.add_sub_of_le (j*a.val).val_lt.le]
    apply (ZMod.natCast_eq_natCast_iff d 1 2).mpr
    exact Nat.odd_iff.mp odd

private theorem signed_word (odd : Odd d) (a b : U d) : word (-a) (-b)=word a b := by
  funext j
  unfold word
  linear_combination skew odd a j - skew odd b j + twice (column (-b) j) - twice (column a j)

private theorem no_fix (size : 1<d) (odd : Odd d) (a : U d) : a ≠ -a := by
  intro eq
  have val := congrFun (show word a a=word a (-a) by rw [←eq]) 1
  rw [word,twice,word,skew odd] at val
  letI : Fact (1<d) := ⟨size⟩
  simp at val

private theorem flat_iff (size : 1<d) (odd : Odd d) (a b : U d) :
    word a b=word a a ↔ a=b := by
  constructor
  · intro h
    rcases classify size odd a b a a (congrFun h) with ha|h|h
    · rcases ha with ⟨_,hb⟩|⟨_,hb⟩|⟨bad,_⟩|⟨bad,_⟩
      · exact hb.symm
      · exact hb.symm
      · exact (no_fix size odd a bad).elim
      · exact (no_fix size odd a bad).elim
    · exact h.1
    · exact (no_fix size odd a h.2).elim
  · rintro rfl; rfl

private theorem diagonal_set (size : 1<d) (odd : Odd d) (a : U d) :
    candidates a a = univ.filter fun x : U d => x^2=a^2 := by
  ext c
  simp only [candidates,mem_filter,mem_univ,true_and]
  have zeros (x y : U d) : word x x=word y y := funext fun j => (twice _).trans (twice _).symm
  rw [zeros a c,eq_comm,flat_iff size odd,eq_div_iff_mul_eq',pow_two,pow_two]

private theorem anti_set (size : 1<d) (odd : Odd d) (a : U d) :
    candidates a (-a) = univ.filter fun x : U d => x^2=a^2 := by
  ext c
  simp only [candidates,mem_filter,mem_univ,true_and]
  have anti (x y : U d) : word x (-x)=word y (-y) :=
    funext fun j => (skew odd x j).trans (skew odd y j).symm
  rw [anti a c]
  let e:=a*(-a)/c
  change word c (-c)=word c e ↔ _
  have iff : word c (-c)=word c e ↔ -c=e := by
    constructor
    · intro h
      rcases classify size odd c (-c) c e (congrFun h) with t|bad|good
      · rcases t with ⟨_,a⟩|⟨_,b⟩|⟨bad,_⟩|⟨s,_⟩
        · exact a
        · exact (no_fix size odd c b.symm).elim
        · exact (no_fix size odd c bad).elim
        · rw [s,neg_neg]
      · exact (no_fix size odd c bad.1).elim
      · rw [good.2,neg_neg]
    · exact congrArg (word c)
  rw [iff]
  dsimp only [e]
  rw [eq_div_iff_mul_eq',pow_two,pow_two]
  constructor <;> intro h <;> apply Units.ext
  · have eq := congrArg (Units.val : U d → ZMod d) h
    simpa only [Units.val_mul,Units.val_neg,mul_neg,neg_mul,neg_inj] using eq
  · have eq := congrArg (Units.val : U d → ZMod d) h
    simpa only [Units.val_mul,Units.val_neg,mul_neg,neg_mul,neg_inj] using eq

/-- Both flat patterns admit one first ending per square root of the signed
product, including all independent CRT signs at different prime factors. -/
theorem flat_counts (size : 1<d) (odd : Odd d) (a : U d) :
    (candidates a a).card=2^d.primeFactors.card ∧ (candidates a (-a)).card=2^d.primeFactors.card := by
  rw [diagonal_set size odd,anti_set size odd]
  have h:=OddGridFlatCounts.square_fiber odd a
  simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype,and_self] using h

/-- Away from both flat cases the only possible first endings are a,b,−a,−b. -/
theorem ordinary_set (size : 1<d) (odd : Odd d) (a b : U d) (diff : a≠b) (opp : a≠-b) :
    candidates a b = {a,b,-a,-b} := by
  ext c
  simp only [candidates,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
  constructor
  · intro h
    rcases classify size odd a b c (a*b/c) (congrFun h) with t|bad|bad
    · rcases t with ⟨x,_⟩|⟨_,x⟩|⟨x,_⟩|⟨_,x⟩
      · exact Or.inl x.symm
      · exact Or.inr (Or.inl x.symm)
      · exact Or.inr (Or.inr (Or.inl (by rw [x,neg_neg])))
      · exact Or.inr (Or.inr (Or.inr (by rw [x,neg_neg])))
    · exact (diff bad.1).elim
    · exact (opp bad.1).elim
  · have swap (x y : U d) : word x y=word y x := funext fun _ => add_comm ..
    have div_neg_left (x y : U d) : x*y/(-x)= -y := by
      apply (div_eq_iff_eq_mul).mpr
      apply Units.ext
      simp [mul_comm]
    rintro (h|h|h|h) <;> subst c
    · simp
    · simpa using swap a b
    · rw [div_neg_left]
      exact (signed_word odd a b).symm
    · rw [mul_comm a b,div_neg_left]
      exact (swap a b).trans (signed_word odd b a).symm

theorem ordinary_count (size : 1<d) (odd : Odd d) (a b : U d) (diff : a≠b) (opp : a≠-b) :
    (candidates a b).card=4 := by
  rw [ordinary_set size odd a b diff opp]
  have bo : b≠-a := fun eq => opp (by rw [eq,neg_neg])
  simp [diff,opp,bo,no_fix size odd a,no_fix size odd b]

end PrimeFactors.OddGridProfileMultiplicity
