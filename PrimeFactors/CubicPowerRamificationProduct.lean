import PrimeFactors.CubicPowerRamification
import PrimeFactors.CubicPowerPermutationProduct
import PrimeFactors.CubicDiscriminantSum

/-! Single-input loss of discriminant regularity at product index pq. -/
namespace PrimeFactors.CubicPowerRamification

open Finset CubicIrreducibleFamily CubicIrreducibleFamilyCount CubicRegularCoefficientCount
open CubicDiscriminantSum CubicCoefficientSampling CubicPowerPermutation
open scoped Classical
open private left_mem right_cast from PrimeFactors.CubicDiscriminantPopulation
open private left_cast from PrimeFactors.CubicCoefficientSampling

noncomputable def accepted (n : ℕ) [NeZero n] := (zeros n)ᶜ
noncomputable def observed (n : ℕ) [NeZero n] :=
  (accepted n).filter fun r=>coefficientMap n r∈zeros n

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem accepted_iff (co : p.Coprime q) (r : Row (p*q)) : r∈accepted (p*q) ↔
    (rowCRT co r).1∈regular p ∧ (rowCRT co r).2∈regular q := by
  simp only [accepted,mem_compl,zeros,mem_filter,mem_univ,true_and,
    CubicDiscriminantPopulation.symbol_zero,left_cast,right_cast,Int.cast_natCast,not_or,not_not]

theorem accepted_count (co : p.Coprime q) : (accepted (p*q)).card=(p^2-p+1)*(q^2-q+1) := by
  have eq : accepted (p*q)=sample co (regular p) (regular q):=by
    ext r;rw [accepted_iff co,left_mem]
  rw [eq,sample_card,count,count]

/-- At the second prime an invertible local power preserves every root
multiplicity. The first prime then accounts for all newly zero symbols. -/
theorem observed_set (co : p.Coprime q) (good : Function.Bijective (powerRow (p:=q) p)) :
    observed (p*q)=sample co (lost p q) (regular q) := by
  ext r
  have out := accepted_iff co (coefficientMap (p*q) r)
  rw [crt co] at out
  change _∈(zeros (p*q))ᶜ ↔ _ at out
  rw [mem_compl] at out
  simp only [observed,mem_filter,accepted_iff co,left_mem,lost,mem_filter]
  rw [regular_permutation good] at out
  tauto

theorem observed_count (co : p.Coprime q) (good : Function.Bijective (powerRow (p:=q) p)) :
    (observed (p*q)).card=(lost p q).card*(q^2-q+1) := by
  rw [observed_set co good,sample_card,count]

theorem zero (co : p.Coprime q) (P : Function.Bijective (powerRow (p:=p) q))
    (Q : Function.Bijective (powerRow (p:=q) p)) : (observed (p*q)).card=0 := by
  have none : lost p q=∅:=by ext x;simp [lost,regular_permutation P]
  rw [observed_count co Q,none,card_empty,zero_mul]

/-- Upper bound on the loss probability even after conditioning on an
initially regular row at an exceptional product in the same factor band. -/
theorem exceptional_rate (co : p.Coprime q) (q3 : 3<q) (qm : q∣M p)
    (cop : q.Coprime (p^2-1)) (good : Function.Bijective (powerRow (p:=q) p))
    (band : q<2*p) :
    p*(observed (p*q)).card<2*(accepted (p*q)).card := by
  have cap : baseSize p≤3:=Nat.gcd_le_left _ (by decide)
  have size:=exceptional_count (Fact.out : q.Prime) q3 qm cop
  have mul:=Nat.mul_le_mul_right (q-1) cap
  have loss : (lost p q).card≤2*(p-1):=by omega
  have pp:=(Fact.out : p.Prime).pos
  have qp:=(Fact.out : q.Prime).pos
  have psq : p≤p^2:=by simpa only [sq] using Nat.le_mul_of_pos_right p pp
  have qsq : q≤q^2:=by simpa only [sq] using Nat.le_mul_of_pos_right q qp
  have p1 : p-1+1=p:=by omega
  have reg : p^2-p+1+p=p^2+1:=by omega
  have prod := Nat.mul_le_mul_left p loss
  have small : p*(lost p q).card<2*(p^2-p+1):=by nlinarith only [prod,reg,congrArg (p*·) p1]
  rw [observed_count co good,accepted_count co,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right small (by omega)


open CubicDiscriminantPopulation

/-- Stratification by the pre-power Jacobi sign. On any loss the first
local input has square discriminant, so the partner controls the sign. -/
theorem signed_count (co : p.Coprime q) (cop : q.Coprime (p^2-1))
    (good : Function.Bijective (powerRow (p:=q) p)) (sign : Bool) :
    (observed (p*q) ∩ bucket co sign).card =
      (lost p q).card*(if sign then positive q else negative q).card := by
  have pos : lost p q⊆positive p := by
    rw [local_set cop]
    exact (filter_subset _ _).trans irreducible_subset
  have yes {t : ℕ} [Fact t.Prime] : positive t⊆regular t:=sdiff_subset
  have no {x : Row p} (h : x∈lost p q) : x∉negative p := (mem_sdiff.mp (pos h)).2
  have eq : observed (p*q) ∩ bucket co sign=sample co (lost p q) (if sign then positive q else negative q) := by
    rw [observed_set co good]
    ext x;cases sign <;> simp only [bucket,Bool.false_eq_true,if_false,if_true,mem_inter,mem_union,left_mem]
    all_goals constructor
    all_goals first
    | rintro ⟨⟨h,_⟩,hp|hn⟩
      · exact ⟨h,hp.2⟩
      · exact False.elim (no h hn.1)
    | rintro ⟨h,hr⟩
      exact ⟨⟨h,negative_subset hr⟩,Or.inl ⟨pos h,hr⟩⟩
    | rintro ⟨h,hr⟩
      exact ⟨⟨h,yes hr⟩,Or.inl ⟨pos h,hr⟩⟩
  rw [eq,sample_card]

theorem signed_excess (co : p.Coprime q) (cop : q.Coprime (p^2-1))
    (good : Function.Bijective (powerRow (p:=q) p)) (odd : q≠2) :
    (observed (p*q) ∩ bucket co true).card=
      (observed (p*q) ∩ bucket co false).card+(lost p q).card := by
  simp only [signed_count co cop good,if_true,Bool.false_eq_true,if_false,(local_counts odd).1,
    Nat.mul_add,mul_one]

end PrimeFactors.CubicPowerRamification
