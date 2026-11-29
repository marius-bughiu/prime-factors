import PrimeFactors.SelectedSquareClassRank

/-! # The class-group rank after multiplying an inert prime pair by a known integer

For a product of two distinct primes that are three modulo four, the square-class
rank formula after any coprime odd squarefree twist depends on the twist alone.
The comparison is uniform in the multiplier.
-/

namespace PrimeFactors.BiquadraticRankTwists

open Finset SelectedSquareClassRank

private theorem count_mul {m n : ℕ} (hm : m≠0) (hn : n≠0) (co : m.Coprime n)
    (test : ℕ→Bool) :
    ((m*n).primeFactors.filter (fun p => test p=true)).card =
      (m.primeFactors.filter (fun p => test p=true)).card+
      (n.primeFactors.filter (fun p => test p=true)).card := by
  rw [Nat.primeFactors_mul hm hn,filter_union,card_union_of_disjoint]
  exact ((Nat.disjoint_primeFactors hm hn).mpr co).mono (filter_subset ..) (filter_subset ..)

private theorem five_mul {m n : ℕ} (hm : m≠0) (hn : n≠0) :
    fivePresent (m*n) ↔ fivePresent m ∨ fivePresent n := by
  simp only [fivePresent,Nat.primeFactors_mul hm hn,mem_union]
  constructor
  · rintro ⟨p,mem,cong⟩
    rcases mem with h|h
    · exact Or.inl ⟨p,h,cong⟩
    · exact Or.inr ⟨p,h,cong⟩
  · rintro (⟨p,h,c⟩|⟨p,h,c⟩)
    · exact ⟨p,Or.inl h,c⟩
    · exact ⟨p,Or.inr h,c⟩

private theorem counts {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (p3 : p%4=3) (q3 : q%4=3) :
    omegaOne (p*q)=0 ∧ omegaThree (p*q)=2 ∧ ¬fivePresent (p*q) := by
  have primeSet : (p*q).primeFactors={p,q} := by
    rw [Nat.primeFactors_mul pp.ne_zero qp.ne_zero,pp.primeFactors,qp.primeFactors]
    ext r
    simp only [mem_union,mem_insert,mem_singleton]
  have p5 : p%8≠5 := by omega
  have q5 : q%8≠5 := by omega
  have none : ({p,q}:Finset ℕ).filter (fun r => r%4=1)=∅ := by
    ext r; simp only [mem_filter,mem_insert,mem_singleton,not_mem_empty,iff_false]
    rintro ⟨rfl|rfl,h⟩ <;> omega
  have all : ({p,q}:Finset ℕ).filter (fun r => r%4=3)={p,q} := by
    ext r; simp only [mem_filter,mem_insert,mem_singleton,and_iff_left_iff_imp]
    rintro (rfl|rfl) <;> assumption
  simp [omegaOne,omegaThree,fivePresent,primeSet,none,all,ne,p5,q5]

/-- An explicit expression in m for every admissible coprime twist of
two inert primes. The formula is meaningful without the class-group theorem. -/
theorem formula {m p q : ℕ} (mp : 0<m) (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (p3 : p%4=3) (q3 : q%4=3) (cop : m.Coprime (p*q)) :
    rankFormula (m*(p*q))=2*omegaOne m+omegaThree m+1-(if fivePresent m then 1 else 0) := by
  obtain ⟨one,three,absent⟩ := counts pp qp ne p3 q3
  have np := Nat.mul_ne_zero pp.ne_zero qp.ne_zero
  have ones := count_mul mp.ne' np cop (fun x => decide (x%4=1))
  have threes := count_mul mp.ne' np cop (fun x => decide (x%4=3))
  simp only [decide_eq_true_eq] at ones threes
  change omegaOne (m*(p*q))=omegaOne m+omegaOne (p*q) at ones
  change omegaThree (m*(p*q))=omegaThree m+omegaThree (p*q) at threes
  have f : fivePresent (m*(p*q)) ↔ fivePresent m := (five_mul mp.ne' np).trans (or_iff_left absent)
  simp only [rankFormula,ones,threes,one,three,Nat.add_zero,propext f]
  omega

/-- Given the published genus-rank law, this equality holds for each valid
multiplier, even if the choice of multiplier depends on the public product. -/
theorem rank {m p q : ℕ} (input : GenusRankInput) (modd : Odd m) (free : Squarefree m)
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (p3 : p%4=3) (q3 : q%4=3)
    (cop : m.Coprime (p*q)) :
    fieldTwoRank (m*(p*q))=2*omegaOne m+omegaThree m+1-(if fivePresent m then 1 else 0) := by
  have mp : 0<m := by obtain ⟨k,h⟩ := modd; omega
  have sf := (Nat.squarefree_mul ((Nat.coprime_primes pp qp).mpr ne)).mpr ⟨pp.squarefree,qp.squarefree⟩
  have po := pp.odd_of_ne_two (by omega)
  have qo := qp.odd_of_ne_two (by omega)
  have size : 3≤m*(p*q) := (show 3≤p by omega).trans
    ((Nat.le_mul_of_pos_right p qp.pos).trans (Nat.le_mul_of_pos_left _ mp))
  exact (input _ size (modd.mul (po.mul qo)) ((Nat.squarefree_mul cop).mpr ⟨free,sf⟩)).trans
    (formula mp pp qp ne p3 q3 cop)

/-- The two products share seven low input bits. Every coprime admissible twist
gives the same rank, yet the sums differ modulo 32 and the positive-two answer flips. -/
theorem comparison (input : GenusRankInput) {m : ℕ} (odd : Odd m) (sf : Squarefree m)
    (c₁ : m.Coprime 33) (c₂ : m.Coprime 161) :
    fieldTwoRank (m*33)=fieldTwoRank (m*161) ∧ 33%128=161%128 ∧
    (3+11)%32≠(7+23)%32 ∧ ¬IsSquare (2:ZMod 33) ∧ IsSquare (2:ZMod 161) := by
  have h₁ := rank (p:=3) (q:=11) input odd sf (by decide) (by decide) (by decide)
    (by decide) (by decide) c₁
  have h₂ := rank (p:=7) (q:=23) input odd sf (by decide) (by decide) (by decide)
    (by decide) (by decide) c₂
  have both := SelectedSquareClassRank.negative_controls
  exact ⟨h₁.trans h₂.symm,by decide,by decide,by tauto,by tauto⟩

end PrimeFactors.BiquadraticRankTwists
