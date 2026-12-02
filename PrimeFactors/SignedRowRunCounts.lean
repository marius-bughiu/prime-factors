import PrimeFactors.PhaseCharacters

/-! # Exact counts of consecutive same-sign quadratic residues

Zero is allowed for either sign. For a prime congruent to three modulo
four, reflection makes the two signs equally numerous. Summing them first
leaves only pair correlations, with explicit corrections at zero. -/
namespace PrimeFactors.SignedRowRunCounts

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

def allowed (positive : Bool) (x : ZMod p) : Prop :=
  x=0 ∨ quadraticChar (ZMod p) x=(if positive then 1 else -1)

noncomputable def vertices (p : ℕ) [Fact p.Prime] (s : Bool) :=
  (univ : Finset (ZMod p)).filter fun t=>allowed s (t-1) ∧ allowed s t

noncomputable def edges (p : ℕ) [Fact p.Prime] (s : Bool) :=
  (univ : Finset (ZMod p)).filter fun t=>allowed s (t-1) ∧ allowed s t ∧ allowed s (t+1)

theorem allowed_pos (x : ZMod p) : allowed true x ↔ IsSquare x := by
  by_cases zero : x=0
  · simp [allowed,zero]
  · simp only [allowed,zero,false_or,if_true]; exact quadraticChar_one_iff_isSquare zero

theorem allowed_neg (x : ZMod p) : allowed false x ↔ x=0 ∨ ¬IsSquare x := by
  simp only [allowed,Bool.false_eq_true,if_false,quadraticChar_neg_one_iff_not_isSquare]

private theorem neg_char (three : p%4=3) (x : ZMod p) :
    quadraticChar (ZMod p) (-x)= -quadraticChar (ZMod p) x := by
  have neg : quadraticChar (ZMod p) (-1) = -1 :=
    quadraticChar_neg_one_iff_not_isSquare.mpr (by rw [FiniteField.isSquare_neg_one_iff,ZMod.card]; simp [three])
  rw [←neg_one_mul x,map_mul,neg,neg_one_mul]

private theorem flip (three : p%4=3) (s : Bool) (x : ZMod p) :
    allowed s (-x) ↔ allowed (!s) x := by
  by_cases z : x=0
  · simp [allowed,z]
  · rcases quadraticChar_dichotomy z with h|h <;> cases s <;>
      norm_num only [allowed,neg_eq_zero,z,neg_char three,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true,false_or]

/-- Reflection of the two consecutive residues about their common midpoint. -/
theorem vertex_reflection (three : p%4=3) (s : Bool) :
    (vertices p s).card=(vertices p (!s)).card := by
  have rule (t : ZMod p) : (1-t)∈vertices p (!s) ↔ t∈vertices p s := by
    simp only [vertices,mem_filter,mem_univ,true_and]
    rw [show 1-t-1= -t by abel,show 1-t= -(t-1) by abel,flip three,flip three,Bool.not_not,and_comm]
  apply card_bij (s:=vertices p s) (t:=vertices p (!s)) (fun t _=>1-t)
    (fun t ht=>(rule t).mpr ht) (by intro a _ b _ h; exact sub_right_inj.mp h)
  intro w hw
  have h : 1-(1-w)=w:=by abel
  exact ⟨1-w,(rule (1-w)).mp (by rwa [h]),h⟩

/-- Reflection about the center of the three consecutive residues. -/
theorem edge_reflection (three : p%4=3) (s : Bool) :
    (edges p s).card=(edges p (!s)).card := by
  have rule (t : ZMod p) : -t∈edges p (!s) ↔ t∈edges p s := by
    simp only [edges,mem_filter,mem_univ,true_and,show -t-1= -(t+1) by abel,
      show -t+1= -(t-1) by abel,flip three,Bool.not_not]
    tauto
  apply card_bij (s:=edges p s) (t:=edges p (!s)) (fun t _=>-t)
    (fun t ht=>(rule t).mpr ht) (by intro a _ b _ h; exact neg_injective h)
  intro w hw
  exact ⟨-w,(rule (-w)).mp (by simpa only [neg_neg] using hw),neg_neg _⟩

private noncomputable def mark (s : Bool) (x : ZMod p) : ℤ := if allowed s x then 1 else 0
private def zeroMark (x : ZMod p) : ℤ := if x=0 then 1 else 0

private theorem marks (x : ZMod p) :
    2*mark true x=1+zeroMark x+quadraticChar (ZMod p) x ∧
    2*mark false x=1+zeroMark x-quadraticChar (ZMod p) x := by
  by_cases z : x=0
  · simp [mark,allowed,zeroMark,z]
  · rcases quadraticChar_dichotomy z with h|h <;> norm_num [mark,allowed,zeroMark,z,h]

private theorem pair (x y : ZMod p) :
    2*(mark true x*mark true y+mark false x*mark false y)=
      (1+zeroMark x)*(1+zeroMark y)+quadraticChar (ZMod p) x*quadraticChar (ZMod p) y := by
  have a:=congrArg₂ (·*·) (marks x).1 (marks y).1
  have b:=congrArg₂ (·*·) (marks x).2 (marks y).2
  dsimp only at a b; nlinarith only [a,b]

private theorem triple (x y z : ZMod p) :
    4*(mark true x*mark true y*mark true z+mark false x*mark false y*mark false z)=
      (1+zeroMark x)*(1+zeroMark y)*(1+zeroMark z)+
      (1+zeroMark z)*quadraticChar (ZMod p) x*quadraticChar (ZMod p) y+
      (1+zeroMark x)*quadraticChar (ZMod p) y*quadraticChar (ZMod p) z+
      (1+zeroMark y)*quadraticChar (ZMod p) x*quadraticChar (ZMod p) z := by
  have a:=congrArg₂ (·*·) (congrArg₂ (·*·) (marks x).1 (marks y).1) (marks z).1
  have b:=congrArg₂ (·*·) (congrArg₂ (·*·) (marks x).2 (marks y).2) (marks z).2
  dsimp only at a b; nlinarith only [a,b]

private theorem vertices_sum (s : Bool) :
    (∑ t : ZMod p,mark s (t-1)*mark s t)=((vertices p s).card:ℤ) := by
  have eq (t : ZMod p) : mark s (t-1)*mark s t=(if allowed s (t-1) ∧ allowed s t then (1:ℤ) else 0) := by
    by_cases h : allowed s (t-1) <;> by_cases k : allowed s t <;> simp [mark,h,k]
  simp only [eq,sum_boole,vertices]

private theorem edges_sum (s : Bool) :
    (∑ t : ZMod p,mark s (t-1)*mark s t*mark s (t+1))=((edges p s).card:ℤ) := by
  have eq (t : ZMod p) : mark s (t-1)*mark s t*mark s (t+1)=
      (if allowed s (t-1) ∧ allowed s t ∧ allowed s (t+1) then (1:ℤ) else 0) := by
    by_cases h : allowed s (t-1) <;> by_cases k : allowed s t <;> by_cases l : allowed s (t+1) <;>
      simp [mark,h,k,l]
  simp only [eq,sum_boole,edges]

private theorem odd (three : p%4=3) : ringChar (ZMod p)≠2:=by rw [ZMod.ringChar_zmod_n]; omega

private theorem two_ne (three : p%4=3) : (2:ZMod p)≠0 := by
  have h : 2<p:=by omega
  intro eq
  have q:=(ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa only [Nat.cast_ofNat] using eq)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) h) q

private theorem correlations (three : p%4=3) :
    (∑ t : ZMod p,quadraticChar (ZMod p) (t-1)*quadraticChar (ZMod p) t) = -1 ∧
    (∑ t : ZMod p,quadraticChar (ZMod p) t*quadraticChar (ZMod p) (t+1)) = -1 ∧
    (∑ t : ZMod p,quadraticChar (ZMod p) (t-1)*quadraticChar (ZMod p) (t+1)) = -1 := by
  have far : (-1:ZMod p)≠1:=fun h=>two_ne three (by linear_combination -h)
  have f:=@phaseCharacters_shift_sum (ZMod p) _ _ _ (odd three)
  simpa only [sub_eq_add_neg,add_zero,map_mul] using
    And.intro (f (show (-1:ZMod p)≠0 by simp))
      (And.intro (f (show (0:ZMod p)≠1 by simp)) (f far))

private theorem vertex_pair (t : ZMod p) :
    2*(mark true (t-1)*mark true t+mark false (t-1)*mark false t)=
      1+quadraticChar (ZMod p) (t-1)*quadraticChar (ZMod p) t+
        (if t=1 then 1 else 0)+(if t=0 then 1 else 0) := by
  rw [pair]
  by_cases h : t=1 <;> by_cases k : t=0 <;> simp [zeroMark,sub_eq_zero,h,k]

/-- The count per sign, including zero on both sides. -/
theorem vertex_count (three : p%4=3) (s : Bool) : 4*(vertices p s).card=p+1 := by
  have H:=congrArg (fun f : ZMod p→ℤ =>∑ t,f t) (funext (vertex_pair (p:=p)))
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,if_true,vertices_sum,(correlations three).1] at H
  have same:=vertex_reflection three true
  simp only [Bool.not_true] at same
  cases s <;> omega

private theorem edge_triple (three : p%4=3) (t : ZMod p) :
    4*(mark true (t-1)*mark true t*mark true (t+1)+mark false (t-1)*mark false t*mark false (t+1))=
      1+quadraticChar (ZMod p) (t-1)*quadraticChar (ZMod p) t+
      quadraticChar (ZMod p) t*quadraticChar (ZMod p) (t+1)+
      quadraticChar (ZMod p) (t-1)*quadraticChar (ZMod p) (t+1)+
      (1+quadraticChar (ZMod p) 2)*((if t=1 then 1 else 0)+(if t= -1 then 1 else 0)) := by
  rw [triple]
  have two:=two_ne three
  have far : (-1:ZMod p)≠1:=fun h=>two (by linear_combination -h)
  by_cases z : t=0
  · subst t; simp [zeroMark,neg_char three]
  by_cases o : t=1
  · subst t
    simp [zeroMark,show (1:ZMod p)+1=2 by ring,two,far.symm]; ring
  by_cases n : t= -1
  · subst t
    simp [zeroMark,show (-1:ZMod p)-1= -(2:ZMod p) by ring,two,far,neg_char three]; ring
  · have x : t-1≠0:=sub_ne_zero.mpr o
    have y : t+1≠0:=fun eq=>n (eq_neg_of_add_eq_zero_left eq)
    simp [zeroMark,x,y,z,o,n]

/-- Number of consecutive edges of either sign. χ(2) is the Legendre
symbol at two. No uncomputed cubic sum occurs. -/
theorem edge_count (three : p%4=3) (s : Bool) :
    (8:ℤ)*(edges p s).card=(p:ℤ)-1+2*quadraticChar (ZMod p) 2 := by
  have H:=congrArg (fun f : ZMod p→ℤ =>∑ t,f t) (funext (edge_triple three))
  simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,
    sum_ite_eq',mem_univ,if_true,edges_sum,(correlations three).1,(correlations three).2.1,
    (correlations three).2.2] at H
  have same:=edge_reflection three true
  simp only [Bool.not_true] at same
  cases s <;> omega

/-- The vertices with no outgoing edge are precisely the ends of runs. -/
theorem end_count (three : p%4=3) (s : Bool) :
    (8:ℤ)*((vertices p s \ edges p s).card:ℤ)=(p:ℤ)+3-2*quadraticChar (ZMod p) 2 := by
  have sub : edges p s⊆vertices p s := by
    intro t ht; obtain ⟨_,x,y,_⟩:=mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_univ _,x,y⟩
  rw [card_sdiff sub, Nat.cast_sub (card_le_card sub)]
  have v:=vertex_count three s
  have e:=edge_count three s
  omega

end PrimeFactors.SignedRowRunCounts
