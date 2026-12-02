import PrimeFactors.OddPrefixThirdCompetitors

/-! # At most 48 full profiles after the first third -/

namespace PrimeFactors.OddPrefixThirdProfileCount

open Finset OddPrefixShiftKernel OddPrefixThirdCompetitors ThirdGridFlatProfiles
open private PrimeFactors.ThirdGridFlatProfiles.negative from PrimeFactors.ThirdGridFlatProfiles
open scoped Classical

private noncomputable def row {d : ℕ} (a b : (ZMod d)ˣ) (j : ZMod d) := column a j+column b j
private noncomputable def key {d : ℕ} [Fact d.Prime] (r x j : ZMod d) : Bit :=
  (((j*x).val:ℕ):Bit)+(((j*(r/x)).val:ℕ):Bit)

noncomputable def fullProfiles {d : ℕ} [Fact d.Prime] (a b : (ZMod d)ˣ) :=
  (competitors a b).image (key (a.val*b.val))

private theorem reading {d : ℕ} [Fact d.Prime] {a b c e : (ZMod d)ˣ} (prod : c*e=a*b) :
    key (a.val*b.val) c.val=row c e := by
  have eq : a.val*b.val/c.val=e.val := (div_eq_iff c.ne_zero).mpr
    ((congrArg Units.val prod).symm.trans (mul_comm c.val e.val))
  funext j; simp only [key,row,column,eq]

private theorem swapped {d : ℕ} (c e : (ZMod d)ˣ) : row e c=row c e := by funext j; apply add_comm

private theorem negated {d : ℕ} [NeZero d] (odd : Odd d) (c e : (ZMod d)ˣ) : row (-c) (-e)=row c e := by
  funext j
  by_cases z : j=0
  · simp [row,column,z]
  · simp only [row,PrimeFactors.ThirdGridFlatProfiles.negative odd _ z]
    calc _ = (1+1)+(column c j+column e j) := by abel
         _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]

private theorem four {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b c e : (ZMod d)ˣ)
    (prod : c*e=a*b) (read : ∀j : ℕ, 0<j → j≤cutoff d → row a b j=row c e j)
    (distinct : c≠e) (opp : c≠ -e) :
    4≤((competitors a b).filter (fun x=>key (a.val*b.val) x=row c e)).card := by
  let S:=(competitors a b).filter (fun x=>key (a.val*b.val) x=row c e)
  have put {p q : (ZMod d)ˣ} (pq : p*q=a*b) (eq : row p q=row c e) : p.val∈S := by
    refine mem_filter.mpr ⟨?_,(reading pq).trans eq⟩
    refine mem_filter.mpr ⟨mem_univ _,p,q,rfl,pq,?_⟩
    intro j jp jk
    exact (read j jp jk).trans (congrFun eq (j:ZMod d)).symm
  have h1:=put prod rfl
  have h2:=put ((mul_comm e c).trans prod) (swapped c e)
  have h3:=put (show (-c)*(-e)=a*b by simpa only [neg_mul_neg] using prod) (negated lo c e)
  have h4:=put (show (-e)*(-c)=a*b by simpa only [neg_mul_neg] using (mul_comm e c).trans prod)
    ((negated lo e c).trans (swapped c e))
  have ne (x : (ZMod d)ˣ) : x.val≠ -x.val := by
    intro h
    apply x.ne_zero
    apply ((ZMod.isUnit_iff_coprime 2 d).mpr lo.coprime_two_left).mul_left_cancel
    rw [mul_zero]; change (2:ZMod d)*x.val=0
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp h
  have ce : c.val≠e.val := fun h=>distinct (Units.ext h)
  have cm : c.val≠ -e.val := fun h=>opp (Units.ext h)
  have em : e.val≠ -c.val := by intro h; exact cm (neg_eq_iff_eq_neg.mp h.symm)
  let T : Finset (ZMod d):={c.val,e.val,-c.val,-e.val}
  have sub : T⊆S:=by simpa only [T,insert_subset_iff,singleton_subset_iff] using ⟨h1,h2,h3,h4⟩
  have n : T.card=4:=by simp [T,ce,cm,em,ne]
  exact n ▸ card_le_card sub

/-- Each observation gives at most 48 possible complete profiles. A flat
reference row already has exactly one. Every nonflat surviving complete
profile has four distinct ordered first endings. -/
theorem at_most_48 {d : ℕ} [Fact d.Prime] (lo : Odd d) (a b : (ZMod d)ˣ) :
    (fullProfiles a b).card≤48 := by
  let S:=competitors a b
  let P:=fullProfiles a b
  let f:=key (a.val*b.val)
  by_cases special : a=b ∨ a= -b
  · have sub : P⊆{row a b} := by
      intro w hw
      obtain ⟨x,hit,rfl⟩:=mem_image.mp hw
      obtain ⟨c,e,rfl,prod,read⟩:=(mem_filter.mp hit).2
      exact mem_singleton.mpr ((reading prod).trans (funext (complete_of_flat (Fact.out : d.Prime).one_lt lo a b c e special read)).symm)
    exact (card_le_card sub).trans (by simp)
  have bounds (w) (hw : w∈P) : 4≤(S.filter (fun x=>f x=w)).card := by
    obtain ⟨x,hit,rfl⟩:=mem_image.mp hw
    obtain ⟨c,e,rfl,prod,read⟩:=(mem_filter.mp hit).2
    have noC : c≠e := by
      intro eq
      apply special; left
      apply (flat (Fact.out : d.Prime).one_lt lo a b).1.mp
      exact fun j jp jk=>(read j jp jk).trans ((flat (Fact.out : d.Prime).one_lt lo c e).1.mpr eq j jp jk)
    have noE : c≠ -e := by
      intro eq
      apply special; right
      apply (flat (Fact.out : d.Prime).one_lt lo a b).2.mp
      exact fun j jp jk=>(read j jp jk).trans ((flat (Fact.out : d.Prime).one_lt lo c e).2.mpr eq j jp jk)
    change 4≤((competitors a b).filter (fun x=>key _ x=key _ c.val)).card
    rw [reading prod]
    exact four lo a b c e prod read noC noE
  have h : 4*P.card≤S.card := by
    calc
      _ = ∑ _w∈P,4 := by simp [Nat.mul_comm]
      _ ≤ ∑ w∈P,(S.filter (fun x=>f x=w)).card := sum_le_sum bounds
      _ = _ := (card_eq_sum_card_image f S).symm
  have cap : S.card≤192:=all_rows lo a b
  change P.card≤48
  omega

end PrimeFactors.OddPrefixThirdProfileCount
