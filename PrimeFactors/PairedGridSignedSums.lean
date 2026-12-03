import PrimeFactors.PairedGridWordMultiplicity
import PrimeFactors.PairedGridWordPopulation
import PrimeFactors.FactorSum

/-! Once each observed word specifies a signed unordered pair, summing its
coordinates removes the swap ambiguity. In a short enough integer interval
the four independent signed CRT lifts give at most two positive sums. -/
namespace PrimeFactors.PairedGridSignedSums

open Finset OddPrefixShiftKernel NormalizedRowExceptionBudget

theorem signed_sum {A : Type*} [AddCommGroup A] {a b c e : A}
    (same : Equivalent a b c e) : c+e=a+b ∨ c+e= -(a+b) := by
  rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [add_comm]

/-- Sum of any representative of a nonambiguous observation word. -/
theorem local_sum {d : ℕ} [Fact d.Prime] (a b c e : (ZMod d)ˣ)
    (good : a.val∉ambiguous (a.val*b.val)) (prod : c.val*e.val=a.val*b.val)
    (word : ∀j : ℕ, 0<j → j≤(d+2)/3 → column a j+column b j=column c j+column e j) :
    c.val+e.val=a.val+b.val ∨ c.val+e.val= -(a.val+b.val) := by
  classical
  apply signed_sum
  by_contra h
  exact good (mem_filter.mpr ⟨mem_univ _,a,b,c,e,rfl,rfl,prod,h,word⟩)

private noncomputable def lowerRep {M : ℕ} (x : ZMod M) := min x.val (-x).val

private theorem lower_neg {M : ℕ} (x : ZMod M) : lowerRep (-x)=lowerRep x := by
  simp [lowerRep,min_comm]

private theorem lower_small {M t : ℕ} [NeZero M] (h : 2*t<M) : lowerRep (t:ZMod M)=t := by
  by_cases zero : (t:ZMod M)=0
  · have eq := congrArg ZMod.val zero
    rw [ZMod.val_natCast_of_lt (by omega : t<M),ZMod.val_zero] at eq
    simp [lowerRep,eq]
  · letI : NeZero (t:ZMod M) := ⟨zero⟩
    simp only [lowerRep,ZMod.val_neg_of_ne_zero,ZMod.val_natCast_of_lt (by omega : t<M)]
    exact min_eq_left (by omega)

/-- The two alternatives depend only on representatives of the two supplied
signed sums. We can choose either sign when supplying a representative. -/
noncomputable def sums {m n : ℕ} (co : m.Coprime n) (a : ZMod m) (b : ZMod n) : Finset ℕ :=
  {lowerRep ((ZMod.chineseRemainder co).symm (a,b)),lowerRep ((ZMod.chineseRemainder co).symm (a,-b))}

theorem count {m n : ℕ} (co : m.Coprime n) (a : ZMod m) (b : ZMod n) : (sums co a b).card≤2 :=
  card_le_two

theorem contains {m n t : ℕ} [NeZero (m*n)] (co : m.Coprime n) (a : ZMod m) (b : ZMod n)
    (range : 2*t<m*n) (left : (t:ZMod m)=a ∨ (t:ZMod m)= -a)
    (right : (t:ZMod n)=b ∨ (t:ZMod n)= -b) : t∈sums co a b := by
  let e:=ZMod.chineseRemainder co
  have pair : e (t:ZMod (m*n))=((t:ZMod m),(t:ZMod n)) := map_natCast e t
  have flip (x : ZMod m) (y : ZMod n) : lowerRep (e.symm (-x,-y))=lowerRep (e.symm (x,y)) := by
    change lowerRep (e.symm (-(x,y)))=_
    rw [map_neg,lower_neg]
  have low : lowerRep (e.symm ((t:ZMod m),(t:ZMod n)))=t := by rw [←pair,e.symm_apply_apply,lower_small range]
  change t∈{lowerRep (e.symm (a,b)),lowerRep (e.symm (a,-b))}
  simp only [mem_insert,mem_singleton]
  rcases left with h|h <;> rcases right with k|k <;> rw [h,k] at low
  · exact Or.inl low.symm
  · exact Or.inr low.symm
  · exact Or.inr (low.symm.trans (by simpa only [neg_neg] using flip a (-b)))
  · exact Or.inl (low.symm.trans (flip a b))

private theorem actual_sign {A : Type*} [AddGroup A] {x y : A}
    (h : x=y ∨ x= -y) : y=x ∨ y= -x := by
  rcases h with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (neg_neg _).symm

/-- Take any two local representatives whose complete first-third predictions
agree with the supplied readings. If the true local words are unambiguous,
the integer sum belongs to their two-candidate set. -/
theorem from_words {m n p q : ℕ} [Fact m.Prime] [Fact n.Prime] [NeZero (m*n)]
    (co : m.Coprime n) (short : 2*(p+q)<m*n)
    (u v a b : (ZMod m)ˣ) (w z c e : (ZMod n)ˣ)
    (uval : u.val=(p:ZMod m)) (vval : v.val=(q:ZMod m))
    (wval : w.val=(p:ZMod n)) (zval : z.val=(q:ZMod n))
    (gm : u.val∉ambiguous (u.val*v.val)) (gn : w.val∉ambiguous (w.val*z.val))
    (pm : a.val*b.val=u.val*v.val) (pn : c.val*e.val=w.val*z.val)
    (wm : ∀j : ℕ, 0<j → j≤(m+2)/3 → column u j+column v j=column a j+column b j)
    (wn : ∀j : ℕ, 0<j → j≤(n+2)/3 → column w j+column z j=column c j+column e j) :
    p+q∈sums co (a.val+b.val) (c.val+e.val) := by
  apply contains co _ _ short
  · simpa only [uval,vval,Nat.cast_add] using actual_sign (local_sum u v a b gm pm wm)
  · simpa only [wval,zval,Nat.cast_add] using actual_sign (local_sum w z c e gn pn wn)

theorem small_control : sums (m:=13) (n:=257) (by decide) 5 26={1516,1568} := by
  symm
  apply eq_of_subset_of_card_le
  · intro j hj
    rcases mem_insert.mp hj with h|h
    · subst j
      exact contains _ _ _ (by decide) (by decide) (by decide)
    · obtain rfl:=mem_singleton.mp h
      exact contains _ _ _ (by decide) (by decide) (by decide)
  · exact (count ..).trans_eq (by decide)

/-- At the two certified widths all actual 1024-bit prime sums are in the
short interval required by the two-candidate theorem. -/
theorem target_range {p q : ℕ} (hp : p<2^1024) (hq : q<2^1024) :
    2*(p+q)<SumResiduePrimePairs.modulus*PairedGridWordPopulation.width := by
  have large : 4*2^1024 < SumResiduePrimePairs.modulus*PairedGridWordPopulation.width := by decide +kernel
  omega

end PrimeFactors.PairedGridSignedSums
