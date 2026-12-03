import PrimeFactors.NormalizedRowExceptionBudget
import PrimeFactors.OddGridProfileMultiplicity
import Mathlib.Data.ZMod.QuotientGroup

/-! Independent local sign and swap choices give an exact multiplicity for the
combined residue word. A half interval contains exactly one of each opposite pair. -/
namespace PrimeFactors.PairedGridWordMultiplicity

open Finset OddPrefixShiftKernel NormalizedRowExceptionBudget
open scoped Classical

/-- The possible first coordinates of an unordered pair with an unknown common sign. -/
noncomputable def choices {A : Type*} [Neg A] (a b : A) : Finset A := {a,b,-a,-b}

theorem choices_card {A : Type*} [Neg A] (a b : A) : (choices a b).card≤4 := by
  unfold choices
  calc _ ≤ _ := card_insert_le ..
       _ ≤ _ := Nat.succ_le_succ (card_insert_le ..)
       _ ≤ _ := Nat.succ_le_succ (Nat.succ_le_succ (card_insert_le ..))
       _ = 4 := by simp

private theorem choices_neg {A : Type*} [InvolutiveNeg A] {a b x : A} (h : x∈choices a b) : -x∈choices a b := by
  simp only [choices,mem_insert,mem_singleton] at h ⊢
  rcases h with rfl|rfl|rfl|rfl <;> simp

/-- A nonambiguous partial word constrains its first coordinate to the same
four signed candidates as the complete word. -/
theorem of_same_third {d : ℕ} [Fact d.Prime] (a b c e : (ZMod d)ˣ)
    (good : a.val∉ambiguous (a.val*b.val)) (prod : c.val*e.val=a.val*b.val)
    (word : ∀j : ℕ, 0<j → j≤(d+2)/3 → column a j+column b j=column c j+column e j) :
    c.val∈choices a.val b.val := by
  have equiv : Equivalent a.val b.val c.val e.val := by
    by_contra h
    exact good (mem_filter.mpr ⟨mem_univ _,a,b,c,e,rfl,rfl,prod,h,word⟩)
  simp only [choices,mem_insert,mem_singleton]
  rcases equiv with ⟨ac,_⟩|⟨_,bc⟩|⟨ac,_⟩|⟨_,bc⟩
  · exact Or.inl ac.symm
  · exact Or.inr (Or.inl bc.symm)
  · exact Or.inr (Or.inr (Or.inl (by simp [ac])))
  · exact Or.inr (Or.inr (Or.inr (by simp [bc])))

open private signed_word from PrimeFactors.OddGridProfileMultiplicity

/-- The good local word gives exactly the signed orbit when the two candidates
have equal product. This includes the two-element diagonal cases. -/
theorem same_third_iff {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : (ZMod d)ˣ)
    (good : a.val∉ambiguous (a.val*b.val)) (prod : c.val*e.val=a.val*b.val) :
    (∀j : ℕ, 0<j → j≤(d+2)/3 → column a j+column b j=column c j+column e j) ↔
      c.val∈choices a.val b.val := by
  refine ⟨of_same_third a b c e good prod,?_⟩
  have unitprod : c*e=a*b:=Units.ext prod
  have swap (u v : (ZMod d)ˣ) : OddGridProfileMultiplicity.word u v=OddGridProfileMultiplicity.word v u := by
    funext j; exact add_comm ..
  suffices known : c.val∈choices a.val b.val → OddGridProfileMultiplicity.word a b=OddGridProfileMultiplicity.word c e by
    exact fun h j _ _=>congrFun (known h) (j:ZMod d)
  simp only [choices,mem_insert,mem_singleton]
  rintro (h|h|h|h)
  · have eq : c=a:=Units.ext h
    subst c; rw [mul_left_cancel unitprod]
  · have eq : c=b:=Units.ext h
    subst c; rw [mul_comm a b] at unitprod
    rw [mul_left_cancel unitprod]; exact swap ..
  · have eq : c= -a:=Units.ext h
    subst c
    have other : e= -b:=mul_left_cancel (show (-a)*e=(-a)*(-b) by simpa using unitprod)
    subst e; exact (signed_word odd a b).symm
  · have eq : c= -b:=Units.ext h
    subst c
    have other : e= -a:=mul_left_cancel (show (-b)*e=(-b)*(-a) by simpa [mul_comm a b] using unitprod)
    subst e; exact (swap a b).trans (signed_word odd b a).symm

/-- Residue classes giving a permitted local coordinate at both coprime widths. -/
noncomputable def joined {m n : ℕ} (co : m.Coprime n) (a b : ZMod m) (c e : ZMod n) :=
  ((choices a b) ×ˢ (choices c e)).map (ZMod.chineseRemainder co).symm.toEquiv.toEmbedding

theorem joined_iff {m n : ℕ} (co : m.Coprime n) (a b : ZMod m) (c e : ZMod n) (x : ZMod (m*n)) :
    x∈joined co a b c e ↔ ((ZMod.chineseRemainder co) x).1∈choices a b ∧
      ((ZMod.chineseRemainder co) x).2∈choices c e := by
  change _ ∈ Finset.map _ _ ↔ _
  rw [mem_map_equiv,mem_product]
  rfl

/-- Test the two local words against an abstract joint residue. Both
products are specified in their local rings, and both reference words must
have a single signed unordered orbit. -/
theorem paired_words {m n : ℕ} [Fact m.Prime] [Fact n.Prime] (co : m.Coprime n)
    (mo : Odd m) (no : Odd n) (a b u v : (ZMod m)ˣ) (c e w z : (ZMod n)ˣ)
    (ga : a.val∉ambiguous (a.val*b.val)) (gc : c.val∉ambiguous (c.val*e.val))
    (pm : u.val*v.val=a.val*b.val) (pn : w.val*z.val=c.val*e.val) :
    ((∀j : ℕ, 0<j → j≤(m+2)/3 → column a j+column b j=column u j+column v j) ∧
      (∀j : ℕ, 0<j → j≤(n+2)/3 → column c j+column e j=column w j+column z j)) ↔
      (ZMod.chineseRemainder co).symm (u.val,w.val)∈joined co a.val b.val c.val e.val := by
  rw [same_third_iff mo a b u v ga pm,same_third_iff no c e w z gc pn,joined_iff,
    RingEquiv.apply_symm_apply]

theorem joined_card {m n : ℕ} (co : m.Coprime n) (a b : ZMod m) (c e : ZMod n) :
    (joined co a b c e).card=(choices a b).card*(choices c e).card := by simp [joined]

theorem joined_bound {m n : ℕ} (co : m.Coprime n) (a b : ZMod m) (c e : ZMod n) :
    (joined co a b c e).card≤16 := by
  rw [joined_card]
  exact Nat.mul_le_mul (choices_card ..) (choices_card ..)

/-- A symmetric nonzero set modulo an odd number splits equally between its
two halves. The strict lower half uses the canonical integer representative. -/
theorem half_card {M : ℕ} [NeZero M] (od : Odd M) (S : Finset (ZMod M))
    (nz : 0∉S) (closed : ∀x∈S,-x∈S) :
    2*(S.filter fun x=>2*x.val<M).card=S.card := by
  classical
  let L:=S.filter fun x=>2*x.val<M
  let H:=S.filter fun x=>¬2*x.val<M
  have flip (x : ZMod M) (hx : x∈S) : 2*(-x).val<M ↔ ¬2*x.val<M := by
    letI : NeZero x:=⟨fun h=>nz (h ▸ hx)⟩
    rw [ZMod.val_neg_of_ne_zero]
    have :=x.val_lt
    obtain ⟨t,ht⟩:=od
    omega
  have eq : L.card=H.card := by
    apply card_bij (fun x _ => -x)
    · intro x hx
      obtain ⟨xs,low⟩:=mem_filter.mp hx
      exact mem_filter.mpr ⟨closed x xs,fun h=>(flip x xs).mp h low⟩
    · intro x _ y _ h; exact neg_injective h
    · intro y hy
      obtain ⟨ys,high⟩:=mem_filter.mp hy
      exact ⟨-y,mem_filter.mpr ⟨closed y ys,(flip y ys).mpr high⟩,neg_neg y⟩
  have split : L.card+H.card=S.card := filter_card_add_filter_neg_card_eq_card ..
  change 2*L.card=S.card
  omega

/-- Exactly half the joined representatives lie below half the product width.
Nonzero inputs at the first width suffice, even when local signs coincide. -/
theorem half_joined {m n : ℕ} [NeZero (m*n)] (co : m.Coprime n) (odd : Odd (m*n))
    {a b : ZMod m} (an : a≠0) (bn : b≠0) (c e : ZMod n) :
    2*((joined co a b c e).filter fun x=>2*x.val<m*n).card=(choices a b).card*(choices c e).card := by
  rw [←joined_card]
  apply half_card odd
  · intro h
    have first:=((joined_iff ..).mp h).1
    simp [choices,an,bn,an.symm,bn.symm] at first
  · intro x hx
    obtain ⟨ha,hc⟩:=(joined_iff ..).mp hx
    apply (joined_iff ..).mpr
    rw [map_neg]
    exact ⟨choices_neg ha,choices_neg hc⟩

end PrimeFactors.PairedGridWordMultiplicity
