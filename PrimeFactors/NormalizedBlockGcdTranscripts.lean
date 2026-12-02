import PrimeFactors.JacobiEighthParity
import Mathlib.Data.Finset.Prod

/-! # What a block-gcd transcript can certify before a split

The public menu admits every unordered pair of its distinct primes. Only
normalized outcomes (unit, whole product, or split) may determine future
queries. We describe every finite path consisting entirely of unit and
whole-product answers. No restriction on sizes of the query integers is used. -/

namespace PrimeFactors.NormalizedBlockGcdTranscripts

open Finset
open scoped Classical

abbrev Policy := List Bool → ℕ

/-- False denotes a unit gcd and true the whole hidden product. Queries
depend on the complete list of earlier normalized answers. -/
def agrees (query : Policy) (path : List Bool) (p q : ℕ) : Prop :=
  ∀i : Fin path.length, (p*q).gcd (query (path.take i.val)) = if path.get i then p*q else 1

/-- The divisibility signature for one possible prime on the given path. -/
noncomputable def cell (P : Finset ℕ) (query : Policy) (path : List Bool) : Finset ℕ :=
  P.filter fun p=>∀i : Fin path.length, decide (p∣query (path.take i.val))=path.get i

private theorem split_free {p q A : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (full : Bool) :
    (p*q).gcd A=(if full then p*q else 1) ↔ decide (p∣A)=full ∧ decide (q∣A)=full := by
  cases full with
  | false =>
    change (p*q).Coprime A ↔ _
    simp only [Nat.coprime_mul_iff_left,pp.coprime_iff_not_dvd,qp.coprime_iff_not_dvd,decide_eq_false_iff_not]
  | true =>
    simp only [if_true,decide_eq_true_eq,Nat.gcd_eq_left_iff_dvd]
    exact ⟨fun h=>⟨dvd_trans (dvd_mul_right ..) h,dvd_trans (dvd_mul_left ..) h⟩,
      fun h=>((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd h.1 h.2⟩

/-- The complete set of ordered compatible pairs is the off-diagonal of
one cell, including on adaptively chosen finite paths. -/
theorem compatible {P : Finset ℕ} (prime : ∀p∈P,p.Prime) (query : Policy) (path : List Bool) (p q : ℕ) :
    p∈P ∧ q∈P ∧ p≠q ∧ agrees query path p q ↔ (p,q)∈(cell P query path).offDiag := by
  simp only [mem_offDiag,cell,mem_filter]
  constructor
  · rintro ⟨hp,hq,ne,run⟩
    have both (i : Fin path.length):= (split_free (prime p hp) (prime q hq) ne (path.get i)).mp (run i)
    exact ⟨⟨hp,fun i=>(both i).1⟩,⟨hq,fun i=>(both i).2⟩,ne⟩
  · rintro ⟨⟨hp,pa⟩,⟨hq,qa⟩,ne⟩
    exact ⟨hp,hq,ne,fun i=>(split_free (prime p hp) (prime q hq) ne (path.get i)).mpr ⟨pa i,qa i⟩⟩

/-- The per-prime bit whose exclusive-or is the discrepancy of an actual
inclusive Jacobi prefix below the hidden product. -/
def part (T p : ℕ) : Bool := decide (T/p%2=1)

theorem discrepancy {p q T : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (below : T<p*q) :
    (JacobiEighthParity.characterSum (p*q) T:ZMod 2)≠(T:ZMod 2) ↔ part T p≠part T q := by
  have law:=JacobiEighthParity.parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) T
  rw [FractionalNonunitPrefix.count_to pp qp ne T below] at law
  have eq : (JacobiEighthParity.characterSum (p*q) T:ZMod 2)=(T:ZMod 2) ↔
      ((T/p+T/q:ℕ):ZMod 2)=0 := by
    constructor
    · intro same
      rw [same] at law
      exact add_left_cancel (law.trans (add_zero _).symm)
    · intro zero
      simpa only [zero,add_zero] using law
  rw [ne_eq,eq]
  have z : ((T/p+T/q:ℕ):ZMod 2)=0 ↔ (T/p+T/q)%2=0:=(ZMod.natCast_eq_natCast_iff ..)
  rw [z]
  unfold part
  generalize T/p=u
  generalize T/q=v
  by_cases a : u%2=1 <;> by_cases b : v%2=1 <;> simp [a,b] <;> omega

/-- Certainty of a positive exclusive-or on an attainable cell determines
the unordered pair, and this condition is sufficient. -/
theorem positive_iff {C : Finset ℕ} (h : ℕ→Bool) {p q : ℕ} (hp : p∈C) (hq : q∈C) (ne : p≠q) :
    (∀a∈C,∀b∈C,a≠b→h a≠h b) ↔ C={p,q} ∧ h p≠h q := by
  constructor
  · intro yes
    have opposite:=yes p hp q hq ne
    refine ⟨?_,opposite⟩
    ext x; simp only [mem_insert,mem_singleton]
    constructor
    · intro hx; by_contra absent
      obtain ⟨a,b⟩:=not_or.mp absent
      have ap:=yes x hx p hp a
      have bp:=yes x hx q hq b
      cases ex : h x <;> cases ep : h p <;> cases eq : h q <;> simp_all
    · rintro (rfl|rfl) <;> assumption
  · rintro ⟨rfl,diff⟩ a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> tauto

/-- A zero discrepancy is certain exactly on constant-label cells. -/
theorem negative_iff {C : Finset ℕ} (h : ℕ→Bool) {p : ℕ} (hp : p∈C) :
    (∀a∈C,∀b∈C,a≠b→h a=h b) ↔ ∀a∈C,h a=h p := by
  constructor
  · intro all a ha; by_cases eq : a=p
    · rw [eq]
    · exact all a ha p hp eq
  · intro mono a ha b hb _; exact (mono a ha).trans (mono b hb).symm

/-- Both counts are for ordered distinct primes and therefore give the
exact conditional probability under the uniform pair model. -/
theorem counts (C : Finset ℕ) (h : ℕ→Bool) :
    let r:=(C.filter fun x=>h x=true).card
    let s:=(C.filter fun x=>h x=false).card
    (C.offDiag.filter (fun x=>h x.1≠h x.2)).card=2*r*s ∧
    C.offDiag.card=C.card*(C.card-1) ∧ r+s=C.card := by
  let R:=C.filter (fun x=>h x=true)
  let S:=C.filter (fun x=>h x=false)
  have dis : Disjoint R S:=by
    apply disjoint_left.mpr; intro x hR hS
    exact Bool.noConfusion ((mem_filter.mp hR).2.symm.trans (mem_filter.mp hS).2)
  have all : R∪S=C:=by
    ext x; cases e : h x <;> simp [R,S,e]
  have event : C.offDiag.filter (fun x=>h x.1≠h x.2)=(R×ˢS)∪(S×ˢR) := by
    ext x
    simp only [mem_filter,mem_offDiag,mem_union,mem_product,R,S]
    by_cases ne : x.1=x.2
    · cases e : h x.2 <;> simp [ne,e]
    · cases e : h x.1 <;> cases f : h x.2 <;> simp [ne,e,f]
  change _=2*R.card*S.card ∧ _ ∧ R.card+S.card=C.card
  rw [event,card_union_of_disjoint (disjoint_product.mpr (Or.inl dis)),card_product,card_product,
    offDiag_card,Nat.mul_sub,Nat.mul_one]
  exact ⟨by ring,rfl,(card_union_of_disjoint dis).symm.trans (congrArg card all)⟩

/-- Twice the count of positive discrepancies is at most the square of
the remaining menu size. This bounds positive predictions even on very
large cells where pairs have been sampled without replacement. -/
theorem positive_ceiling (C : Finset ℕ) (h : ℕ→Bool) :
    2*(C.offDiag.filter (fun x=>h x.1≠h x.2)).card≤C.card^2 := by
  obtain ⟨n,_,total⟩:=counts C h
  rw [n,←total]
  exact_mod_cast (show 2*(2*((C.filter fun x=>h x=true).card:ℤ)*(C.filter fun x=>h x=false).card)≤
      (((C.filter fun x=>h x=true).card:ℤ)+(C.filter fun x=>h x=false).card)^2 by
    nlinarith only [sq_nonneg (((C.filter fun x=>h x=true).card:ℤ)-(C.filter fun x=>h x=false).card)])

/-- The probability statement for actual signed prefixes on a fixed path.
Both numerator and denominator count the ordered possibilities explicitly. -/
theorem observed_counts {P : Finset ℕ} (prime : ∀p∈P,p.Prime) (query : Policy) (path : List Bool) (T : ℕ)
    (short : ∀p∈P,∀q∈P,p≠q→T<p*q) :
    let C:=cell P query path
    let A:=P.offDiag.filter (fun x=>agrees query path x.1 x.2)
    let r:=(C.filter fun x=>part T x=true).card
    let s:=(C.filter fun x=>part T x=false).card
    (A.filter (fun x=>(JacobiEighthParity.characterSum (x.1*x.2) T:ZMod 2)≠(T:ZMod 2))).card=2*r*s ∧
      A.card=C.card*(C.card-1) := by
  let C:=cell P query path
  have pair_set : P.offDiag.filter (fun x=>agrees query path x.1 x.2)=C.offDiag := by
    ext x; rcases x with ⟨p,q⟩
    simp only [mem_filter,mem_offDiag]
    have eq:=(compatible prime query path p q).trans mem_offDiag
    exact and_assoc.trans ((and_congr_right (fun _=>and_assoc)).trans eq)
  dsimp only
  rw [pair_set]
  have truth : (C.offDiag.filter (fun x=>(JacobiEighthParity.characterSum (x.1*x.2) T:ZMod 2)≠(T:ZMod 2)))=
      C.offDiag.filter (fun x=>part T x.1≠part T x.2) := by
    apply filter_congr; intro x hx
    obtain ⟨p,q,ne⟩:=mem_offDiag.mp hx
    have pp:=(mem_filter.mp p).1
    have qp:=(mem_filter.mp q).1
    exact discrepancy (prime _ pp) (prime _ qp) ne (short _ pp _ qp ne)
  rw [truth]
  have total:=counts C (part T)
  exact ⟨total.1,total.2.1⟩

private noncomputable def smallPolicy (path : List Bool) : ℕ :=
  if path=[] then 13*17 else if path=[false] then 7 else 13

/-- The checked product 55 gives a positive discrepancy at nine. Two
successive unit replies eliminate the other three menu primes. -/
theorem control :
    let P:Finset ℕ:={5,7,11,13,17}
    cell P smallPolicy [false,false]={5,11} ∧ agrees smallPolicy [false,false] 5 11 ∧
    (JacobiEighthParity.characterSum 55 9:ZMod 2)≠(9:ZMod 2) := by
  refine ⟨?_,?_,?_⟩
  · ext x
    simp only [cell,mem_filter,mem_insert,mem_singleton,show [false,false].length=2 by rfl,
      Fin.forall_fin_succ,List.get_cons_zero,List.get_cons_succ,Fin.val_zero,Fin.val_succ,List.take_zero]
    simp only [smallPolicy,List.take_succ_cons,List.take_zero,decide_eq_false_iff_not]
    constructor
    · rintro ⟨H,answers⟩; rcases H with rfl|rfl|rfl|rfl|rfl <;> revert answers <;> decide +kernel
    · rintro (rfl|rfl) <;> decide +kernel
  · intro j; fin_cases j <;> decide +kernel
  · exact (discrepancy (p:=5) (q:=11) (T:=9) (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

/-- Product-dependent admissibility changes the answer. In this example a
public residue leaves four products and certifies the positive discrepancy
at 22 before any gcd query. -/
theorem product_panel_control :
    let P:Finset ℕ:={5,7,11,13}
    let A:=P.offDiag.filter (fun x=>(x.1*x.2)%3=2)
    A.image (fun x=>x.1*x.2)={35,65,77,143} ∧
      ∀x∈A,x.1.Prime ∧ x.2.Prime ∧ x.1≠x.2 ∧ 22<x.1*x.2 ∧ part 22 x.1≠part 22 x.2 := by decide +kernel

end PrimeFactors.NormalizedBlockGcdTranscripts
