import PrimeFactors.AdaptiveDyadicPair
import PrimeFactors.DyadicSignedOrbitCount

/-! # Boolean query lower bound on genuine prime products

One public product remainder fixes a deterministic tree. Each node may ask
any Boolean question. Only the observable answers reach the next node. The
budget applies just to genuine prime inputs that occur in the public fiber. -/

namespace PrimeFactors.DyadicPairQueryLower

open NinthPrefixRefinement (Represents)
open Finset

/-- A terminal answer may arrive before the full budget is used. -/
inductive Tree (Q : Type*) where
  | answer (row : ℕ×ℕ)
  | ask (site : Q) (yes no : Tree Q)

namespace Tree

def run {Q : Type*} : Tree Q → (Q→Bool) → (ℕ×ℕ)×ℕ
  | .answer row,_ => (row,0)
  | .ask j yes no,reply =>
    let out:=if reply j then yes.run reply else no.run reply
    (out.1,out.2+1)

/-- Outputs at leaves affordable within the budget. This excludes unseen
deep leaves that no valid input can reach in the allowed number of calls. -/
noncomputable def affordable {Q : Type*} : ℕ → Tree Q → Finset (ℕ×ℕ)
  | _,.answer row => {row}
  | 0,.ask _ _ _ => ∅
  | k+1,.ask _ yes no => affordable k yes ∪ affordable k no

theorem mem_affordable {Q : Type*} (k : ℕ) (t : Tree Q) (reply : Q→Bool)
    (cap : (t.run reply).2≤k) : (t.run reply).1∈affordable k t := by
  induction k generalizing t with
  | zero =>
    cases t with
    | answer r => simp [run,affordable]
    | ask j yes no => simp only [run] at cap; omega
  | succ k ih =>
    cases t with
    | answer r => simp [run,affordable]
    | ask j yes no =>
      cases b : reply j
      · simp only [run,b,Bool.false_eq_true,if_false] at cap ⊢
        exact mem_union_right _ (ih no (by omega))
      · simp only [run,b,if_true] at cap ⊢
        exact mem_union_left _ (ih yes (by omega))

theorem leaf_bound {Q : Type*} (k : ℕ) (t : Tree Q) : (affordable k t).card≤2^k := by
  induction k generalizing t with
  | zero => cases t <;> simp [affordable]
  | succ k ih =>
    cases t with
    | answer row => simpa [affordable] using (show 1≤2^(k+1) from Nat.two_pow_pos _)
    | ask j yes no =>
      calc
        _ ≤ (affordable k yes).card+(affordable k no).card := card_union_le ..
        _ ≤ 2^k+2^k := Nat.add_le_add (ih yes) (ih no)
        _ = 2^(k+1) := by rw [pow_succ]; omega

end Tree

/-- A public protocol either returns a pair or selects its next query as a
function of earlier Boolean answers, stored most recent first. -/
abbrev Protocol (Q : Type*) := List Bool → (ℕ×ℕ) ⊕ Q

/-- A finite run certifies its own length without imposing termination on
any other history. -/
inductive Stops {Q : Type*} (step : Protocol Q) (reply : Q→Bool) : List Bool→ℕ→(ℕ×ℕ)→Prop where
  | done {h row} (finished : step h=.inl row) : Stops step reply h 0 row
  | more {h j n row} (wants : step h=.inr j)
      (rest : Stops step reply (reply j::h) n row) : Stops step reply h (n+1) row

private def truncated {Q : Type*} (step : Protocol Q) : ℕ→List Bool→Tree Q
  | 0,h => match step h with | .inl row => .answer row | .inr _ => .answer (0,0)
  | k+1,h => match step h with
    | .inl row => .answer row
    | .inr j => .ask j (truncated step k (true::h)) (truncated step k (false::h))

private theorem truncated_run {Q : Type*} {step : Protocol Q} {reply : Q→Bool} {h n row}
    (stops : Stops step reply h n row) (k : ℕ) (fits : n≤k) :
    ((truncated step k h).run reply)=(row,n) := by
  induction stops generalizing k with
  | done done => cases k <;> simp only [truncated,done,Tree.run]
  | @more h j n row ask _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      have tail:=ih k (by omega)
      cases bit : reply j <;> simp [truncated,ask,Tree.run,bit] at tail ⊢ <;> simp only [tail, and_self,eq_self]

private noncomputable def shape {A : Type*} [Neg A] [DecidableEq A] (a b : A) : Finset A := {a,b,-a,-b}

private theorem swap {A : Type*} [Neg A] [DecidableEq A] (a b : A) : shape b a=shape a b := by
  ext x; simp only [shape,mem_insert,mem_singleton]; tauto

private theorem negatives {A : Type*} [InvolutiveNeg A] [DecidableEq A] (a b : A) :
    shape (-a) (-b)=shape a b := by
  ext x; simp only [shape,mem_insert,mem_singleton,neg_neg]; tauto

private noncomputable def label {e : ℕ} (row : ℕ×ℕ) : Finset (ZMod (2^e))ˣ :=
  univ.filter (fun a=>(a:ZMod (2^e))∈shape (row.1:ZMod (2^e)) (row.2:ZMod (2^e)))

private theorem cast_mirror {d u x : ℕ} (pos : 0<d) (eq : u%d=d-(x%d)) :
    (u:ZMod d)=-(x:ZMod d) := by
  calc
    (u:ZMod d) = ((u%d:ℕ):ZMod d) := (ZMod.natCast_mod ..).symm
    _ = ((d-(x%d):ℕ):ZMod d) := by rw [eq]
    _ = -(x:ZMod d) := by rw [Nat.cast_sub (Nat.mod_lt x pos).le]; simp

/-- The arithmetic common-sign/swap output gives the same four-member set
of possible first residues as the unit-group convention. -/
private theorem decoded {e p q : ℕ} {a b : (ZMod (2^e))ˣ} (row : ℕ×ℕ)
    (pa : (p:ZMod (2^e))=a) (qb : (q:ZMod (2^e))=b)
    (correct : Represents (2^e) p q (row.1%2^e) (row.2%2^e)) :
    label row=shape a b := by
  let d:=2^e
  have pos : 0<d:=Nat.two_pow_pos _
  have direct {u x : ℕ} (eq : u%d=x%d) : (u:ZMod d)=x := (ZMod.natCast_eq_natCast_iff ..).mpr eq
  have same : shape (p:ZMod d) (q:ZMod d)=shape (row.1:ZMod d) (row.2:ZMod d) := by
    rcases correct with (⟨l,r⟩|⟨l,r⟩)|(⟨l,r⟩|⟨l,r⟩)
    · rw [direct l,direct r]
    · rw [direct l,direct r,swap]
    · rw [cast_mirror pos l,cast_mirror pos r,negatives]
    · rw [cast_mirror pos l,cast_mirror pos r,negatives,swap]
  change shape (p:ZMod (2^e)) (q:ZMod (2^e))=_ at same
  rw [pa,qb] at same
  ext u
  simp only [label,mem_filter,mem_univ,true_and]
  rw [←same]
  simp only [shape,mem_insert,mem_singleton,Units.ext_iff,Units.val_neg]

/-- Every ordered unit row occurs for two arbitrarily large, distinct odd
primes, with the intended public product remainder. -/
theorem realize {e : ℕ} (r a : (ZMod (2^e))ˣ) (B : ℕ) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧
      (p:ZMod (2^e))=a ∧ (q:ZMod (2^e))=r/a ∧ ((p*q:ℕ):ZMod (2^e))=r := by
  obtain ⟨p,hp,pp,pa⟩:=Nat.forall_exists_prime_gt_and_eq_mod a.isUnit (max B 2)
  obtain ⟨q,hq,qp,qb⟩:=Nat.forall_exists_prime_gt_and_eq_mod (r/a).isUnit p
  have large : 2<p:=lt_of_le_of_lt (le_max_right ..) hp
  refine ⟨p,q,lt_of_le_of_lt (le_max_left ..) hp,hq,pp,qp,pp.odd_of_ne_two (by omega),
    qp.odd_of_ne_two (by omega),pa,qb,?_⟩
  rw [Nat.cast_mul,pa,qb,←Units.val_mul,mul_comm a,div_mul_cancel]

/-- The factor widths are unbounded. Both primes can exceed any fixed lower
bound while occupying their prescribed classes. -/
def Input {e : ℕ} (r : (ZMod (2^e))ˣ) (B p q : ℕ) : Prop :=
  B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ ((p*q:ℕ):ZMod (2^e))=r

/-- At fixed public r the tree has no access to the private input except
through Boolean replies. The answer is a pair of residues modulo 2^e. -/
def Solves {e : ℕ} (r : (ZMod (2^e))ˣ) (B : ℕ) {Q : Type*} (t : Tree Q)
    (reply : ℕ→ℕ→Q→Bool) : Prop :=
  ∀p q, Input r B p q →
    let out:=(t.run (reply p q)).1
    Represents (2^e) p q (out.1%2^e) (out.2%2^e)

/-- The oracle may use any family of Boolean predicates on actual products.
The tree itself is fixed once the public residue and budget are fixed. -/
private theorem covering {e : ℕ} (r : (ZMod (2^e))ˣ) {Q : Type*} (t : Tree Q)
    (reply : ℕ→ℕ→Q→Bool) (k B : ℕ)
    (works : Solves r B t reply) (cap : ∀p q,Input r B p q → (t.run (reply p q)).2≤k) :
    (univ.image (fun a : (ZMod (2^e))ˣ=>shape a (r/a))).card≤2^k := by
  classical
  have sub : univ.image (fun a : (ZMod (2^e))ˣ=>shape a (r/a)) ⊆
      (t.affordable k).image (label (e:=e)) := by
    intro x hx
    obtain ⟨a,_,rfl⟩:=mem_image.mp hx
    obtain ⟨p,q,big,lt,pp,qp,po,qo,pa,qb,rp⟩:=realize r a B
    have input : Input r B p q:=⟨big,lt,pp,qp,po,qo,rp⟩
    exact mem_image.mpr ⟨_,Tree.mem_affordable k t (reply p q) (cap p q input),decoded _ pa qb (works p q input)⟩
  exact (card_le_card sub).trans (card_image_le.trans (Tree.leaf_bound k t))

/-- The extra required query occurs exactly on product classes one and
seven modulo eight. -/
def minimum {e : ℕ} (r : (ZMod (2^e))ˣ) : ℕ :=
  if r.val.val%8=1 ∨ r.val.val%8=7 then e-2 else e-3

private theorem counting_lower {e : ℕ} (depth : 3≤e) (r : (ZMod (2^e))ˣ) {Q : Type*}
    (t : Tree Q) (reply : ℕ→ℕ→Q→Bool) (k B : ℕ)
    (works : Solves r B t reply) (cap : ∀p q,Input r B p q → (t.run (reply p q)).2≤k)
    (census : (univ.image (fun a : (ZMod (2^e))ˣ=>shape a (r/a))).card =
      2^(e-3)+(if r.val.val%8=1 ∨ r.val.val%8=7 then 1 else 0)) : minimum r≤k := by
  have bound:=covering r t reply k B works cap
  rw [census] at bound
  unfold minimum
  split_ifs at bound ⊢ with cls
  · have exp:= (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^(e-3)<2^k by omega)
    omega
  · exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by simpa using bound)

/-- The uniform worst-case cap for a fixed arbitrary tree cannot beat this
many bits, even when correctness and the cap are required only on prime pairs
above any prescribed lower bound. -/
theorem tree_lower {e : ℕ} (depth : 3≤e) (r : (ZMod (2^e))ˣ) {Q : Type*}
    (t : Tree Q) (reply : ℕ→ℕ→Q→Bool) (k B : ℕ)
    (works : Solves r B t reply) (cap : ∀p q,Input r B p q → (t.run (reply p q)).2≤k) :
    minimum r≤k := by
  apply counting_lower depth r t reply k B works cap
  exact DyadicSignedOrbitCount.count depth r

/-- At least one real prime pair in the fixed product residue actually
requires the stated number of answers, for every successful finite tree. -/
theorem hard_product {e : ℕ} (depth : 3≤e) (r : (ZMod (2^e))ˣ) {Q : Type*}
    (t : Tree Q) (reply : ℕ→ℕ→Q→Bool) (B : ℕ) (works : Solves r B t reply) :
    ∃p q,Input r B p q ∧ minimum r≤(t.run (reply p q)).2 := by
  classical
  by_cases zero : minimum r=0
  · obtain ⟨p,q,big,lt,pp,qp,po,qo,_,_,product⟩:=realize r 1 B
    exact ⟨p,q,⟨big,lt,pp,qp,po,qo,product⟩,by rw [zero]; omega⟩
  · by_contra absent
    have cap (p q : ℕ) (input : Input r B p q) : (t.run (reply p q)).2≤minimum r-1 := by
      have neg : ¬minimum r≤(t.run (reply p q)).2:=fun enough=>absent ⟨p,q,input,enough⟩
      omega
    have impossible:=tree_lower depth r t reply (minimum r-1) B works cap
    omega

/-- The lower bound also covers protocols which can keep requesting bits
indefinitely on impossible histories. Truncation leaves all certified
runs of length at most k intact, including early stops. -/
theorem protocol_lower {e : ℕ} (depth : 3≤e) (r : (ZMod (2^e))ˣ) {Q : Type*}
    (step : Protocol Q) (reply : ℕ→ℕ→Q→Bool) (k B : ℕ)
    (works : ∀p q, Input r B p q →
      ∃spent row,Stops step (reply p q) [] spent row ∧ spent≤k ∧
        Represents (2^e) p q (row.1%2^e) (row.2%2^e)) :
    minimum r≤k := by
  let t:=truncated step k []
  have result (p q : ℕ) (input : Input r B p q) :
      let out:=t.run (reply p q)
      out.2≤k ∧ Represents (2^e) p q (out.1.1%2^e) (out.1.2%2^e) := by
    obtain ⟨spent,row,ended,bounded,correct⟩:=works p q input
    change (t.run (reply p q)).2≤k ∧ _
    have eq : t.run (reply p q)=(row,spent):=truncated_run ended k bounded
    rw [eq]; exact ⟨bounded,correct⟩
  exact tree_lower depth r t reply k B (fun p q input=>(result p q input).2)
    (fun p q input=>(result p q input).1)

/-- At the first fine width, three and five need zero queries; one and
seven each need one. The respective fibers have one and two outputs. -/
theorem eight (r : (ZMod (2^3))ˣ) :
    (minimum r=1 ↔ r.val.val%8=1 ∨ r.val.val%8=7) ∧
    (minimum r=0 ↔ r.val.val%8=3 ∨ r.val.val%8=5) ∧
    (DyadicSignedOrbitCount.labels r).card=minimum r+1 := by
  refine ⟨?_,?_,?_⟩
  · exact (show ∀u : (ZMod (2^3))ˣ, minimum u=1 ↔ u.val.val%8=1 ∨ u.val.val%8=7 by decide +kernel) r
  · exact (show ∀u : (ZMod (2^3))ˣ, minimum u=0 ↔ u.val.val%8=3 ∨ u.val.val%8=5 by decide +kernel) r
  · rw [DyadicSignedOrbitCount.count (by decide),minimum]; split_ifs <;> rfl

end PrimeFactors.DyadicPairQueryLower
