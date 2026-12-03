import PrimeFactors.CubicOrderedSplit
import PrimeFactors.FermatPowerBirthday
import Mathlib.GroupTheory.Perm.Sign

/-! CRT partitions of ordered stationary triples by both local permutations. -/
namespace PrimeFactors.CubicOrderedSplit

open Finset Equiv
open scoped Classical
abbrev U (m : ℕ) := (ZMod m)ˣ
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def drawCRT (ne : p≠q) : (U (p*q)×U (p*q)) ≃ (U p×U p)×(U q×U q) :=
  let e:=(FermatPowerBirthday.crt (Fact.out : p.Prime) (Fact.out : q.Prime) ne).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm ..)

noncomputable def cell (ne : p≠q) (labels : Label×Label) :=
  ((pairs (U p) q labels.1)×ˢ(pairs (U q) p labels.2)).map (drawCRT ne).symm.toEmbedding


noncomputable def admissible (ne : p≠q) :=
  ((pairs (U p) 1 1)×ˢ(pairs (U q) 1 1)).map (drawCRT ne).symm.toEmbedding

/-- Two independent units completed by the reciprocal of their product,
conditioned on three distinct residues in each prime component. -/
theorem admissible_count (ne : p≠q) :
    (admissible ne).card=idCount (p-1) 1*idCount (q-1) 1 := by
  rw [admissible,card_map,card_product,pair_count,pair_count,exact_count _ (by decide : 0<1),
    exact_count _ (by decide : 0<1),ZMod.card_units,ZMod.card_units]
  simp [predicted]

private theorem cell_iff (ne : p≠q) (z : U (p*q)×U (p*q)) (st : Label×Label) :
    z∈cell ne st ↔ (drawCRT ne z).1∈pairs (U p) q st.1 ∧ (drawCRT ne z).2∈pairs (U q) p st.2 := by
  rw [cell,mem_map_equiv,mem_product];rfl

theorem cell_count (ne : p≠q) (st : Label×Label) :
    (cell ne st).card=predicted (p-1) q st.1*predicted (q-1) p st.2 := by
  rw [cell,card_map,card_product,pair_count,pair_count,exact_count _ (Fact.out : q.Prime).pos,
    exact_count _ (Fact.out : p.Prime).pos,ZMod.card_units,ZMod.card_units]

private theorem named_map {G H : Type*} [CommGroup G] [CommGroup H] (f : G→*H) (z : G×G) (i : Fin 3) :
    f (named z i)=named (f z.1,f z.2) i := by
  fin_cases i <;> simp [named,map_mul,map_inv]

/-- An actual product-index match on the supplied global positions exists
exactly when the two local position permutations coincide. -/
theorem named_match (ne : p≠q) {st : Label×Label} {z : U (p*q)×U (p*q)} (h : z∈cell ne st)
    (s : Label) : follows (p*q) s z ↔ st.1=s ∧ st.2=s := by
  let e:=FermatPowerBirthday.crt (Fact.out : p.Prime) (Fact.out : q.Prime) ne
  let f:=(MonoidHom.fst (U p) (U q)).comp e.toMonoidHom
  let g:=(MonoidHom.snd (U p) (U q)).comp e.toMonoidHom
  obtain ⟨hl,hr⟩:=(cell_iff ne z st).mp h
  obtain ⟨il,L⟩:=(pair_iff _).mp hl
  obtain ⟨ir,R⟩:=(pair_iff _).mp hr
  let u:=(f z.1,f z.2);let v:=(g z.1,g z.2)
  change Function.Injective (named u) at il
  change Function.Injective (named v) at ir
  change follows q st.1 u at L;change follows p st.2 v at R
  have P {l : ℕ} [Fact l.Prime] (x : U l) : x^l=x := by apply Units.ext;exact ZMod.pow_card ..
  have left (i) : f ((named z i)^(p*q))=(named u i)^q := by rw [map_pow,named_map,pow_mul,P]
  have right (i) : g ((named z i)^(p*q))=(named v i)^p := by
    rw [map_pow,named_map];exact (congrArg (fun k : ℕ=>(named v i)^k) (Nat.mul_comm p q)).trans (by rw [pow_mul,P])
  constructor
  · intro test;constructor <;> apply Equiv.ext <;> intro i
    · apply il
      calc _=(named u i)^q:=(L i).symm
           _=f ((named z i)^(p*q)):=(left i).symm
           _=named u (s i):=(congrArg f (test i)).trans (named_map f z _)
    · apply ir
      calc _=(named v i)^p:=(R i).symm
           _=g ((named z i)^(p*q)):=(right i).symm
           _=named v (s i):=(congrArg g (test i)).trans (named_map g z _)
  · rintro ⟨a,b⟩ i
    apply e.injective;apply Prod.ext
    · change f _=f _;rw [left,named_map,←a];exact L i
    · change g _=g _;rw [right,named_map,←b];exact R i

noncomputable def disagreements (parityOnly : Bool) : Finset (Label×Label) := univ.filter (fun st =>
  if parityOnly then Equiv.Perm.sign st.1≠Equiv.Perm.sign st.2 else st.1≠st.2)

noncomputable def discord (ne : p≠q) (parityOnly : Bool) :=
  (disagreements parityOnly).biUnion (cell ne)

/-- Any unequal local permutations and the narrower opposite-sign event,
both counted on the same original ordered sample. -/
theorem discord_count (ne : p≠q) (parityOnly : Bool) :
    (discord ne parityOnly).card=∑ st∈disagreements parityOnly,
      predicted (p-1) q st.1*predicted (q-1) p st.2 := by
  have dis : ((disagreements parityOnly):Set (Label×Label)).PairwiseDisjoint (cell ne) := by
    intro st _ uv _ diff;apply disjoint_left.mpr
    intro z h k;obtain ⟨L,R⟩:=(cell_iff ne z st).mp h;obtain ⟨U,V⟩:=(cell_iff ne z uv).mp k
    by_cases same : st.1=uv.1
    · exact disjoint_left.mp (label_disjoint (fun e=>diff (Prod.ext same e))) R V
    · exact disjoint_left.mp (label_disjoint same) L U
  rw [discord,card_biUnion dis]
  exact sum_congr rfl fun st _=>cell_count ne st


private noncomputable def tag (s : Label) : Fin 3 := if s.support.card=0 then 0 else if s.support.card=2 then 1 else 2
private def pack (m j : ℕ) : Fin 3→ℕ := ![idCount m j,swapCount m j,cycleCount m j]

private theorem pack_eq (m j : ℕ) (s : Label) : predicted m j s=pack m j (tag s) := by
  by_cases a : s.support.card=0 <;> by_cases b : s.support.card=2 <;> simp [predicted,pack,tag,a,b]

private noncomputable def types (b : Bool) : Multiset (Fin 3×Fin 3) :=
  (disagreements b).val.map (fun st=>(tag st.1,tag st.2))
private noncomputable def copies (k i j : ℕ) := Multiset.replicate k ((i:Fin 3),(j:Fin 3))

private theorem inventory (b : Bool) :
    types b=copies 3 0 1+copies 3 1 0+copies 6 1 2+copies 6 2 1+
      (if b then 0 else copies 2 0 2+copies 2 2 0+copies 6 1 1+copies 2 2 2) := by
  cases b <;> decide +kernel

/-- Opposite parity is the transpositions on exactly one side. Full
disagreement adds unequal transpositions and unequal even permutations. -/
theorem classified (ne : p≠q) (b : Bool) :
    let I:=idCount (p-1) q; let T:=swapCount (p-1) q; let C:=cycleCount (p-1) q
    let i:=idCount (q-1) p; let t:=swapCount (q-1) p; let c:=cycleCount (q-1) p
    (discord ne b).card=3*T*(i+2*c)+3*t*(I+2*C)+
      (if b then 0 else 6*T*t+2*(I*c+C*i+C*c)) := by
  rw [discord_count];simp_rw [pack_eq]
  let weight (z : Fin 3×Fin 3):=pack (p-1) q z.1*pack (q-1) p z.2
  have eq : (∑ st∈disagreements b,pack (p-1) q (tag st.1)*pack (q-1) p (tag st.2)) =
      ((types b).map weight).sum := by
    unfold types Finset.sum;rw [Multiset.map_map];rfl
  rw [eq,inventory]
  cases b <;> simp [copies,weight,pack,Multiset.sum_replicate] <;> ring

end PrimeFactors.CubicOrderedSplit
