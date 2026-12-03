import PrimeFactors.CubicDiscriminantFiber

/-! Number of zero Jacobi-symbol readings in one full row of inverse traces. -/
namespace PrimeFactors.CubicDiscriminantFiberCRT

open Finset CubicDiscriminantGate CubicDiscriminantFiber CubicDiscriminantPopulation
open scoped Classical
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def zeros (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (r : ℤ) :=
  univ.filter fun s : ZMod (p*q)=>jacobiSym (disc r (s.val:ℤ)) (p*q)=0

/-- Inclusion-exclusion for the literal integer Jacobi symbol, aggregated at a supplied r. -/
theorem count (co : p.Coprime q) (r : ℤ) :
    let a:=(singular (r:ZMod p)).card
    let b:=(singular (r:ZMod q)).card
    (zeros p q r).card+a*b=q*a+p*b := by
  let A:=singular (r:ZMod p);let B:=singular (r:ZMod q)
  let e:=ZMod.chineseRemainder co
  have cast (s : ZMod (p*q)) : e s=((s.val:ZMod p),(s.val:ZMod q)):=by
    have H:=congrArg e (ZMod.natCast_zmod_val s)
    rw [map_natCast] at H;exact H.symm
  let L:=A×ˢ(univ:Finset (ZMod q));let R:=(univ:Finset (ZMod p))×ˢB
  have E : (zeros p q r).map e.toEquiv.toEmbedding=L∪R := by
    ext z
    obtain ⟨s,rfl⟩:=e.surjective z
    rw [mem_map_equiv,show e.toEquiv.symm (e s)=s by exact e.symm_apply_apply s]
    simp only [zeros,mem_filter,mem_univ,true_and,
      mem_union,L,R,mem_product,and_true,A,B,singular]
    rw [symbol_zero,cast]
    simp [regular_iff]
  have C : L∩R=A×ˢB:=by ext z;simp [L,R,and_assoc]
  have K:=card_union_add_card_inter L R
  rw [←E,card_map,C,card_product] at K
  simp only [L,R,card_product,card_univ,ZMod.card] at K
  dsimp only
  simpa only [A,B,mul_comm A.card q] using K

/-- Away from characteristics two and three the supplied row count at trace 3
has the same two local singular values on both sides. -/
theorem three_count (op : p≠2) (np : p≠3) (oq : q≠2) (nq : q≠3) (co : p.Coprime q) :
    (zeros p q 3).card+4=2*(p+q) := by
  have H:=count co 3
  simp only [Int.cast_ofNat,trace_three op np,trace_three oq nq] at H
  omega

end PrimeFactors.CubicDiscriminantFiberCRT
