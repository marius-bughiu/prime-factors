import PrimeFactors.CubicHasseContent
import PrimeFactors.ReciprocalSumCharacter

/-! Quadratic characters select which rational CM fields can contribute
exactly one prime to the cubic content, conditional on their local CM laws. -/
noncomputable section
namespace PrimeFactors.CubicHasseCMCoverage

open Polynomial Finset CubicHasseContent CubicHasseSeparation
open scoped Polynomial Classical
open private reciprocity from PrimeFactors.ReciprocalSumCharacter

/-- Squarefree radicands. For odd denominators these give the same
quadratic signs as the respective fundamental discriminants. -/
noncomputable def fields : Finset ℤ := {-1,-2,-3,-7,-11,-19,-43,-67,-163}

def modulus : ℕ := 8*3*7*11*19*43*67*163

/-- Deuring's reduction criterion in the form needed by the finite
content theorem, at a good unramified prime. -/
def LocalLaw (F : ℤ[X]) (D : ℤ) (p : ℕ) :=
  (((reduction F p)^((p-1)/2)).coeff (p-1)=0 ↔ jacobiSym D p = -1)

/-- For one good CM model the proper-content criterion is exactly the
public Jacobi sign. The two local character signs must be nonzero. -/
theorem one_field {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (op : Odd p) (oq : Odd q)
    (diff : p≠q) (pq : p<2*q) (qp : q<2*p) {F : ℤ[X]} (deg : F.natDegree≤3)
    (sp : SmoothAt F p) (sq : SmoothAt F q) (D : ℤ)
    (up : D.gcd p=1) (uq : D.gcd q=1) (lp : LocalLaw F D p) (lq : LocalLaw F D q) :
    (coefficientContent F (p*q)=p ∨ coefficientContent F (p*q)=q) ↔
      jacobiSym D (p*q)= -1 := by
  have spec := (spectrum op oq diff pq qp deg sp sq 0 (last:=cutoff (p*q)) le_rfl).2
  rw [spec,jacobiSym.mul_right]
  unfold LocalLaw at lp lq
  simp only [localPart,lp,lq]
  have pp := (Fact.out : p.Prime).one_lt
  have qq := (Fact.out : q.Prime).one_lt
  have left : p*q≠p := by exact ne_of_gt (by nlinarith)
  have right : p*q≠q := by exact ne_of_gt (by nlinarith)
  rcases jacobiSym.eq_one_or_neg_one up with plus|minus <;>
    rcases jacobiSym.eq_one_or_neg_one uq with good|bad <;>
    simp_all
  omega

private lemma dyadic {n : ℕ} (odd : Odd n) :
    (jacobiSym (-1) n ≠ -1 ∧ jacobiSym (-2) n ≠ -1) ↔ IsSquare (n:ZMod 8) := by
  rw [jacobiSym.at_neg_one odd,jacobiSym.at_neg_two odd,ZMod.χ₄_nat_eq_if_mod_four,
    ZMod.χ₈'_nat_eq_if_mod_eight,←ZMod.natCast_mod n 8]
  have one := Nat.odd_iff.mp odd
  rw [one,show n%4=(n%8)%4 by omega]
  have cases : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rcases cases with e|e|e|e <;> rw [e] <;> decide +kernel

private lemma odd_field {l n : ℕ} [Fact l.Prime] (three : l%4=3) (odd : Odd n) :
    jacobiSym (-(l:ℤ)) n≠ -1 ↔ IsSquare (n:ZMod l) := by
  rw [←reciprocity three odd,ne_eq,ZMod.nonsquare_iff_jacobiSym_eq_neg_one,not_not,Int.cast_natCast]

private lemma crt_square {m l : ℕ} (co : m.Coprime l) (n : ℕ) :
    IsSquare (n:ZMod (m*l)) ↔ IsSquare (n:ZMod m) ∧ IsSquare (n:ZMod l) := by
  let e:=ZMod.chineseRemainder co
  constructor
  · rintro ⟨x,hx⟩
    have eq := congrArg e hx
    rw [map_natCast,map_mul] at eq
    exact ⟨⟨(e x).1,congrArg Prod.fst eq⟩,⟨(e x).2,congrArg Prod.snd eq⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨e.symm (a,b),e.injective ?_⟩
    rw [map_natCast,map_mul,e.apply_symm_apply]
    exact Prod.ext ha hb

/-- No negative sign among the nine rational CM fields iff the observed
odd residue is a square in the fixed modulus. -/
theorem all_agree {n : ℕ} (odd : Odd n) :
    (∀ D∈fields, jacobiSym D n ≠ -1) ↔ IsSquare (n : ZMod modulus) := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 11) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 19) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 43) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 67) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  simp only [fields,forall_mem_insert,mem_singleton,forall_eq]
  unfold modulus
  rw [crt_square (m:=8*3*7*11*19*43*67) (l:=163) (by decide +kernel),
    crt_square (m:=8*3*7*11*19*43) (l:=67) (by decide +kernel),
    crt_square (m:=8*3*7*11*19) (l:=43) (by decide +kernel),
    crt_square (m:=8*3*7*11) (l:=19) (by decide +kernel),
    crt_square (m:=8*3*7) (l:=11) (by decide +kernel),
    crt_square (m:=8*3) (l:=7) (by decide +kernel),crt_square (m:=8) (l:=3) (by decide +kernel)]
  have l3:=odd_field (l:=3) (by decide) odd
  have l7:=odd_field (l:=7) (by decide) odd
  have l11:=odd_field (l:=11) (by decide) odd
  have l19:=odd_field (l:=19) (by decide) odd
  have l43:=odd_field (l:=43) (by decide) odd
  have l67:=odd_field (l:=67) (by decide) odd
  have l163:=odd_field (l:=163) (by decide) odd
  push_cast at l3 l7 l11 l19 l43 l67 l163
  have d:=dyadic odd
  rw [←l163,←l67,←l43,←l19,←l11,←l7,←l3,←d]
  simp only [and_assoc]

/-- The good, unramified nine-field menu contains a proper-content model
exactly off the square residues of the conductor. The model family can be
chosen beforehand; its local CM identification is the explicit input. -/
theorem menu {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (op : Odd p) (oq : Odd q)
    (diff : p≠q) (pq : p<2*q) (qp : q<2*p) (model : ℤ→ℤ[X])
    (good : ∀D∈fields,(model D).natDegree≤3 ∧ SmoothAt (model D) p ∧ SmoothAt (model D) q ∧
      D.gcd p=1 ∧ D.gcd q=1 ∧ LocalLaw (model D) D p ∧ LocalLaw (model D) D q) :
    (∃D∈fields,coefficientContent (model D) (p*q)=p ∨ coefficientContent (model D) (p*q)=q) ↔
      ¬IsSquare ((p*q:ℕ):ZMod modulus) := by
  rw [←all_agree (op.mul oq)]
  push_neg
  refine exists_congr fun D=>and_congr_right (fun mem=>?_)
  obtain ⟨de,sp,sq,up,uq,lp,lq⟩:=good D mem
  exact one_field op oq diff pq qp de sp sq D up uq lp lq

end PrimeFactors.CubicHasseCMCoverage
