import PrimeFactors.CubicHasseQuadraticCM
import PrimeFactors.CubicHasseCMCoverageCount

/-! The additional CM field contributes the independent conductor-five sign. -/
noncomputable section
namespace PrimeFactors.CubicHasseQuadraticCMCoverage

open Finset CubicHasseCMCoverage CubicHasseQuadraticCM
open private crt_square from PrimeFactors.CubicHasseCMCoverage
open private S product prime_count square_count from PrimeFactors.CubicHasseCMCoverageCount
open scoped Classical

/-- This is the complete public sign for the measured coordinate gcd. -/
theorem proper {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p≠q) (pq : p<2*q) (qp : q<2*p) (ep : ¬p∣36975700125) (eq : ¬q∣36975700125)
    (gp : GoodCM p) (gq : GoodCM q) (up : (-15:ℤ).gcd p=1) (uq : (-15:ℤ).gcd q=1)
    (s : ℤ) {last : ℕ} (long : CubicHasseContent.cutoff (p*q)≤last) :
    (window (p*q) s last=p ∨ window (p*q) s last=q) ↔ jacobiSym (-15) (p*q)= -1 := by
  rw [spectrum po qo ne pq qp ep eq gp gq s long,jacobiSym.mul_right]
  have pp:=(Fact.out : p.Prime).one_lt
  have qq:=(Fact.out : q.Prime).one_lt
  have left : p*q≠p := by exact ne_of_gt (by nlinarith)
  have right : p*q≠q := by exact ne_of_gt (by nlinarith)
  rcases jacobiSym.eq_one_or_neg_one up with a|a <;>
    rcases jacobiSym.eq_one_or_neg_one uq with b|b <;> simp_all
  omega

/-- On an old miss the new public sign is exactly the quadratic sign mod 5. -/
theorem extra_sign {N : ℕ} (odd : Odd N) (unit : (-3:ℤ).gcd N=1)
    (old : IsSquare (N:ZMod modulus)) :
    jacobiSym (-15) N=jacobiSym (N:ℤ) 5 := by
  have no:=(all_agree odd).2 old (-3) (by decide +kernel)
  have h:=(jacobiSym.eq_one_or_neg_one unit).resolve_right no
  rw [show (-15:ℤ)=(-3)*5 by decide,jacobiSym.mul_left,h,one_mul]
  exact jacobiSym.quadratic_reciprocity_one_mod_four (a:=5) (by decide) odd

/-- All ten fields agree exactly on square residues at the enlarged conductor. -/
theorem joint {N : ℕ} (odd : Odd N) (unit : (-3:ℤ).gcd N=1) :
    (IsSquare (N:ZMod modulus) ∧ jacobiSym (-15) N≠ -1) ↔
      IsSquare (N:ZMod (modulus*5)) := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [crt_square (m:=modulus) (l:=5) (by decide +kernel)]
  apply and_congr_right
  intro old
  rw [extra_sign odd unit old,ne_eq,ZMod.nonsquare_iff_jacobiSym_eq_neg_one,not_not,Int.cast_natCast]

/-- The measured quadratic window together with the rational CM
contents covers precisely the nonsquare product residues at 5M. -/
theorem menu {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p≠q) (pq : p<2*q) (qp : q<2*p) (model : ℤ→Polynomial ℤ)
    (rational : ∀D∈fields,(model D).natDegree≤3 ∧ CubicHasseContent.SmoothAt (model D) p ∧
      CubicHasseContent.SmoothAt (model D) q ∧ D.gcd p=1 ∧ D.gcd q=1 ∧
      LocalLaw (model D) D p ∧ LocalLaw (model D) D q)
    (ep : ¬p∣36975700125) (eq : ¬q∣36975700125) (gp : GoodCM p) (gq : GoodCM q)
    (up : (-15:ℤ).gcd p=1) (uq : (-15:ℤ).gcd q=1)
    (s : ℤ) {last : ℕ} (long : CubicHasseContent.cutoff (p*q)≤last) :
    ((∃D∈fields,CubicHasseContent.coefficientContent (model D) (p*q)=p ∨
      CubicHasseContent.coefficientContent (model D) (p*q)=q) ∨
      (window (p*q) s last=p ∨ window (p*q) s last=q)) ↔
      ¬IsSquare ((p*q:ℕ):ZMod (modulus*5)) := by
  obtain ⟨_,_,_,u,v,_⟩:=rational (-3) (by decide +kernel)
  have h : (-3:ℤ).gcd (p*q:ℕ)=1 := by
    change Nat.Coprime 3 (p*q)
    exact Nat.Coprime.mul_right u v
  rw [CubicHasseCMCoverage.menu po qo ne pq qp model rational,proper po qo ne pq qp ep eq gp gq up uq s long,
    ←joint (po.mul qo) h]
  tauto

/-- Exactly 1/1024 of the units in the enlarged modulus give no covered field.
CRT makes two of each old exceptional class's four unit lifts remain exceptional. -/
theorem counts :
    (S (modulus*5)).card=15155910 ∧ 1024*(S (modulus*5)).card=(modulus*5).totient := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [product (a:=modulus) (b:=5) (by decide +kernel),square_count,
    prime_count 5 (by decide),Nat.totient_mul (m:=modulus) (n:=5) (by decide +kernel),
    CubicHasseCMCoverageCount.phi,Nat.totient_prime (by decide : Nat.Prime 5)]
  decide +kernel

end PrimeFactors.CubicHasseQuadraticCMCoverage
