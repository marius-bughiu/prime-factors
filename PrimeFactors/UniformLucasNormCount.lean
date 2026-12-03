import PrimeFactors.LucasNormPolynomial
import PrimeFactors.VariableLucasReadout

/-! Count the unit norm residues that pass for a fixed unit trace. Project
the norm to the two prime fields and group by the pair of local signs. -/
namespace PrimeFactors.UniformLucasNormCount

open Finset VariableLucasRank LucasNormPolynomial
open private factor_unit from PrimeFactors.VariableLucasReadout
open scoped Classical

/-- Candidate norms have a public representative in [0,n). A pass must
use a unit norm and discriminant. Integer-zero families are included. -/
noncomputable def passing (P : ℤ) (n : ℕ) := (range n).filter fun Q : ℕ =>
  Q.Coprime n ∧ (discriminant P Q).natAbs.Coprime n ∧
  n∣term P Q (index (discriminant P Q) n)

theorem mem_passing {P : ℤ} {n Q : ℕ} : Q∈passing P n ↔ Q<n ∧ Q.Coprime n ∧
    (discriminant P Q).natAbs.Coprime n ∧ n∣term P Q (index (discriminant P Q) n) := by
  simp [passing]

def shift (s : Bool) : ℕ := if s then 0 else 2
def neighbor (r : ℕ) (s : Bool) := r+shift s-1
def common (p q : ℕ) (s : Bool×Bool) := (neighbor p s.1).gcd (neighbor q s.2)

private theorem actual (D : ℤ) (p : ℕ) : neighbor p (decide (jacobiSym D p=1))=index D p := by
  by_cases h : jacobiSym D p=1 <;> simp [neighbor,shift,index,h]

attribute [local irreducible] passing

/-- The four signs need not be known to apply this counting bound. For one
actual pair of signs with gcd g, at most ⌊(g−1)/2⌋² norms can pass. -/
theorem bound (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    (passing P (p*q)).card≤∑ s : Bool×Bool, ((common p q s-1)/2)^2 := by
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  let label (Q : ℕ) := (decide (jacobiSym (discriminant P Q) p=1),
                         decide (jacobiSym (discriminant P Q) q=1))
  let project (Q : ℕ) := ((Q:ZMod p),(Q:ZMod q))
  have size (s : Bool×Bool) (_ : s∈(univ : Finset (Bool×Bool))) :
      ((passing P (p*q)).filter fun Q=>label Q=s).card≤((common p q s-1)/2)^2 := by
    let g := common p q s
    have inj : ((passing P (p*q)).filter fun Q=>label Q=s).card≤
        ((choices (P:ZMod p) g) ×ˢ (choices (P:ZMod q) g)).card := by
      apply card_le_card_of_injOn project
      · intro Q hQ
        obtain ⟨mem,lab⟩:=mem_filter.mp hQ
        obtain ⟨_,qc,dc,hit⟩:=mem_passing.mp mem
        have qpNat : (Q:ℤ).natAbs.Coprime (p*q) := qc
        let D:=discriminant P Q
        have eq : g=(index D p).gcd (index D q) := by
          change common p q s=_
          rw [←lab]
          simp only [common,label,actual,D]
        have gp : 0<g := by
          rw [eq]
          apply Nat.gcd_pos_of_pos_left
          unfold index
          split <;> omega
        have dv := common_term P Q pp qp ne po qo
          (factor_unit pp (dvd_mul_right ..) qpNat) (factor_unit qp (dvd_mul_left ..) qpNat)
          (factor_unit pp (dvd_mul_right ..) dc) (factor_unit qp (dvd_mul_left ..) dc) hit
        change p*q∣term P Q ((index D p).gcd (index D q)) at dv
        rw [←eq] at dv
        exact mem_product.mpr ⟨by simpa only [project,Int.cast_natCast] using
          (dvd_iff_choice P Q gp).mp ((dvd_mul_right ..).trans dv),by
          simpa only [project,Int.cast_natCast] using (dvd_iff_choice P Q gp).mp ((dvd_mul_left ..).trans dv)⟩
      · intro x hx y hy e
        have pm := (ZMod.natCast_eq_natCast_iff x y p).mp (congrArg Prod.fst e)
        have qm := (ZMod.natCast_eq_natCast_iff x y q).mp (congrArg Prod.snd e)
        exact ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pp qp).mpr ne)).mp ⟨pm,qm⟩).eq_of_lt_of_lt
          (mem_passing.mp (mem_filter.mp hx).1).1 (mem_passing.mp (mem_filter.mp hy).1).1
    rw [card_product] at inj
    exact inj.trans ((Nat.mul_le_mul (count (factor_unit pp (dvd_mul_right ..) unit) g)
      (count (factor_unit qp (dvd_mul_left ..) unit) g)).trans_eq (sq _).symm)
  exact (card_eq_sum_card_fiberwise (s:=passing P (p*q)) (t:=univ) (f:=label)
    (fun _ _=>mem_univ _)).trans_le (sum_le_sum size)

end PrimeFactors.UniformLucasNormCount
