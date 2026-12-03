import PrimeFactors.UniformLucasNormCount
import PrimeFactors.VariableLucasLocalMenu

/-! A unit norm is drawn from the whole product. Count a draw whenever the
ordinary Lucas term vanishes at either prime and the discriminant is a unit. -/
namespace PrimeFactors.UniformLucasLocalCount

open Finset VariableLucasRank LucasNormPolynomial UniformLucasNormCount
open private factor_unit from PrimeFactors.VariableLucasReadout
open private actual from PrimeFactors.UniformLucasNormCount
open scoped Classical

/-- This set counts a simultaneous hit only once. -/
noncomputable def hits (P : ℤ) (p q : ℕ) := (range (p*q)).filter fun Q : ℕ =>
  Q.Coprime (p*q) ∧ (discriminant P Q).natAbs.Coprime (p*q) ∧
  (p∣term P Q (index (discriminant P Q) (p*q)) ∨ q∣term P Q (index (discriminant P Q) (p*q)))

theorem mem_hits {P : ℤ} {p q Q : ℕ} : Q∈hits P p q ↔ Q<p*q ∧ Q.Coprime (p*q) ∧
    (discriminant P Q).natAbs.Coprime (p*q) ∧ (p∣term P Q (index (discriminant P Q) (p*q)) ∨
     q∣term P Q (index (discriminant P Q) (p*q))) := by simp [hits]

attribute [local irreducible] hits

/-- For each sign class the vanishing coordinate has at most (g−1)/2
choices. The other coordinate can be bounded by every nonzero residue. -/
theorem bound (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    (hits P p q).card≤(∑ s : Bool×Bool, (common p q s-1)/2)*((q-1)+(p-1)) := by
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  let label (Q : ℕ) := (decide (jacobiSym (discriminant P Q) p=1),
                         decide (jacobiSym (discriminant P Q) q=1))
  let project (Q : ℕ) := ((Q:ZMod p),(Q:ZMod q))
  have size (s : Bool×Bool) (_ : s∈(univ : Finset (Bool×Bool))) :
      ((hits P p q).filter fun Q=>label Q=s).card≤((common p q s-1)/2)*((q-1)+(p-1)) := by
    let g := common p q s
    let rp:=choices (P:ZMod p) g
    let rq:=choices (P:ZMod q) g
    let up:=(univ : Finset (ZMod p)).erase 0
    let uq:=(univ : Finset (ZMod q)).erase 0
    have inj : ((hits P p q).filter fun Q=>label Q=s).card≤((rp ×ˢ uq) ∪ (up ×ˢ rq)).card := by
      apply card_le_card_of_injOn project
      · intro Q hQ
        obtain ⟨mem,lab⟩:=mem_filter.mp hQ
        obtain ⟨_,qc,dc,hit⟩:=mem_hits.mp mem
        have qc' : (Q:ℤ).natAbs.Coprime (p*q) := qc
        have pn:=factor_unit pp (dvd_mul_right ..) qc'
        have qn:=factor_unit qp (dvd_mul_left ..) qc'
        have pd:=factor_unit pp (dvd_mul_right ..) dc
        have qd:=factor_unit qp (dvd_mul_left ..) dc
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
        rcases hit with left|right
        · apply mem_union_left
          have dv:=(VariableLucasLocalMenu.local_iff P Q pp qp po pn pd qd).mp left
          change p∣term P Q ((index D p).gcd (index D q)) at dv
          rw [←eq] at dv
          exact mem_product.mpr ⟨by simpa only [project,Int.cast_natCast] using (dvd_iff_choice P Q gp).mp dv,
            mem_erase.mpr ⟨by simpa only [project,Int.cast_natCast] using qn,mem_univ _⟩⟩
        · apply mem_union_right
          rw [Nat.mul_comm p q] at right
          have dv:=(VariableLucasLocalMenu.local_iff P Q qp pp qo qn qd pd).mp right
          change q∣term P Q ((index D q).gcd (index D p)) at dv
          rw [Nat.gcd_comm,←eq] at dv
          exact mem_product.mpr ⟨mem_erase.mpr ⟨by simpa only [project,Int.cast_natCast] using pn,mem_univ _⟩,
            by simpa only [project,Int.cast_natCast] using (dvd_iff_choice P Q gp).mp dv⟩
      · intro x hx y hy e
        have pm := (ZMod.natCast_eq_natCast_iff x y p).mp (congrArg Prod.fst e)
        have qm := (ZMod.natCast_eq_natCast_iff x y q).mp (congrArg Prod.snd e)
        exact ((Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes pp qp).mpr ne)).mp ⟨pm,qm⟩).eq_of_lt_of_lt
          (mem_hits.mp (mem_filter.mp hx).1).1 (mem_hits.mp (mem_filter.mp hy).1).1
    have cp : rp.card≤(g-1)/2:=count (factor_unit pp (dvd_mul_right ..) unit) g
    have cq : rq.card≤(g-1)/2:=count (factor_unit qp (dvd_mul_left ..) unit) g
    have cap:=inj.trans (card_union_le ..)
    simp only [up,uq,card_product,card_erase_of_mem,mem_univ,card_univ,ZMod.card] at cap
    rw [Nat.mul_add]
    exact cap.trans (Nat.add_le_add (Nat.mul_le_mul_right (q-1) cp)
      ((Nat.mul_le_mul_left (p-1) cq).trans_eq (Nat.mul_comm ..)))
  rw [sum_mul]
  exact (card_eq_sum_card_fiberwise (s:=hits P p q) (t:=univ) (f:=label)
    (fun _ _=>mem_univ _)).trans_le (sum_le_sum size)

end PrimeFactors.UniformLucasLocalCount
