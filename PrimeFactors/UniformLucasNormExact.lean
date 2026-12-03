import PrimeFactors.UniformLucasNormCount
import PrimeFactors.LucasNormExactCount

/-! Exact number of valid passing norm parameters for one fixed product and
one unit trace, with all four local sign combinations counted by CRT. -/
namespace PrimeFactors.UniformLucasNormExact

open Finset LucasNormPolynomial LucasNormExactCount VariableLucasRank UniformLucasNormCount
open scoped Classical
open private PrimeFactors.VariableLucasReadout.factor_unit from PrimeFactors.VariableLucasReadout
open private PrimeFactors.UniformLucasNormCount.actual from PrimeFactors.UniformLucasNormCount

private theorem coprime {p : ℕ} (pp : p.Prime) {A : ℤ} (nz : (A:ZMod p)≠0) : A.natAbs.Coprime p := by
  apply Nat.Coprime.symm;apply pp.coprime_iff_not_dvd.mpr;intro h;apply nz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr;exact Int.natAbs_dvd_natAbs.mp h

private theorem local_sign {p : ℕ} [Fact p.Prime] (po : 2<p) {P Q : ℤ} {s : Bool}
    (ok : RegularSign s (P:ZMod p) (Q:ZMod p)) :
    (Q:ZMod p)≠0 ∧ (discriminant P Q:ZMod p)≠0 ∧ (decide (jacobiSym (discriminant P Q) p=1))=s := by
  let D:=discriminant P Q
  have dcast : (D:ZMod p)=(P:ZMod p)^2-4*(Q:ZMod p):=by simp [D,discriminant]
  have dn : (D:ZMod p)≠0:=dcast ▸ ok.2.1
  refine ⟨ok.1,dn,?_⟩
  have eo:=@legendreSym.eq_pow p _ D
  rw [jacobiSym.legendreSym.to_jacobiSym,dcast,ok.2.2] at eo
  have two : (2:ZMod p)≠0:=fun eq=>(Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp eq)
  change decide (jacobiSym D p=1)=s
  rcases symbol_cases dn with j|j <;> cases s <;> simp only [j,decide_true,reduceCtorEq,ite_true,ite_false,
    Int.cast_neg,Int.cast_one] at eo ⊢ <;> first | decide | exact (two (by linear_combination eo)).elim | exact (two (by linear_combination -eo)).elim

/-- This is equality in the four-sign upper bound. Norms are taken once
in [0,pq). Both the norm and discriminant must be units. -/
theorem exact_count (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    (passing P (p*q)).card=∑ s : Bool×Bool, ((common p q s-1)/2)^2 := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  have co:=(Nat.coprime_primes pp qp).mpr ne
  let crt:=ZMod.chineseRemainder co
  let project (Q : ℕ):=((Q:ZMod p),(Q:ZMod q))
  let lift (u : ZMod p×ZMod q):=(crt.symm u).val
  have back (u : ZMod p×ZMod q) : project (lift u)=u := by
    have e:=map_natCast crt (lift u)
    change crt ((lift u:ℕ):ZMod (p*q))=project (lift u) at e
    rw [show ((lift u:ℕ):ZMod (p*q))=crt.symm u from ZMod.natCast_zmod_val _,crt.apply_symm_apply] at e
    exact e.symm
  let label (Q : ℕ):=(decide (jacobiSym (discriminant P Q) p=1),decide (jacobiSym (discriminant P Q) q=1))
  have lower (s : Bool×Bool) (_ : s∈(univ : Finset (Bool×Bool))) :
      ((common p q s-1)/2)^2≤((passing P (p*q)).filter fun Q=>label Q=s).card := by
    let g:=common p q s
    have a (k : ℕ) (s : Bool) : neighbor k s=(if s then k-1 else k+1) := by cases s <;> simp [neighbor,shift]
    have gp : 0<g:=by
      apply Nat.gcd_pos_of_pos_left
      rw [a p s.1];split <;> omega
    have ⟨pc,Pr⟩:=LucasNormExactCount.exact_count s.1 po (PrimeFactors.VariableLucasReadout.factor_unit pp (dvd_mul_right ..) unit) gp
      (show g∣_ by rw [←a p s.1];exact Nat.gcd_dvd_left ..)
    have ⟨qc,Qr⟩:=LucasNormExactCount.exact_count s.2 qo (PrimeFactors.VariableLucasReadout.factor_unit qp (dvd_mul_left ..) unit) gp
      (show g∣_ by rw [←a q s.2];exact Nat.gcd_dvd_right ..)
    have le : ((choices (P:ZMod p) g) ×ˢ (choices (P:ZMod q) g)).card≤
        ((passing P (p*q)).filter fun Q=>label Q=s).card := by
      apply card_le_card_of_injOn lift
      · intro u hu
        let Q:=lift u;let D:=discriminant P Q
        have red:=back u
        have Up : (Q:ZMod p)∈choices (P:ZMod p) g:=by rw [show (Q:ZMod p)=u.1 from congrArg Prod.fst red];exact (mem_product.mp hu).1
        have Uq : (Q:ZMod q)∈choices (P:ZMod q) g:=by rw [show (Q:ZMod q)=u.2 from congrArg Prod.snd red];exact (mem_product.mp hu).2
        have ⟨Np,Dp,Sp⟩:=local_sign (P:=P) (Q:=(Q:ℤ)) (s:=s.1) po (by simpa only [Int.cast_natCast] using Pr _ Up)
        have ⟨Nq,Dq,Sq⟩:=local_sign (P:=P) (Q:=(Q:ℤ)) (s:=s.2) qo (by simpa only [Int.cast_natCast] using Qr _ Uq)
        have lab : label Q=s:=Prod.ext Sp Sq
        have atIndex : g=(index D p).gcd (index D q):=by
          change common p q s=_;rw [←lab];simp only [common,label,PrimeFactors.UniformLucasNormCount.actual,D]
        refine mem_filter.mpr ⟨mem_passing.mpr ⟨ZMod.val_lt _,?_,?_,?_⟩,lab⟩
        · exact (coprime pp Np).mul_right (coprime qp Nq)
        · exact (coprime pp Dp).mul_right (coprime qp Dq)
        · apply (common_iff P Q pp qp ne po qo Np Nq Dp Dq).mpr
          rw [←atIndex]
          exact co.mul_dvd_of_dvd_of_dvd ((dvd_iff_choice P Q gp).mpr (by simpa only [Int.cast_natCast] using Up))
            ((dvd_iff_choice P Q gp).mpr (by simpa only [Int.cast_natCast] using Uq))
      · intro u _ v _ h;exact (back u).symm.trans ((congrArg project h).trans (back v))
    rwa [card_product,pc,qc,←pow_two] at le
  refine le_antisymm (bound P pp qp ne po qo unit) ?_
  rw [card_eq_sum_card_fiberwise (s:=passing P (p*q)) (t:=univ) (f:=label) (fun _ _=>mem_univ _)]
  exact sum_le_sum lower

/-- The nonzero norm and discriminant exclusions in canonical representatives. -/
noncomputable def valid (P : ℤ) (n : ℕ) := (range n).filter fun Q : ℕ=>Q.Coprime n ∧ (discriminant P Q).natAbs.Coprime n

private noncomputable def localValid {p : ℕ} [NeZero p] (a : ZMod p) := univ.filter (fun q=>q≠0 ∧ a^2-4*q≠0)

private theorem local_size {p : ℕ} [Fact p.Prime] (po : 2<p) {a : ZMod p} (an : a≠0) :
    (localValid a).card=p-2 := by
  have two : (2:ZMod p)≠0:=fun eq=>(Nat.not_dvd_of_pos_of_lt (by decide : 0<2) po)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp eq)
  have four : (4:ZMod p)≠0:=by simpa only [show (4:ZMod p)=2*2 by ring] using mul_ne_zero two two
  let b:=a^2/4
  have bn : b≠0:=div_ne_zero (pow_ne_zero _ an) four
  have iff (q : ZMod p) : a^2-4*q=0 ↔ q=b := by rw [sub_eq_zero,eq_div_iff four,mul_comm q,eq_comm]
  have eq : localValid a=univ \ {0,b} := by ext q;simp [localValid,iff,not_or]
  rw [eq,card_sdiff (subset_univ _),card_pair bn.symm,card_univ,ZMod.card]

/-- The exact denominator when the uniform sample has first passed both
public gcd gates. This also includes the positive-index integer-zero families. -/
theorem valid_count (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    (valid P (p*q)).card=(p-2)*(q-2) := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes pp qp).mpr ne)
  let project (Q : ℕ):=((Q:ZMod p),(Q:ZMod q))
  let lift (u : ZMod p×ZMod q):=(crt.symm u).val
  have mapN (Q : ℕ) : crt (Q:ZMod (p*q))=project Q:=map_natCast crt Q
  have back (u : ZMod p×ZMod q) : project (lift u)=u:=by rw [←mapN,ZMod.natCast_zmod_val,crt.apply_symm_apply]
  have fit (Q : ℕ) (small : Q<p*q) : Q∈valid P (p*q) ↔
      project Q∈localValid (P:ZMod p) ×ˢ localValid (P:ZMod q) := by
    have localTest {t : ℕ} (tprime : t.Prime) (A : ℤ) : A.natAbs.Coprime t ↔ (A:ZMod t)≠0:=
      ⟨PrimeFactors.VariableLucasReadout.factor_unit tprime (dvd_refl t),coprime tprime⟩
    have natTest {t : ℕ} (tprime : t.Prime) : Q.Coprime t ↔ (Q:ZMod t)≠0:=by
      simpa only [Int.natAbs_natCast,Int.cast_natCast] using localTest tprime (Q:ℤ)
    simp only [valid,mem_filter,mem_range,small,true_and,Nat.coprime_mul_iff_right,natTest pp,natTest qp,
      localTest pp,localTest qp,mem_product,localValid,mem_univ,project,discriminant,Int.cast_sub,Int.cast_mul,
      Int.cast_pow,Int.cast_natCast,Int.cast_ofNat];tauto
  rw [←local_size po (PrimeFactors.VariableLucasReadout.factor_unit pp (dvd_mul_right ..) unit),
    ←local_size qo (PrimeFactors.VariableLucasReadout.factor_unit qp (dvd_mul_left ..) unit),←card_product]
  apply card_bij' (fun Q _=>project Q) (fun u _=>lift u)
  · intro Q h;exact (fit Q (mem_range.mp (mem_filter.mp h).1)).mp h
  · intro u hu;apply (fit (lift u) (ZMod.val_lt _)).mpr;rw [back];exact hu
  · intro Q h;change (crt.symm (project Q)).val=Q
    rw [←mapN,crt.symm_apply_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp h).1)]
  · intro u _;exact back u

/-- Conditional frequency for uniform norm residues passing the two gcd gates. -/
theorem conditional_fraction (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    ((passing P (p*q)).card : ℚ) / (valid P (p*q)).card =
      (∑ s : Bool×Bool, ((common p q s-1)/2)^2 : ℕ) / (((p-2)*(q-2) : ℕ) : ℚ) := by
  rw [exact_count P pp qp ne po qo unit,valid_count P pp qp ne po qo unit]

end PrimeFactors.UniformLucasNormExact
