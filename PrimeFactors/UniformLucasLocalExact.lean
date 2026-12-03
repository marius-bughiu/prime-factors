import PrimeFactors.UniformLucasLocalCount
import PrimeFactors.UniformLucasNormExact

/-! Exact number of valid unit norms giving a zero at either true prime.
Each local sign fixes a set of regular parameters, with a distinguished
subset that vanishes at the common index. The Chinese remainder theorem
identifies the global event with two disjoint rectangles in each sign pair. -/
namespace PrimeFactors.UniformLucasLocalExact

open Finset UniformLucasLocalCount UniformLucasNormCount VariableLucasRank LucasNormPolynomial
open scoped Classical
open private PrimeFactors.VariableLucasReadout.factor_unit from PrimeFactors.VariableLucasReadout
open private PrimeFactors.UniformLucasNormCount.actual from PrimeFactors.UniformLucasNormCount
open private coprime local_sign from PrimeFactors.UniformLucasNormExact

private theorem index_eq (p : ℕ) (s : Bool) : neighbor p s=(if s then p-1 else p+1) := by
  cases s <;> simp [neighbor,shift]

private theorem neighbor_pos {p : ℕ} (po : 2<p) (s : Bool) : 0<neighbor p s := by
  rw [index_eq];split <;> omega

/-- All regular local norms with a specified sign are roots at the full
signed neighbor. At every divisor g the roots are a subset of this set. -/
private theorem full {p : ℕ} [Fact p.Prime] (P Q : ℤ) (po : 2<p) (an : (P:ZMod p)≠0) (s : Bool) :
    (Q:ZMod p)∈choices (P:ZMod p) (neighbor p s) ↔
    (Q:ZMod p)≠0 ∧ (discriminant P Q:ZMod p)≠0 ∧ decide (jacobiSym (discriminant P Q) p=1)=s := by
  have gp:=neighbor_pos po s
  constructor
  · intro h
    exact local_sign po ((LucasNormExactCount.exact_count s po an gp ((index_eq p s) ▸ dvd_rfl)).2 _ h)
  · rintro ⟨pn,pd,lab⟩
    obtain ⟨r,rn,crit⟩:=local_rank P Q (Fact.out : p.Prime) po pn pd
    apply (dvd_iff_choice P Q gp).mp
    rw [←lab,PrimeFactors.UniformLucasNormCount.actual,crit]
    exact rn

private theorem contains {p : ℕ} [Fact p.Prime] (P : ℤ) (po : 2<p) (an : (P:ZMod p)≠0)
    (s : Bool) {g : ℕ} (gp : 0<g) (div : g∣neighbor p s) :
    choices (P:ZMod p) g ⊆ choices (P:ZMod p) (neighbor p s) := by
  intro u hu
  have cast : (((u.val:ℕ):ℤ):ZMod p)=u := by simp
  rw [←cast]
  apply (full P u.val po an s).mpr
  apply local_sign po
  rw [cast]
  exact (LucasNormExactCount.exact_count s po an gp ((index_eq p s) ▸ div)).2 _ hu

/-- The regular fiber size of one local sign is (p−3)/2 on the split side,
(p−1)/2 on the nonsplit side. -/
def width (p : ℕ) (s : Bool) := (neighbor p s-1)/2

private theorem size {p : ℕ} [Fact p.Prime] (po : 2<p) {a : ZMod p} (an : a≠0) (s : Bool)
    {g : ℕ} (gp : 0<g) (div : g∣neighbor p s) : (choices a g).card=(g-1)/2 :=
  (LucasNormExactCount.exact_count s po an gp ((index_eq p s) ▸ div)).1

/-- There are z*B+(A−z)*z norms in one sign fiber. The first term
counts every hit at p, the second the q-only hits. In particular any
unit trace selected from the product has exactly the same rate. -/
theorem exact_count (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    (hits P p q).card=∑ s : Bool×Bool, let z:=(common p q s-1)/2
      z*width q s.2+(width p s.1-z)*z := by
  letI : Fact p.Prime:=⟨pp⟩
  letI : Fact q.Prime:=⟨qp⟩
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes pp qp).mpr ne)
  let project (Q : ℕ):=((Q:ZMod p),(Q:ZMod q))
  let lift (u : ZMod p×ZMod q):=(crt.symm u).val
  have mapN (Q : ℕ) : crt (Q:ZMod (p*q))=project Q:=map_natCast crt Q
  have back (u : ZMod p×ZMod q) : project (lift u)=u := by
    rw [←mapN,ZMod.natCast_zmod_val,crt.apply_symm_apply]
  let label (Q : ℕ):=(decide (jacobiSym (discriminant P Q) p=1),decide (jacobiSym (discriminant P Q) q=1))
  have an:=PrimeFactors.VariableLucasReadout.factor_unit pp (dvd_mul_right ..) unit
  have bn:=PrimeFactors.VariableLucasReadout.factor_unit qp (dvd_mul_left ..) unit
  rw [card_eq_sum_card_fiberwise (s:=hits P p q) (t:=univ) (f:=label) (fun _ _=>mem_univ _)]
  apply sum_congr rfl
  intro s _
  let g:=common p q s
  have gp : 0<g:=Nat.gcd_pos_of_pos_left _ (neighbor_pos po s.1)
  have pdv : g∣neighbor p s.1:=Nat.gcd_dvd_left ..
  have qdv : g∣neighbor q s.2:=Nat.gcd_dvd_right ..
  let A:=choices (P:ZMod p) (neighbor p s.1)
  let B:=choices (P:ZMod q) (neighbor q s.2)
  let Rp:=choices (P:ZMod p) g
  let Rq:=choices (P:ZMod q) g
  have psub : Rp⊆A:=contains P po an s.1 gp pdv
  have qsub : Rq⊆B:=contains P qo bn s.2 gp qdv
  let boxes:=(Rp ×ˢ B) ∪ ((A \ Rp) ×ˢ Rq)
  have box (u : ZMod p×ZMod q) : u∈boxes ↔ u.1∈A ∧ u.2∈B ∧ (u.1∈Rp ∨ u.2∈Rq) := by
    simp only [boxes,mem_union,mem_product,mem_sdiff]
    constructor
    · rintro (⟨hp,hq⟩|⟨⟨hp,_⟩,hq⟩)
      · exact ⟨psub hp,hq,Or.inl hp⟩
      · exact ⟨hp,qsub hq,Or.inr hq⟩
    · rintro ⟨hp,hq,one⟩;by_cases m : u.1∈Rp
      · exact Or.inl ⟨m,hq⟩
      · exact Or.inr ⟨⟨hp,m⟩,one.resolve_left m⟩
  have fit (Q : ℕ) (small : Q<p*q) :
      Q∈(hits P p q).filter (fun Q=>label Q=s) ↔ project Q∈boxes := by
    let D:=discriminant P Q
    have localTest {t : ℕ} (tp : t.Prime) (a : ℤ) : a.natAbs.Coprime t ↔ (a:ZMod t)≠0:=
      ⟨PrimeFactors.VariableLucasReadout.factor_unit tp (dvd_refl t),coprime tp⟩
    have natTest {t : ℕ} (tp : t.Prime) : Q.Coprime t ↔ (Q:ZMod t)≠0 := by
      simpa only [Int.natAbs_natCast,Int.cast_natCast] using localTest tp (Q:ℤ)
    have ap : (Q:ZMod p)∈A ↔ (Q:ZMod p)≠0 ∧ (D:ZMod p)≠0 ∧ (label Q).1=s.1 := by
      simpa only [Int.cast_natCast,A,D,label] using full P Q po an s.1
    have aq : (Q:ZMod q)∈B ↔ (Q:ZMod q)≠0 ∧ (D:ZMod q)≠0 ∧ (label Q).2=s.2 := by
      simpa only [Int.cast_natCast,B,D,label] using full P Q qo bn s.2
    have bridge (pn : (Q:ZMod p)≠0) (qn : (Q:ZMod q)≠0) (pd : (D:ZMod p)≠0) (qd : (D:ZMod q)≠0)
        (lab : label Q=s) : (p∣term P Q (index D (p*q)) ∨ q∣term P Q (index D (p*q))) ↔
        (Q:ZMod p)∈Rp ∨ (Q:ZMod q)∈Rq := by
      have eq : g=(index D p).gcd (index D q) := by
        change common p q s=_;rw [←lab];simp only [common,label,PrimeFactors.UniformLucasNormCount.actual,D]
      have hp:=VariableLucasLocalMenu.local_iff P Q pp qp po (by simpa using pn) pd qd
      have hq:=VariableLucasLocalMenu.local_iff P Q qp pp qo (by simpa using qn) qd pd
      change p∣term P Q (index D (p*q)) ↔ p∣term P Q ((index D p).gcd (index D q)) at hp
      change q∣term P Q (index D (q*p)) ↔ q∣term P Q ((index D q).gcd (index D p)) at hq
      rw [←eq] at hp
      rw [Nat.mul_comm q p,Nat.gcd_comm,←eq] at hq
      simpa only [Int.cast_natCast,Rp,Rq] using
        or_congr (hp.trans (dvd_iff_choice P Q gp)) (hq.trans (dvd_iff_choice P Q gp))
    rw [box]
    change _ ↔ (Q:ZMod p)∈A ∧ (Q:ZMod q)∈B ∧ _
    rw [ap,aq,mem_filter,mem_hits]
    simp only [small,true_and,Nat.coprime_mul_iff_right,natTest pp,natTest qp,localTest pp,localTest qp]
    constructor
    · rintro ⟨⟨⟨pn,qn⟩,⟨pd,qd⟩,hit⟩,lab⟩
      exact ⟨⟨pn,pd,congrArg Prod.fst lab⟩,⟨qn,qd,congrArg Prod.snd lab⟩,(bridge pn qn pd qd lab).mp hit⟩
    · rintro ⟨⟨pn,pd,a⟩,⟨qn,qd,b⟩,hit⟩
      have lab:=Prod.ext a b
      exact ⟨⟨⟨pn,qn⟩,⟨pd,qd⟩,(bridge pn qn pd qd lab).mpr hit⟩,lab⟩
  have eq : ((hits P p q).filter (fun Q=>label Q=s)).card=boxes.card := by
    apply card_bij' (fun Q _=>project Q) (fun u _=>lift u)
    · intro Q h;exact (fit Q (mem_hits.mp (mem_filter.mp h).1).1).mp h
    · intro u hu;apply (fit (lift u) (ZMod.val_lt _)).mpr;rw [back];exact hu
    · intro Q h;change (crt.symm (project Q)).val=Q
      rw [←mapN,crt.symm_apply_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_hits.mp (mem_filter.mp h).1).1]
    · intro u _;exact back u
  have dis : Disjoint (Rp ×ˢ B) ((A \ Rp) ×ˢ Rq) := by
    apply disjoint_left.mpr
    intro x h j;exact (mem_sdiff.mp (mem_product.mp j).1).2 (mem_product.mp h).1
  rw [eq,show boxes.card=_ from card_union_of_disjoint dis,card_product,card_product,card_sdiff psub]
  rw [size po an s.1 gp pdv,size qo bn s.2 gp qdv,size po an s.1 (neighbor_pos po s.1) dvd_rfl,
    size qo bn s.2 (neighbor_pos qo s.2) dvd_rfl]
  rfl

private theorem width_twice {p : ℕ} (pp : p.Prime) (po : 2<p) (s : Bool) :
    2*width p s≤p-1 := by
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  unfold width;rw [index_eq];split <;> omega

/-- Keeping the sign of the unrestricted partner in the count halves
the bound obtained by allowing every unit on the other coordinate. -/
theorem twice_bound (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) :
    2*(hits P p q).card≤(∑ s : Bool×Bool,(common p q s-1)/2)*((q-1)+(p-1)) := by
  rw [exact_count P pp qp ne po qo unit,mul_sum,sum_mul]
  apply sum_le_sum
  intro s _
  let z:=(common p q s-1)/2
  change 2*(z*width q s.2+(width p s.1-z)*z)≤z*((q-1)+(p-1))
  have a:=Nat.mul_le_mul_left z (width_twice pp po s.1)
  have b:=Nat.mul_le_mul_left z (width_twice qp qo s.2)
  have c:=Nat.mul_le_mul_right z (Nat.sub_le (width p s.1) z)
  nlinarith only [a,b,c]

end PrimeFactors.UniformLucasLocalExact
