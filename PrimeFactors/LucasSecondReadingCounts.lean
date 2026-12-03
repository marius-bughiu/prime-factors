import PrimeFactors.UniformLucasNormExact
import PrimeFactors.LucasNormAllIndices

/-! Exact population of second Lucas readings after a signed first-test pass. -/
namespace PrimeFactors.LucasSecondReadingCounts

open Finset LucasNormPolynomial LucasNormExactCount VariableLucasRank UniformLucasNormCount
open scoped Classical
open private PrimeFactors.LucasNormAllIndices.local_data from PrimeFactors.LucasNormAllIndices
open private PrimeFactors.UniformLucasNormExact.local_sign PrimeFactors.UniformLucasNormExact.coprime
  from PrimeFactors.UniformLucasNormExact
open private PrimeFactors.UniformLucasNormCount.actual from PrimeFactors.UniformLucasNormCount
open private PrimeFactors.VariableLucasReadout.factor_unit from PrimeFactors.VariableLucasReadout

/-- Count of local first passes with second term vanishing (true) or nonvanishing (false). -/
def branch (g j : ℕ) (b : Bool) : ℕ :=
  let c:=(g.gcd j-1)/2
  if b then c else (g-1)/2-c

private noncomputable def localCell {p : ℕ} [Fact p.Prime] (a : ZMod p) (g j : ℕ) (b : Bool) :=
  (choices a g).filter (fun x=>decide (x∈choices a j)=b)

private theorem local_count {p : ℕ} [Fact p.Prime] {a : ZMod p} {s : Bool} (po : 2<p) (an : a≠0)
    {g j : ℕ} (gp : 0<g) (jp : 0<j) (div : g∣(if s then p-1 else p+1)) (b : Bool) :
    (localCell a g j b).card=branch g j b := by
  let h:=g.gcd j
  have hp : 0<h:=Nat.gcd_pos_of_pos_left _ gp
  have hg : h∣g:=Nat.gcd_dvd_left ..;have hj : h∣j:=Nat.gcd_dvd_right ..
  obtain ⟨G,signG⟩:=LucasNormExactCount.exact_count s po an gp div
  obtain ⟨H,signH⟩:=LucasNormExactCount.exact_count s po an hp (hg.trans div)
  have both (x : ZMod p) : x∈choices a h ↔ x∈choices a g ∧ x∈choices a j := by
    constructor
    · intro z
      have sig:=signH _ z
      obtain ⟨r,_,rank⟩:=PrimeFactors.LucasNormAllIndices.local_data po sig.1 sig.2.1
      have rh:=(rank h hp).mp z
      exact ⟨(rank g gp).mpr (rh.trans hg),(rank j jp).mpr (rh.trans hj)⟩
    · rintro ⟨z,t⟩
      have sig:=signG _ z
      obtain ⟨r,_,rank⟩:=PrimeFactors.LucasNormAllIndices.local_data po sig.1 sig.2.1
      exact (rank h hp).mpr (Nat.dvd_gcd ((rank g gp).mp z) ((rank j jp).mp t))
  cases b with
  | true =>
    have eq : localCell a g j true=choices a h:=by ext x;simp [localCell,both]
    rw [eq,H];rfl
  | false =>
    have sub : choices a h⊆choices a g:=fun x hx=>((both x).mp hx).1
    have eq : localCell a g j false=choices a g \ choices a h:=by
      ext x;simp [localCell,both];tauto
    rw [eq,card_sdiff sub,G,H];rfl

/-- Two local signs and the two local divisibility outcomes at the supplied second index.
The underlying set contains only valid first-test passes in canonical representatives. -/
noncomputable def cell (P : ℤ) (p q j : ℕ) (s b : Bool×Bool) :=
  (passing P (p*q)).filter fun Q : ℕ=>
    (decide (jacobiSym (discriminant P Q) p=1),decide (jacobiSym (discriminant P Q) q=1))=s ∧
    (decide (p∣term P Q j),decide (q∣term P Q j))=b

/-- The four second-reading cells have sizes c², c(C−c), (C−c)c, (C−c)².
The second index may be any positive integer, including a public E/r. -/
theorem count (P : ℤ) {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : 2<p) (qo : 2<q) (unit : P.natAbs.Coprime (p*q)) (jp : 0<j) (s b : Bool×Bool) :
    (cell P p q j s b).card=branch (common p q s) j b.1 * branch (common p q s) j b.2 := by
  letI : Fact p.Prime:=⟨pp⟩;letI : Fact q.Prime:=⟨qp⟩
  let g:=common p q s
  have signed (k : ℕ) (v : Bool) : neighbor k v=(if v then k-1 else k+1):=by cases v <;> simp [neighbor,shift]
  have gp : 0<g:=by apply Nat.gcd_pos_of_pos_left;rw [signed];split <;> omega
  have pg : g∣(if s.1 then p-1 else p+1):=by rw [←signed];exact Nat.gcd_dvd_left ..
  have qg : g∣(if s.2 then q-1 else q+1):=by rw [←signed];exact Nat.gcd_dvd_right ..
  have pv:=PrimeFactors.VariableLucasReadout.factor_unit pp (dvd_mul_right ..) unit
  have qv:=PrimeFactors.VariableLucasReadout.factor_unit qp (dvd_mul_left ..) unit
  let A:=localCell (P:ZMod p) g j b.1 ×ˢ localCell (P:ZMod q) g j b.2
  have size : A.card=branch g j b.1*branch g j b.2:=by
    rw [card_product,local_count po pv gp jp pg,local_count qo qv gp jp qg]
  let crt:=ZMod.chineseRemainder ((Nat.coprime_primes pp qp).mpr ne)
  let project (Q : ℕ):=((Q:ZMod p),(Q:ZMod q))
  let lift (u : ZMod p×ZMod q):=(crt.symm u).val
  have mapN (Q : ℕ) : crt (Q:ZMod (p*q))=project Q:=map_natCast crt Q
  have back (u : ZMod p×ZMod q) : project (lift u)=u:=by rw [←mapN,ZMod.natCast_zmod_val,crt.apply_symm_apply]
  have iff (Q : ℕ) (small : Q<p*q) : Q∈cell P p q j s b ↔ project Q∈A := by
    let D:=discriminant P Q
    let tag:=(decide (jacobiSym D p=1),decide (jacobiSym D q=1))
    have tag_index (h : tag=s) : g=(index D p).gcd (index D q):=by
      change common p q s=_;rw [←h];simp only [tag,common,PrimeFactors.UniformLucasNormCount.actual]
    have divAt {k : ℕ} [Fact k.Prime] {t : ℕ} (tp : 0<t) :
        k∣term P Q t ↔ (Q:ZMod k)∈choices (P:ZMod k) t:=by
      simpa only [Int.cast_natCast] using (dvd_iff_choice (p:=k) P (Q:ℤ) tp)
    have flags : (decide (p∣term P Q j),decide (q∣term P Q j))=b ↔
        decide ((Q:ZMod p)∈choices (P:ZMod p) j)=b.1 ∧ decide ((Q:ZMod q)∈choices (P:ZMod q) j)=b.2:=by
      have flag {k : ℕ} [Fact k.Prime] : decide (k∣term P Q j)=decide ((Q:ZMod k)∈choices (P:ZMod k) j):=by
        by_cases hit : k∣term P Q j
        · simp only [hit,(divAt jp).mp hit,decide_true]
        · simp only [hit,mt (divAt jp).mpr hit,decide_false]
      simp only [Prod.ext_iff,flag]
    change Q∈(passing P (p*q)).filter (fun Q : ℕ=>
      (decide (jacobiSym (discriminant P Q) p=1),decide (jacobiSym (discriminant P Q) q=1))=s ∧
      (decide (p∣term P Q j),decide (q∣term P Q j))=b) ↔ _
    rw [mem_filter,mem_passing,flags]
    change (_ ∧ _ ∧ _ ∧ _) ∧ tag=s ∧ _ ↔ _
    change _ ↔ ((Q:ZMod p),(Q:ZMod q))∈localCell (P:ZMod p) g j b.1 ×ˢ localCell (P:ZMod q) g j b.2
    rw [mem_product];simp only [localCell,mem_filter]
    constructor
    · rintro ⟨⟨_,N,T,first⟩,lab,f,h⟩
      have U (k : ℕ) (kp:k.Prime) (kn:k∣p*q) : ((Q:ℤ):ZMod k)≠0:=
        PrimeFactors.VariableLucasReadout.factor_unit (z:=(Q:ℤ)) kp kn N
      have hit:=common_term P Q pp qp ne po qo (U _ pp (dvd_mul_right ..)) (U _ qp (dvd_mul_left ..))
        (PrimeFactors.VariableLucasReadout.factor_unit pp (dvd_mul_right ..) T)
        (PrimeFactors.VariableLucasReadout.factor_unit qp (dvd_mul_left ..) T) first
      change p*q∣term P Q ((index D p).gcd (index D q)) at hit
      rw [←tag_index lab] at hit
      exact ⟨⟨(divAt gp).mp ((dvd_mul_right ..).trans hit),f⟩,⟨(divAt gp).mp ((dvd_mul_left ..).trans hit),h⟩⟩
    · rintro ⟨⟨u,f⟩,v,h⟩
      have Psign:=(LucasNormExactCount.exact_count s.1 po pv gp pg).2 _ u
      have Qsign:=(LucasNormExactCount.exact_count s.2 qo qv gp qg).2 _ v
      have ⟨pN,pD,ps⟩:=PrimeFactors.UniformLucasNormExact.local_sign (P:=P) (Q:=(Q:ℤ)) (s:=s.1) po
        (by simpa only [Int.cast_natCast] using Psign)
      have ⟨qN,qD,qs⟩:=PrimeFactors.UniformLucasNormExact.local_sign (P:=P) (Q:=(Q:ℤ)) (s:=s.2) qo
        (by simpa only [Int.cast_natCast] using Qsign)
      have lab : tag=s:=Prod.ext ps qs
      refine ⟨⟨small,(PrimeFactors.UniformLucasNormExact.coprime pp pN).mul_right
        (PrimeFactors.UniformLucasNormExact.coprime qp qN),(PrimeFactors.UniformLucasNormExact.coprime pp pD).mul_right
        (PrimeFactors.UniformLucasNormExact.coprime qp qD),?_⟩,lab,f,h⟩
      apply (common_iff P Q pp qp ne po qo pN qN pD qD).mpr
      rw [←tag_index lab]
      exact ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd ((divAt gp).mpr u) ((divAt gp).mpr v)
  apply Eq.trans _ size
  apply card_bij' (fun Q _=>project Q) (fun u _=>lift u)
  · intro Q h;exact (iff Q (mem_passing.mp (mem_filter.mp h).1).1).mp h
  · intro u hu;apply (iff (lift u) (ZMod.val_lt _)).mpr;rw [back];exact hu
  · intro Q h;change (crt.symm (project Q)).val=Q
    rw [←mapN,crt.symm_apply_apply,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_passing.mp (mem_filter.mp h).1).1]
  · intro u _;exact back u

/-- The measured gcd is exactly 1, p, q or pq according to the two flags. -/
theorem gcd_of_mem {P : ℤ} {p q j Q : ℕ} {s b : Bool×Bool} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (mem : Q∈cell P p q j s b) :
    (term P Q j).gcd (p*q) = (if b.1 then p else 1)*(if b.2 then q else 1) := by
  let z:=term P Q j
  have flags : (decide (p∣z),decide (q∣z))=b:=(mem_filter.mp mem).2.2
  have one (k : ℕ) (kp : k.Prime) : z.gcd k=(if decide (k∣z) then k else 1):=by
    by_cases h : k∣z
    · simp [h,Nat.gcd_comm z k,Nat.gcd_eq_left h]
    · simp [h,(kp.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one]
  rw [←flags,((Nat.coprime_primes pp qp).mpr ne).gcd_mul,one p pp,one q qp]

/-- Census of the (−,+) first-pass cell at the gap example's actual second index. -/
theorem gap_counts {P : ℤ} (unit : P.natAbs.Coprime (149*251)) :
    (cell P 149 251 7480 (false,true) (true,true)).card=16 ∧
    (cell P 149 251 7480 (false,true) (true,false)).card=80 ∧
    (cell P 149 251 7480 (false,true) (false,true)).card=80 ∧
    (cell P 149 251 7480 (false,true) (false,false)).card=400 := by
  have all:=(count P (p:=149) (q:=251) (j:=7480) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) unit (by decide) (false,true))
  simp only [all];decide

end PrimeFactors.LucasSecondReadingCounts
