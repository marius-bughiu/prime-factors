import PrimeFactors.OddGridFactorClasses
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Aligning the factor endings of overlapping grids

Distinct label residues at a shared divisor identify the same sign and the
same choice of factor on every grid. One can then combine the congruences at
their least common multiple. -/

namespace PrimeFactors.OverlappingOddGridReadings
open Finset OddGridFactorClasses OddGridProfileMultiplicity

private theorem restrict {h d : ℕ} (dv : h∣d) {x y : ℤ}
    (eq : (x:ZMod d)=(y:ZMod d)) : (x:ZMod h)=(y:ZMod h) :=
  (ZMod.intCast_eq_intCast_iff ..).mpr ((Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr dv))
    ((ZMod.intCast_eq_intCast_iff ..).mp eq))

private theorem coincident (S : Finset ℕ) {x y : ℤ} :
    (x:ZMod (S.lcm id))=(y:ZMod (S.lcm id)) ↔ ∀ d ∈ S, (x:ZMod d)=(y:ZMod d) := by
  constructor
  · intro eq d hd
    exact restrict (Finset.dvd_lcm (f:=id) hd) eq
  · intro all
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,Int.natCast_dvd]
    exact Finset.lcm_dvd fun d hd => Int.natCast_dvd.mp ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (all d hd))

/-- If the label is distinguishable at the shared divisor, local choices
agree at all widths precisely when there is a single choice modulo the lcm. -/
theorem align {I : Type*} (labels : I→ℤ) (S : Finset ℕ) (has : S.Nonempty)
    {h : ℕ} (common : ∀d∈S,h∣d) (sep : Function.Injective fun i=>(labels i:ZMod h))
    (x : ℤ) :
    (∀ d∈S, ∃ i,(x:ZMod d)=(labels i:ZMod d)) ↔
      ∃! i,(x:ZMod (S.lcm id))=(labels i:ZMod (S.lcm id)) := by
  obtain ⟨d₀,hd₀⟩:=has
  constructor
  · intro loc
    obtain ⟨i,base⟩:=loc d₀ hd₀
    have anchor:=restrict (common d₀ hd₀) base
    refine ⟨i,(coincident S).mpr ?_,?_⟩
    · intro d hd
      obtain ⟨j,eq⟩:=loc d hd
      have same:=sep ((restrict (common d hd) eq).symm.trans anchor)
      simpa only [same] using eq
    · intro j eq
      exact sep ((restrict (common d₀ hd₀) ((coincident S).mp eq d₀ hd₀)).symm.trans anchor)
  · rintro ⟨i,atLCM,_⟩ d hd
    exact ⟨i,(coincident S).mp atLCM d hd⟩

/-- Each edge may use a different shared divisor. -/
def linked {I : Type*} (labels : I→ℤ) (d e : ℕ) :=
  Function.Injective fun i=>(labels i:ZMod (d.gcd e))

private theorem node_injective {I : Type*} (labels : I→ℤ) {S : Finset ℕ}
    (root v : S) (base : Function.Injective fun i=>(labels i:ZMod root.val))
    (path : Relation.ReflTransGen (fun u w : S=> linked labels u.val w.val) root v) :
    Function.Injective fun i=>(labels i:ZMod v.val) := by
  induction path with
  | refl => exact base
  | tail _ edge _ => exact fun _ _ e=>edge (restrict (Nat.gcd_dvd_right ..) e)

/-- A chain of overlaps can align all local labels even when the gcd of
every width in the family is one. -/
theorem align_connected {I : Type*} (labels : I→ℤ) (S : Finset ℕ) (root : S)
    (base : Function.Injective fun i=>(labels i:ZMod root.val))
    (paths : ∀v:S,Relation.ReflTransGen (fun u w : S=>linked labels u.val w.val) root v)
    (x : ℤ) :
    (∀ d∈S, ∃ i,(x:ZMod d)=(labels i:ZMod d)) ↔
      ∃! i,(x:ZMod (S.lcm id))=(labels i:ZMod (S.lcm id)) := by
  constructor
  · intro loc
    let pick (v : S) := Classical.choose (loc v.val v.prop)
    have agrees (v : S) : (x:ZMod v.val)=(labels (pick v):ZMod v.val) :=
      Classical.choose_spec (loc v.val v.prop)
    have same (v : S) (path : Relation.ReflTransGen (fun u w : S=>linked labels u.val w.val) root v) :
        pick root=pick v := by
      induction path with
      | refl => rfl
      | @tail u v _ edge ih =>
        exact ih.trans (edge ((restrict (Nat.gcd_dvd_left u.val v.val) (agrees u)).symm.trans
          (restrict (Nat.gcd_dvd_right u.val v.val) (agrees v))))
    refine ⟨pick root,(coincident S).mpr ?_,?_⟩
    · intro d hd
      exact same ⟨d,hd⟩ (paths _) ▸ agrees ⟨d,hd⟩
    · intro j eq
      exact base (((coincident S).mp eq root.val root.prop).symm.trans (agrees root))
  · rintro ⟨i,eq,_⟩ d hd
    exact ⟨i,(coincident S).mp eq d hd⟩

def labels (p q : ℕ) : Fin 4 → ℤ := ![(p:ℤ),q,-(p:ℤ),-(q:ℤ)]

/-- A public product test suffices to tell whether this common prime can
distinguish the four labels. Neither signed product may be a square at h. -/
theorem public_anchor {h p q : ℕ} [Fact h.Prime] (large : 2<h)
    (plus : ¬IsSquare ((p*q:ℕ):ZMod h)) (minus : ¬IsSquare (-((p*q:ℕ):ZMod h))) :
    Function.Injective fun i=>(labels p q i:ZMod h) := by
  let a : ZMod h := p
  let b : ZMod h := q
  rw [Nat.cast_mul] at plus minus
  change ¬ IsSquare (a*b) at plus
  change ¬ IsSquare (-(a*b)) at minus
  have two : (2:ZMod h)≠0 := by
    exact fun e=>Nat.not_dvd_of_pos_of_lt (by decide) large ((ZMod.natCast_zmod_eq_zero_iff_dvd 2 h).mp e)
  have nA : a≠0 := fun e=>plus ⟨0,by simp [e]⟩
  have nB : b≠0 := fun e=>plus ⟨0,by simp [e]⟩
  have apart : a≠b := fun e=>plus ⟨b,by rw [e]⟩
  have skew : a≠-b := fun e=>minus ⟨b,by rw [e,neg_mul,neg_neg]⟩
  have revSkew : b≠-a := fun e=>skew (by rw [e,neg_neg])
  have noSelf {z : ZMod h} (nz : z≠0) : z≠-z := by
    intro eq
    exact (mul_ne_zero two nz) (by linear_combination eq)
  have noA:=noSelf nA
  have noB:=noSelf nB
  have asList (i : Fin 4) : (labels p q i:ZMod h)=![a,b,-a,-b] i := by
    fin_cases i <;> simp [labels,a,b]
  intro i j eq
  change (labels p q i:ZMod h)=(labels p q j:ZMod h) at eq
  rw [asList,asList] at eq
  fin_cases i <;> fin_cases j <;> simp_all
  · exact noSelf nA eq.symm
  · exact noSelf nB eq.symm

/-- The anchor test at five is computable from a single public remainder. -/
theorem five {p q : ℕ} (residue : (p*q)%5=2 ∨ (p*q)%5=3) :
    Function.Injective fun i=>(labels p q i:ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have nonsq {a : ZMod 5} (r : a=2 ∨ a=3) : ¬IsSquare a := by
    rintro ⟨u,eq⟩
    rcases r with rfl|rfl <;> fin_cases u <;> revert eq <;> decide
  have cast : ((p*q:ℕ):ZMod 5)=2 ∨ ((p*q:ℕ):ZMod 5)=3 := by
    rcases residue with r|r
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff ..).mpr r)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff ..).mpr r)
  apply public_anchor (by decide) (nonsq cast)
  apply nonsq
  rcases cast with eq|eq <;> rw [eq] <;> decide

/-- Membership uses only the public integer and the supplied grid parities. -/
noncomputable def accepts (d n : ℕ) (bits : ℕ→ZMod 2) (x : ℤ) : Prop :=
  if zero : d=0 then False else
    letI : NeZero d := ⟨zero⟩
    if cop : n.Coprime d then
      ∃u∈possible (ZMod.unitOfCoprime n cop) (n%(d*2)) bits, (x:ZMod d)=u.val
    else False

private theorem local_iff {d p q h : ℕ} (od : Odd d) (size : 1<d) (hp : p.Prime)
    (hq : q.Prime) (ne : p≠q) (po : Odd p) (qo : Odd q) (pu : p.Coprime d)
    (qu : q.Coprime d) (hd : h∣d)
    (sep : Function.Injective fun i=>(labels p q i:ZMod h)) (x : ℤ) :
    accepts d (p*q) (fun j=>(JacobiEighthParity.characterSum (p*q) (j*(p*q)/d):ZMod 2)) x ↔
      ∃i,(x:ZMod d)=(labels p q i:ZMod d) := by
  letI : NeZero d := ⟨by omega⟩
  let a:=ZMod.unitOfCoprime p pu
  let b:=ZMod.unitOfCoprime q qu
  have cop : (p*q).Coprime d := Nat.coprime_mul_iff_left.mpr ⟨pu,qu⟩
  have product : ZMod.unitOfCoprime (p*q) cop=a*b := Units.ext (by simp [a,b])
  have inj : Function.Injective fun i=>(labels p q i:ZMod d) := fun _ _ e=>sep (restrict hd e)
  have diff : a≠b := by
    intro eq
    have v:=congrArg Units.val eq
    exact (by decide : (0:Fin 4)≠1) (inj (show (labels p q 0:ZMod d)=(labels p q 1:ZMod d) by simpa [labels,a,b] using v))
  have opp : a≠-b := by
    intro eq
    have v:=congrArg Units.val eq
    exact (by decide : (0:Fin 4)≠3) (inj (show (labels p q 0:ZMod d)=(labels p q 3:ZMod d) by simpa [labels,a,b] using v))
  rw [accepts,dif_neg (by omega : d≠0),dif_pos cop,product,actual od hp hq ne po qo pu qu,
    ordinary_set size od a b diff opp]
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro ⟨u,hu,eq⟩
    rcases hu with rfl|rfl|rfl|rfl
    · exact ⟨0,by simpa [labels,a] using eq⟩
    · exact ⟨1,by simpa [labels,b] using eq⟩
    · exact ⟨2,by simpa [labels,a] using eq⟩
    · exact ⟨3,by simpa [labels,b] using eq⟩
  · rintro ⟨i,eq⟩
    fin_cases i
    · exact ⟨a,Or.inl rfl,by simpa [labels,a] using eq⟩
    · exact ⟨b,Or.inr (Or.inl rfl),by simpa [labels,b] using eq⟩
    · exact ⟨-a,Or.inr (Or.inr (Or.inl rfl)),by simpa [labels,a] using eq⟩
    · exact ⟨-b,Or.inr (Or.inr (Or.inr rfl)),by simpa [labels,b] using eq⟩

theorem measured {p q h : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (po : Odd p)
    (qo : Odd q) (S : Finset ℕ) (has : S.Nonempty)
    (widths : ∀d∈S,Odd d ∧ 1<d ∧ h∣d ∧ p.Coprime d ∧ q.Coprime d)
    (sep : Function.Injective fun i=>(labels p q i:ZMod h)) (x : ℤ) :
    (∀d∈S,accepts d (p*q) (fun j=>(JacobiEighthParity.characterSum (p*q) (j*(p*q)/d):ZMod 2)) x) ↔
    ∃!i,(x:ZMod (S.lcm id))=(labels p q i:ZMod (S.lcm id)) := by
  rw [←align (labels p q) S has (fun d hd=>(widths d hd).2.2.1) sep]
  apply forall_congr' fun d=> forall_congr' fun hd=> ?_
  obtain ⟨odd,size,dv,pu,qu⟩:=widths d hd
  exact local_iff odd size hp hq ne po qo pu qu dv sep x

/-- The measured version for a connected family of overlapping widths. -/
theorem measured_connected {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (S : Finset ℕ) (root : S)
    (widths : ∀d∈S,Odd d ∧ 1<d ∧ p.Coprime d ∧ q.Coprime d)
    (base : Function.Injective fun i=>(labels p q i:ZMod root.val))
    (paths : ∀v:S,Relation.ReflTransGen (fun u w : S=>linked (labels p q) u.val w.val) root v)
    (x : ℤ) :
    (∀d∈S,accepts d (p*q) (fun j=>(JacobiEighthParity.characterSum (p*q) (j*(p*q)/d):ZMod 2)) x) ↔
    ∃!i,(x:ZMod (S.lcm id))=(labels p q i:ZMod (S.lcm id)) := by
  rw [←align_connected (labels p q) S root base paths]
  apply forall_congr' fun d=> forall_congr' fun hd=> ?_
  obtain ⟨odd,size,pu,qu⟩:=widths d hd
  exact local_iff odd size hp hq ne po qo pu qu dvd_rfl
    (node_injective (labels p q) root ⟨d,hd⟩ base (paths _)) x

/-- The two overlapping measurements have the resolution of width 385 on
this public remainder. The product and both ordered factors are certified. -/
theorem example_167137 (x : ℤ) :
    (∀d∈({35,55}:Finset ℕ),accepts d 167137
      (fun j=>(JacobiEighthParity.characterSum 167137 (j*167137/d):ZMod 2)) x) ↔
    (x:ZMod 385)∈({12,36,349,373}:Finset (ZMod 385)) := by
  have sizes : ∀d∈({35,55}:Finset ℕ),Odd d ∧ 1<d ∧ 5∣d ∧ Nat.Coprime 397 d ∧ Nat.Coprime 421 d := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> decide
  have obs:=measured (p:=397) (q:=421) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) {35,55} (by simp) sizes (five (Or.inl (by decide))) x
  rw [show 397*421=167137 by decide,show ({35,55}:Finset ℕ).lcm id=385 by decide +kernel] at obs
  rw [obs]
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,eq,_⟩
    fin_cases i
    · exact Or.inl (eq.trans (by decide))
    · exact Or.inr (Or.inl (eq.trans (by decide)))
    · exact Or.inr (Or.inr (Or.inr (eq.trans (by decide))))
    · exact Or.inr (Or.inr (Or.inl (eq.trans (by decide))))
  · intro hs
    have inj : Function.Injective fun i=>(labels 397 421 i:ZMod 385) :=
      fun _ _ e=>five (Or.inl (by decide)) (restrict (by decide : 5∣385) e)
    have lift (i : Fin 4) (hi : (x:ZMod 385)=(labels 397 421 i:ZMod 385)) :
        ∃!j,(x:ZMod 385)=(labels 397 421 j:ZMod 385) := ⟨i,hi,fun _ e=>inj (e.symm.trans hi)⟩
    rcases hs with e|e|e|e
    · exact lift 0 (e.trans (by decide +kernel))
    · exact lift 1 (e.trans (by decide +kernel))
    · exact lift 3 (e.trans (by decide +kernel))
    · exact lift 2 (e.trans (by decide +kernel))

/-- The joins through 5 and 13 align a chain with overall gcd one. -/
theorem example_chain (x : ℤ) :
    (∀d∈({35,65,143}:Finset ℕ),accepts d 167137
      (fun j=>(JacobiEighthParity.characterSum 167137 (j*167137/d):ZMod 2)) x) ↔
    ∃!i,(x:ZMod 5005)=(labels 397 421 i:ZMod 5005) := by
  let S : Finset ℕ := {35,65,143}
  let u : S:=⟨35,by simp [S]⟩
  let v : S:=⟨65,by simp [S]⟩
  let w : S:=⟨143,by simp [S]⟩
  let edge (a b : S) := linked (labels 397 421) a.val b.val
  have uv : edge u v := by
    simp only [edge,u,v,linked]
    rw [show Nat.gcd 35 65=5 by decide]
    exact five (Or.inl (by decide))
  have vw : edge v w := by
    simp only [edge,v,w,linked]
    rw [show Nat.gcd 65 143=13 by decide]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have paths (z : S) : Relation.ReflTransGen edge u z := by
    obtain ⟨z,hz⟩:=z
    simp only [S,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact .refl
    · exact .single uv
    · exact (Relation.ReflTransGen.single uv).tail vw
  have widths : ∀d∈S,Odd d ∧ 1<d ∧ Nat.Coprime 397 d ∧ Nat.Coprime 421 d := by
    intro d hd
    simp only [S,mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl|rfl <;> decide
  have base : Function.Injective fun i=>(labels 397 421 i:ZMod u.val) := fun _ _ e=>
    five (p:=397) (q:=421) (Or.inl (by decide)) (restrict (by decide : 5∣35) e)
  have both:=measured_connected (p:=397) (q:=421) (by norm_num) (by norm_num) (by decide)
    (by decide) (by decide) S u widths base paths x
  rwa [show 397*421=167137 by decide,show S.lcm id=5005 by decide +kernel] at both

end PrimeFactors.OverlappingOddGridReadings
