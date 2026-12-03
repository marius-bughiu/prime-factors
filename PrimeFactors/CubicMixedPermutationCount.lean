import PrimeFactors.CubicRootPermutation
import PrimeFactors.FrobeniusFixedCounts
import Mathlib.FieldTheory.Finite.GaloisField

/-! Exact size of the squarefree mixed-splitting cubic spectra preserved
by the qth-power map. The non-base quadratic roots occur in conjugate pairs. -/
namespace PrimeFactors.CubicMixedPermutationCount

open Finset CubicRootPermutation
open scoped Classical

variable {G : Type*} [CommGroup G] [Fintype G]

noncomputable def kernel (G : Type*) [CommGroup G] [Fintype G] (n : ℕ) :=
  univ.filter fun y : G=>y^n=1

private theorem mem_kernel {y : G} {n : ℕ} : y∈kernel G n ↔ y^n=1 := by simp [kernel]

private theorem inter (a b : ℕ) : kernel G a ∩ kernel G b = kernel G (a.gcd b) := by
  ext y
  simp only [mem_inter,mem_kernel,←orderOf_dvd_iff_pow_eq_one,Nat.dvd_gcd_iff]

/-- The non-base units which can supply the conjugate pair. -/
noncomputable def seeds (G : Type*) [CommGroup G] [Fintype G] (p q : ℕ) :=
  (kernel G (q-1) ∪ kernel G (q-p)) \ kernel G (p-1)

/-- Inclusion-exclusion is exact: the common part is in the base field. -/
theorem seed_count [IsCyclic G] {p q : ℕ} (po : 1<p) (lt : p<q) (size : Fintype.card G=p^2-1) :
    (seeds G p q).card+2*((p-1).gcd (q-1))=(q-1).gcd (p^2-1)+(q-p).gcd (p^2-1) := by
  classical
  let A:=kernel G (q-1)
  let B:=kernel G (q-p)
  let C:=kernel G (p-1)
  let g:=(p-1).gcd (q-1)
  let D:=kernel G g
  have add : q-1=(q-p)+(p-1):=by omega
  have gcds : (q-1).gcd (q-p)=g ∧ (q-1).gcd (p-1)=g ∧ (q-p).gcd (p-1)=g := by
    dsimp only [g]; rw [add];simp [Nat.gcd_comm]
  have ab : A∩B=D:=(inter ..).trans (congrArg (kernel G) gcds.1)
  have ac : A∩C=D:=(inter ..).trans (congrArg (kernel G) gcds.2.1)
  have bc : B∩C=D:=(inter ..).trans (congrArg (kernel G) gcds.2.2)
  have inner : (A∪B)∩C=D:=by rw [union_inter_distrib_right,ac,bc,union_self]
  have divide : p-1∣p^2-1:=by
    refine ⟨p+1,?_⟩
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show p≠0 by omega)
    change (t+1)^2-1=t*(t+1+1)
    have power : (t+1)^2=t*(t+1+1)+1:=by ring
    omega
  have count (e : ℕ) : (kernel G e).card=e.gcd (p^2-1) := by
    rw [←size];exact FrobeniusFixedCounts.cyclic_count G e
  have gain : D.card=g:=(count g).trans (Nat.gcd_eq_left ((Nat.gcd_dvd_left ..).trans divide))
  have sums:=card_union_add_card_inter A B
  have removed:=card_sdiff_add_card_inter (A∪B) C
  rw [ab,gain] at sums;rw [inner,gain] at removed
  change (seeds G p q).card+g=_ at removed
  change _=A.card+B.card at sums
  rw [←count,←count];change _=A.card+B.card
  change _+2*g=_
  omega

omit [Fintype G] in
private theorem same_pow (x : G) {a b : ℕ} (le : a≤b) : x^b=x^a ↔ x^(b-a)=1 := by
  have eq : x^(b-a)*x^a=x^b:=by rw [←pow_add,Nat.sub_add_cancel le]
  rw [←eq];exact mul_eq_right

private theorem mem_seed {p q : ℕ} (po : 1<p) (lt : p<q) (x : G) :
    x∈seeds G p q ↔ (x^q=x ∨ x^q=x^p) ∧ x^p≠x := by
  simp only [seeds,mem_sdiff,mem_union,mem_kernel]
  rw [←same_pow x (by omega : 1≤q),←same_pow x lt.le,←same_pow x po.le,pow_one]

omit [Fintype G] in
private theorem commute (x : G) (a b : ℕ) : (x^a)^b=(x^b)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]

/-- In a multiplicative group of size p²−1 the p-power map is an involution. -/
theorem twice {p : ℕ} (po : 1<p) (size : Fintype.card G=p^2-1) (x : G) : (x^p)^p=x := by
  have exp:=pow_card_eq_one (x:=x)
  change x^(Fintype.card G)=1 at exp
  rw [size] at exp
  have le : 1≤p^2:=Nat.one_le_pow _ _ (by omega)
  calc (x^p)^p=x^(p*p):=(pow_mul ..).symm
       _ = x^((p^2-1)+1):=by rw [Nat.sub_add_cancel le,sq]
       _ = x:=by rw [pow_succ,exp,one_mul]

omit [CommGroup G] [Fintype G] in
/-- Every mixed code is repeated exactly twice, once per conjugate root. -/
private theorem paired_image {T : Type*} [DecidableEq T] (S : Finset G) (P : G→G) (code : G→T)
    (closed : ∀u∈S,P u∈S) (other : ∀u∈S,P u≠u)
    (same : ∀u∈S,∀v∈S,code v=code u ↔ v=u ∨ v=P u) :
    2*(S.image code).card=S.card := by
  classical
  have fiber (k) (hk : k∈S.image code) : (S.filter fun u=>code u=k).card=2 := by
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hk
    have eq : (S.filter fun v=>code v=code u)={u,P u} := by
      ext v
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hv,hh⟩;exact (same u hu v hv).mp hh
      · rintro (rfl|rfl)
        · exact ⟨hu,rfl⟩
        · exact ⟨closed u hu,(same u hu _ (closed u hu)).mpr (Or.inr rfl)⟩
    rw [eq,card_pair (Ne.symm (other u hu))]
  have total:=card_eq_sum_card_image code S
  simpa only [sum_congr rfl fiber,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] using total.symm

variable {F : Type*} [Field F] [Fintype F]

/-- The linear root is forced by norm one. -/
def linear (p : ℕ) (u : Fˣ) : F := ((u:F)*((u:F)^p))⁻¹

/-- Sum of roots and sum of inverses. At norm one these are the two
nonconstant elementary symmetric coefficients. -/
def coefficient (p : ℕ) (u : Fˣ) : F×F :=
  (linear p u+(u:F)+(u:F)^p,(linear p u)⁻¹+(u:F)⁻¹+((u:F)^p)⁻¹)

/-- Mixed cubic coefficient pairs. Each polynomial has a non-base root u,
its conjugate u^p and the forced base root. -/
noncomputable def spectra (F : Type*) [Field F] [Fintype F] (p q : ℕ) : Finset (F×F) :=
  (seeds Fˣ p q).image (coefficient p)

omit [Fintype F] in
private theorem norm (p : ℕ) (u : Fˣ) : linear p u*(u:F)*(u:F)^p=1 := by
  rw [mul_assoc,linear,inv_mul_cancel₀ (mul_ne_zero u.ne_zero (pow_ne_zero _ u.ne_zero))]

private theorem unit_card {p : ℕ} (size : Fintype.card F=p^2) : Fintype.card Fˣ=p^2-1 :=by rw [Fintype.card_units,size]

private theorem twice_field {p : ℕ} (po : 1<p) (size : Fintype.card F=p^2) (u : Fˣ) :
    ((u:F)^p)^p=u := by exact_mod_cast congrArg (Units.val : Fˣ→F) (twice po (unit_card size) u)

private theorem base {p : ℕ} (po : 1<p) (size : Fintype.card F=p^2) (u : Fˣ) :
    (linear p u)^p=linear p u := by
  rw [linear,inv_pow,mul_pow,twice_field po size,mul_comm]

private theorem swap_code {p : ℕ} (po : 1<p) (size : Fintype.card F=p^2) (u : Fˣ) :
    coefficient p (u^p)=coefficient p u := by
  simp only [coefficient,linear,Units.val_pow_eq_pow_val,twice_field po size,mul_comm ((u:F)^p) (u:F)]
  congr 1 <;> abel

private theorem partner {p q : ℕ} (po : 1<p) (lt : p<q) (size : Fintype.card F=p^2)
    {u : Fˣ} (hu : u∈seeds Fˣ p q) : u^p∈seeds Fˣ p q := by
  obtain ⟨hit,ne⟩:=(mem_seed po lt u).mp hu
  apply (mem_seed po lt _).mpr
  refine ⟨?_,?_⟩
  · rw [commute u p q]
    exact hit.elim (fun h=>Or.inl (congrArg (·^p) h)) (fun h=>Or.inr (congrArg (·^p) h))
  · rw [twice po (unit_card size)]; exact Ne.symm ne

/-- Over F_(p²), the coefficient pair has exactly two non-base seeds. -/
theorem exact_count {p q : ℕ} (po : 1<p) (lt : p<q) (size : Fintype.card F=p^2) :
    2*(spectra F p q).card+2*((p-1).gcd (q-1))=(q-1).gcd (p^2-1)+(q-p).gcd (p^2-1) := by
  classical
  have doubled : 2*(spectra F p q).card=(seeds Fˣ p q).card := by
    unfold spectra
    apply paired_image (seeds Fˣ p q) (·^p) (coefficient p) (fun _=>partner po lt size) (fun u hu=>((mem_seed po lt u).mp hu).2)
    intro u hu v hv
    constructor
    · intro equal
      have eq := (coefficients_iff (norm p u) (norm p v)).mp (Prod.ext_iff.mp equal)
      have mem : (v:F)∈roots (linear p u) (u:F) ((u:F)^p) := by rw [←eq];simp [roots]
      simp only [roots,Multiset.mem_add,Multiset.mem_singleton] at mem
      rcases mem with (linearv|vu)|other
      · have fix:=base po size u
        rw [←linearv] at fix
        exact False.elim (((mem_seed po lt v).mp hv).2 (Units.ext fix))
      · exact Or.inl (Units.ext vu)
      · exact Or.inr (Units.ext other)
    · rintro (rfl|rfl)
      · rfl
      · exact swap_code po size u
  rw [doubled]; exact seed_count po lt (unit_card size)

/-- The non-base seed condition is equivalent to equality of the actual
multisets of three roots. Commutation with Frobenius rules out a non-base
root mapping to the linear root: its conjugate would then map there too. -/
theorem permutes_iff {p q : ℕ} (po : 1<p) (lt : p<q) (size : Fintype.card F=p^2) (u : Fˣ)
    (nonbase : u^p≠u) :
    roots ((linear p u)^q) ((u:F)^q) (((u:F)^p)^q)=roots (linear p u) (u:F) ((u:F)^p) ↔
      u∈seeds Fˣ p q := by
  have different : (u:F)^p≠u:=fun h=>nonbase (Units.ext h)
  have comm : ((u:F)^p)^q=((u:F)^q)^p:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have fixed:=base po size u
  have double:=twice_field po size u
  rw [mem_seed po lt,and_iff_left nonbase]
  constructor
  · intro eq
    have mon : (u:F)^q∈roots (linear p u) (u:F) ((u:F)^p):=by rw [←eq];simp [roots]
    simp only [roots,Multiset.mem_add,Multiset.mem_singleton] at mon
    rcases mon with (bad|same)|other
    · have partner_bad : ((u:F)^p)^q=linear p u:=by rw [comm,bad,fixed]
      have mem : (u:F)∈roots ((linear p u)^q) ((u:F)^q) (((u:F)^p)^q):=by rw [eq];simp [roots]
      simp only [roots,Multiset.mem_add,Multiset.mem_singleton,bad,partner_bad,or_self] at mem
      have power : ((linear p u)^q)^p=(linear p u)^q:=by rw [←pow_mul,Nat.mul_comm,pow_mul,fixed]
      exfalso;apply different
      rcases mem with (h|h)|h <;> first | exact h.symm ▸ power | exact h.symm ▸ fixed
    · exact Or.inl (Units.ext same)
    · exact Or.inr (Units.ext other)
  · rintro (eq|eq)
    · have fix : (u:F)^q=u:=congrArg Units.val eq
      have other : ((u:F)^p)^q=(u:F)^p:=by rw [comm,fix]
      have l : (linear p u)^q=linear p u:=by rw [linear,inv_pow,mul_pow,fix,other]
      rw [l,other,fix]
    · have sw : (u:F)^q=(u:F)^p:=congrArg Units.val eq
      have other : ((u:F)^p)^q=u:=by rw [comm,sw,double]
      have l : (linear p u)^q=linear p u:=by rw [linear,inv_pow,mul_pow,other,sw,mul_comm]
      rw [l,other,sw];exact add_right_comm _ _ _

/-- Coefficients in a characteristic-p quadratic field are Frobenius fixed,
so they belong to the prime subfield when p is prime. -/
theorem fixed_coefficients {p : ℕ} [Fact p.Prime] [CharP F p] (size : Fintype.card F=p^2) (u : Fˣ) :
    (coefficient p u).1^p=(coefficient p u).1 ∧ (coefficient p u).2^p=(coefficient p u).2 := by
  have po:=(Fact.out : p.Prime).one_lt
  dsimp only [coefficient,Prod.fst,Prod.snd]
  simp only [add_pow_char,inv_pow,base po size,twice_field po size]
  constructor <;> abel

/-- A modulus-independent integer upper bound in terms of just p and q. -/
theorem ceiling {p q : ℕ} (po : 1<p) (lt : p<q) (size : Fintype.card F=p^2) :
    2*(spectra F p q).card+2*((p-1).gcd (q-1))≤(q-1)+(q-p) := by
  rw [exact_count po lt size]; exact Nat.add_le_add (Nat.gcd_le_left _ (by omega)) (Nat.gcd_le_left _ (by omega))

end PrimeFactors.CubicMixedPermutationCount
