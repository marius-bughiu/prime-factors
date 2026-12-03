import PrimeFactors.CubicDiscriminantGate
import PrimeFactors.CRTScreenCount
import PrimeFactors.CubicCoefficientSampling
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! Exact local and CRT populations of the two discriminant signs on regular norm-one cubics. -/
namespace PrimeFactors.CubicDiscriminantPopulation

open Finset CubicDiscriminantGate CubicIrreducibleFamily CubicRegularCoefficientCount
open scoped Classical

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

noncomputable def negative (p : ℕ) [Fact p.Prime] : Finset (Row p) :=
  univ.filter fun r=>¬IsSquare (disc r.1 r.2)

noncomputable def positive (p : ℕ) [Fact p.Prime] : Finset (Row p) := regular p \ negative p

private noncomputable abbrev Parameters (p : ℕ) [Fact p.Prime] :=
  Σ b : ZMod p, {c : ZMod p // ¬IsSquare (b^2-4*c)}

private noncomputable def project (z : Parameters p) : Row p := make z.1 z.2.1

private theorem nonzero (z : Parameters p) : z.2.1≠0 := by
  intro h;apply z.2.2;rw [h,mul_zero,sub_zero];exact ⟨_,pow_two _⟩

private theorem unique_root (odd : p≠2) (z : Parameters p) (x : ZMod p) :
    BaseRoot (project z) x ↔ x=z.2.1⁻¹ := by
  rw [project,root_make (nonzero z),or_iff_left]
  exact fun h=> z.2.2 ((quadratic_iff odd ..).mp ⟨x,h⟩)

private theorem injective (odd : p≠2) : Function.Injective (project (p:=p)) := by
  intro z w eq
  have hz:= (unique_root odd z z.2.1⁻¹).mpr rfl
  rw [eq,unique_root] at hz
  have c:=inv_injective hz
  have b:=congrArg Prod.fst eq
  change z.1+z.2.1⁻¹=w.1+w.2.1⁻¹ at b
  rw [c,add_left_inj] at b
  obtain ⟨b₁,⟨c₁,h₁⟩⟩:=z
  obtain ⟨b₂,⟨c₂,h₂⟩⟩:=w
  dsimp at b c;subst b₂;subst c₂;rfl
  assumption

theorem negative_count (odd : p≠2) : (negative p).card=p*((p-1)/2) := by
  classical
  have eq : negative p=univ.image (project (p:=p)):=by
    ext r
    simp only [negative,mem_filter,mem_univ,true_and,mem_image,←mixed_iff odd]
    constructor
    · rintro ⟨b,c,hc,h,hn⟩
      exact ⟨⟨b,⟨c,fun hs=>hn ((quadratic_iff odd ..).mpr hs)⟩⟩,h⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,_,nonzero z,rfl,fun x=>z.2.2 ((quadratic_iff odd ..).mp x)⟩
  rw [eq,card_image_of_injective _ (injective odd),card_univ,Fintype.card_sigma]
  have four : (4:ZMod p)≠0:=by
    rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero (two_ne odd) (two_ne odd)
  have size (b : ZMod p) : Fintype.card {c : ZMod p // ¬IsSquare (b^2-4*c)}=(p-1)/2:=by
    rw [←Nat.card_eq_fintype_card];exact PrimeFactors.crtScreen_nonsquare_count p odd b 4 four
  simp [size,ZMod.card]

theorem negative_subset : negative p⊆regular p := by
  intro r h;apply (regular_iff r).mpr;intro zero
  exact (mem_filter.mp h).2 (zero ▸ IsSquare.zero)

theorem local_counts (odd : p≠2) :
    (positive p).card=(negative p).card+1 ∧ (regular p).card=2*(negative p).card+1 := by
  have h : (positive p).card+(negative p).card=(regular p).card:=card_sdiff_add_card_eq_card negative_subset
  have count:=CubicRegularCoefficientCount.count (p:=p)
  obtain ⟨k,hk⟩:=(Fact.out : p.Prime).odd_of_ne_two odd
  have half : (p-1)/2=k:=by omega
  have sub : p^2-p=2*(p*k):=by
    apply Nat.sub_eq_of_eq_add;rw [hk];ring
  rw [negative_count odd,half] at h ⊢
  omega

theorem positive_iff (r : Row p) :
    r∈positive p ↔ disc r.1 r.2≠0 ∧ IsSquare (disc r.1 r.2) := by
  simp [positive,negative,regular_iff]

/-- Regular rows that split completely, obtained by removing the
irreducible type from the positive-discriminant cell. -/
noncomputable def splitRows (p : ℕ) [Fact p.Prime] := positive p \ family p

theorem irreducible_subset : family p⊆positive p := by
  intro r hr
  apply (positive_iff r).mpr
  exact ⟨(regular_iff r).mp (mem_filter.mpr ⟨mem_univ _,three hr⟩),irreducible_square hr⟩

open private base_free eval_mem from PrimeFactors.CubicIrreducibleFamily
open private frobBase from PrimeFactors.LucasNormExactCount

theorem mem_splitRows (odd : p≠2) (r : Row p) :
    r∈splitRows p ↔ r∈regular p ∧ FullySplit r := by
  simp only [splitRows,mem_sdiff,positive_iff,←regular_iff,square_iff odd]
  constructor
  · rintro ⟨⟨reg,or⟩,irr⟩;exact ⟨reg,or.resolve_left irr⟩
  · rintro ⟨reg,split⟩;refine ⟨⟨reg,Or.inr split⟩,?_⟩
    rintro irr
    obtain ⟨a,b,c,A,B,C⟩:=split
    let f:=algebraMap (ZMod p) (Ext p)
    have h : a^3-r.1*a^2+r.2*a-1=0:=by rw [A,B];linear_combination C
    have mem : f a∈roots r:=(eval_mem ..).mpr (by
      simpa only [map_sub,map_add,map_mul,map_pow,map_one,map_zero,f] using congrArg f h)
    exact base_free irr mem (frobBase a)

theorem split_count (odd : p≠2) :
    6*(splitRows p).card+3*(p-1)=(p-1)^2+2*(Nat.gcd 3 (p-1)) := by
  have partition : (splitRows p).card+(family p).card=(positive p).card:=
    card_sdiff_add_card_eq_card irreducible_subset
  have sizes:=(local_counts odd).1
  have irr:=CubicIrreducibleFamilyCount.denominator (p:=p)
  unfold M CubicIrreducibleFamilyCount.baseSize at irr
  have g : Nat.gcd 3 (p-1)≤3:=Nat.gcd_le_left _ (by decide)
  obtain ⟨k,hk⟩:=(Fact.out : p.Prime).odd_of_ne_two odd
  have half : (p-1)/2=k:=by omega
  have sub : p-1=2*k:=by omega
  have pp : p^2+p+1=4*k^2+6*k+3:=by rw [hk];ring
  have box : (p-1)^2=4*k^2:=by rw [sub];ring
  have pk : p*k=2*k^2+k:=by rw [hk];ring
  rw [negative_count odd,half,pk] at sizes
  rw [pp,sub] at irr
  rw [sub] at g
  rw [box,sub]
  omega

theorem symbol_local (odd : p≠2) (r s : ℤ)
    (nz : disc (r:ZMod p) (s:ZMod p)≠0) :
    jacobiSym (disc r s) p=if Mixed ((r:ZMod p),(s:ZMod p)) then -1 else 1 := by
  rw [←jacobiSym.legendreSym.to_jacobiSym]
  have red : ((disc r s : ℤ):ZMod p)=disc (r:ZMod p) (s:ZMod p):=by simp [disc]
  split_ifs with h
  · rw [legendreSym.eq_neg_one_iff,red];exact (mixed_iff odd _).mp h
  · apply (legendreSym.eq_one_iff p (red ▸ nz)).mpr
    rw [red];simpa only [mixed_iff odd,not_not] using h

/-- At the public product, the Jacobi sign is positive precisely when the
two splitting types have the same mixed status. -/
theorem symbol_product (op : p≠2) (oq : q≠2) (r s : ℤ)
    (hp : disc (r:ZMod p) (s:ZMod p)≠0) (hq : disc (r:ZMod q) (s:ZMod q)≠0) :
    jacobiSym (disc r s) (p*q)=
      if (Mixed ((r:ZMod p),(s:ZMod p)) ↔ Mixed ((r:ZMod q),(s:ZMod q))) then 1 else -1 := by
  rw [jacobiSym.mul_right,symbol_local op r s hp,symbol_local oq r s hq]
  split_ifs <;> simp_all

theorem symbol_zero (r s : ℤ) :
    jacobiSym (disc r s) (p*q)=0 ↔
      ((r:ZMod p),(s:ZMod p))∉regular p ∨ ((r:ZMod q),(s:ZMod q))∉regular q := by
  rw [jacobiSym.mul_right,←jacobiSym.legendreSym.to_jacobiSym,←jacobiSym.legendreSym.to_jacobiSym,
    mul_eq_zero,legendreSym.eq_zero_iff,legendreSym.eq_zero_iff]
  simp [regular_iff,disc]

open CubicCoefficientSampling

/-- The two CRT discriminant-sign cells, each an actual subset of global coefficient pairs. -/
noncomputable def bucket (co : p.Coprime q) (same : Bool) : Finset (Row (p*q)) :=
  sample co (positive p) (if same then positive q else negative q) ∪
    sample co (negative p) (if same then negative q else positive q)

private theorem separate : Disjoint (positive p) (negative p) := disjoint_sdiff_self_left

omit [Fact p.Prime] [Fact q.Prime] in
private theorem left_mem {z : Row (p*q)} (co : p.Coprime q)
    {A : Finset (Row p)} {B : Finset (Row q)} :
    z∈sample co A B ↔ (rowCRT co z).1∈A ∧ (rowCRT co z).2∈B := by
  simp only [sample,mem_map,mem_product,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x,h,rfl⟩;simpa using h
  · intro h; exact ⟨_,h,Equiv.symm_apply_apply ..⟩

theorem bucket_size (op : p≠2) (oq : q≠2) (co : p.Coprime q) :
    2*(bucket co true).card=(regular p).card*(regular q).card+1 ∧
    2*(bucket co false).card+1=(regular p).card*(regular q).card := by
  have dis (C D : Finset (Row q)) : Disjoint (sample co (positive p) C) (sample co (negative p) D):=by
    apply disjoint_left.mpr
    intro x h hx
    exact disjoint_left.mp separate ((left_mem co).mp h).1 ((left_mem co).mp hx).1
  obtain ⟨P,T⟩:=local_counts op
  obtain ⟨Q,U⟩:=local_counts oq
  simp only [bucket,Bool.false_eq_true,if_false,if_true,card_union_of_disjoint (dis ..),
    sample_card,P,Q,T,U]
  constructor <;> ring

private theorem right_cast (co : p.Coprime q) (u : Row (p*q)) :
    (rowCRT co u).2=((u.1.val:ZMod q),(u.2.val:ZMod q)) := by
  let e:=ZMod.chineseRemainder co
  have red (z : ZMod (p*q)) : (e z).2=(z.val:ZMod q):=by
    have h:=congrArg Prod.snd (map_natCast e z.val)
    rwa [ZMod.natCast_zmod_val] at h
  exact Prod.ext (red _) (red _)

open private PrimeFactors.CubicCoefficientSampling.left_cast from PrimeFactors.CubicCoefficientSampling

/-- Membership in a CRT cell is exactly squarefreeness at both primes and
the indicated publicly computable integer Jacobi symbol. -/
theorem bucket_iff (op : p≠2) (oq : q≠2) (co : p.Coprime q) (z : Row (p*q)) (same : Bool) :
    z∈bucket co same ↔ z∈sample co (regular p) (regular q) ∧
    jacobiSym (disc (z.1.val:ℤ) (z.2.val:ℤ)) (p*q)=(if same then 1 else -1) := by
  let l:Row p:=((z.1.val:ZMod p),(z.2.val:ZMod p))
  let r:Row q:=((z.1.val:ZMod q),(z.2.val:ZMod q))
  have J (hl : disc l.1 l.2≠0) (hr : disc r.1 r.2≠0) :
      jacobiSym (disc (z.1.val:ℤ) (z.2.val:ℤ)) (p*q)=(if (Mixed l ↔ Mixed r) then 1 else -1):=by
    simpa only [Int.cast_natCast] using symbol_product op oq (z.1.val:ℤ) (z.2.val:ℤ)
      (by simpa only [Int.cast_natCast] using hl) (by simpa only [Int.cast_natCast] using hr)
  have neg {t : ℕ} [Fact t.Prime] (x : Row t) :
      x∈negative t ↔ x∈regular t ∧ ¬IsSquare (disc x.1 x.2):=
    ⟨fun h=>⟨negative_subset h,(mem_filter.mp h).2⟩,fun h=>mem_filter.mpr ⟨mem_univ _,h.2⟩⟩
  have pos {t : ℕ} [Fact t.Prime] (x : Row t) :
      x∈positive t ↔ x∈regular t ∧ IsSquare (disc x.1 x.2):=by rw [positive_iff,regular_iff]
  have L : (rowCRT co z).1=l:=PrimeFactors.CubicCoefficientSampling.left_cast co z
  have R : (rowCRT co z).2=r:=right_cast co z
  cases same <;> simp only [bucket,mem_union,if_true,Bool.false_eq_true,if_false,left_mem,L,R,neg,pos] <;>
    by_cases hl : l∈regular p <;> by_cases hr : r∈regular q
  all_goals try solve | simp [hl,hr]
  all_goals
    have eq:=J ((regular_iff l).mp hl) ((regular_iff r).mp hr)
    simp only [mixed_iff op,mixed_iff oq] at eq
    rw [eq]
    by_cases sqL : IsSquare (disc l.1 l.2) <;> by_cases sqR : IsSquare (disc r.1 r.2) <;>
      simp [hl,hr,eq,sqL,sqR]

end PrimeFactors.CubicDiscriminantPopulation
