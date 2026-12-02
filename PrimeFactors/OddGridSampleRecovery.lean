import PrimeFactors.OddGridHarmonicExceptions
import PrimeFactors.OddPrefixLinearDistance
import PrimeFactors.OddGridNearHalf

/-! # Counting ambiguous random queries at one fixed prime product residue

The split into two populations allows a large distance on ordinary comparisons
and a uniform weaker guarantee on the few with a short additive relation. -/

namespace PrimeFactors.OddGridSampleRecovery

open Finset OddPrefixShiftKernel OddGridHarmonics
open scoped Classical

abbrev U (l : ℕ) := (ZMod l)ˣ

private noncomputable def rivals {l : ℕ} [Fact l.Prime] (a b : U l) :=
  univ.filter (fun c : U l => ¬Equivalent a b c (a*b/c))

noncomputable def passes {l : ℕ} [Fact l.Prime] (a b c : U l) :=
  (Icc 1 (l/2)).filter (fun j : ℕ => column a j+column b j = column c j+column (a*b/c) j)

/-- Each ordered sample uses replacement. Confusion means some inequivalent
row agrees with the true pair on every sampled site. -/
noncomputable def ambiguous {l : ℕ} [Fact l.Prime] (a b : U l) (s : ℕ) :=
  (rivals a b).biUnion fun c => Fintype.piFinset (fun _ : Fin s => passes a b c)

private theorem ordinary_cap {l : ℕ} [Fact l.Prime] (odd : Odd l) (a b c : U l)
    (hc : c∈rivals a b) : (passes a b c).card≤31*(l/2)/32 := by
  have prod : a*b=c*(a*b/c) := by simp
  have dis := OddPrefixLinearDistance.fixed_product odd a b c (a*b/c) prod (mem_filter.mp hc).2
  have split := filter_card_add_filter_neg_card_eq_card (s:=Icc 1 (l/2))
    (p:=fun j : ℕ => column a j+column b j=column c j+column (a*b/c) j)
  let hits := (Icc 1 (l/2)).filter fun j : ℕ => column a j+column b j≠column c j+column (a*b/c) j
  have eq : ((Icc 1 (l/2)).filter (fun j : ℕ => ¬column a j+column b j=column c j+column (a*b/c) j))=hits := by
    ext j; simp [hits]
  rw [eq,Nat.card_Icc] at split
  have size : l≤64*hits.card := dis
  change ((Icc 1 (l/2)).filter _).card≤_
  omega

/-- B bounds the number of matching half-grid sites for every comparison without
a short odd relation. The complete sample space has exactly (l/2)^s elements. -/
theorem two_populations {l R : ℕ} [Fact l.Prime] (lo : Odd l) (small : R<l) (ro : Odd R)
    (a b : U l) (B s : ℕ) (regular : ∀c : U l, NoRelation R a.val b.val c.val (a*b/c).val →
      (passes a b c).card≤B) :
    (ambiguous a b s).card ≤ 2*(R+1)^4*(31*(l/2)/32)^s+(l-1)*B^s := by
  classical
  let T:=rivals a b
  let bad (c : U l) := ¬NoRelation R a.val b.val c.val (a*b/c).val
  let E:=T.filter bad
  let G:=T.filter (fun c=>¬bad c)
  let lost (F : Finset (U l)):=F.biUnion (fun c=>Fintype.piFinset (fun _ : Fin s=>passes a b c))
  have split : ambiguous a b s ⊆ lost E ∪ lost G := by
    intro f hf
    obtain ⟨c,hc,miss⟩:=mem_biUnion.mp hf
    by_cases b : bad c
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,b⟩,miss⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,b⟩,miss⟩)
  have ex : (E.image Units.val) ⊆ OddGridHarmonicExceptions.exceptional R a.val b.val := by
    intro x hx
    obtain ⟨c,hc,rfl⟩:=mem_image.mp hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,c.ne_zero,?_⟩
    have h := (mem_filter.mp hc).2
    simpa only [bad,Units.val_div_eq_div_val,Units.val_mul] using h
  have ec : E.card ≤ 2*(R+1)^4 := calc
    _ = (E.image Units.val).card := (card_image_of_injective E (fun _ _ h=>Units.ext h)).symm
    _ ≤ _ := (card_le_card ex).trans (OddGridHarmonicExceptions.card_exceptional small ro ..)
  have gc : G.card≤l-1 := (card_le_univ G).trans_eq (by rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)])
  have ep : (lost E).card≤E.card*(31*(l/2)/32)^s := surviving_sample_count E (passes a b) _ s
    (fun c hc=>ordinary_cap lo a b c (mem_filter.mp hc).1)
  have gp : (lost G).card≤G.card*B^s := surviving_sample_count G (passes a b) B s
    (fun c hc=>regular c (Classical.not_not.mp (mem_filter.mp hc).2))
  exact (card_le_card split).trans ((card_union_le ..).trans
    (Nat.add_le_add (ep.trans (Nat.mul_le_mul_right _ ec)) (gp.trans (Nat.mul_le_mul_right _ gc))))

/-- After seven smoothing steps almost all competitors pass fewer than
three fifths of the sites. The exception count does not grow with the width. -/
theorem seven {l : ℕ} [Fact l.Prime] (lo : Odd l) (large : 2187<l) (a b : U l) (s : ℕ) :
    (ambiguous a b s).card ≤ 45837325148672*(31*(l/2)/32)^s+(l-1)*(3*(l/2)/5)^s := by
  apply two_populations (R:=2187) lo large (by decide)
  intro c free
  let d:=OddGridNearHalf.distance a b c (a*b/c)
  have diff : 2*(l/2)<5*d := (OddGridNearHalf.two_fifths lo a b c (a*b/c) (by omega) free).1
  have split:=filter_card_add_filter_neg_card_eq_card (s:=Icc 1 (l/2))
    (p:=fun j : ℕ => column a j+column b j=column c j+column (a*b/c) j)
  have eq : ((Icc 1 (l/2)).filter (fun j : ℕ => ¬column a j+column b j=column c j+column (a*b/c) j)).card=d := by
    apply congrArg Finset.card
    ext j; simp
  rw [eq,Nat.card_Icc] at split
  change ((Icc 1 (l/2)).filter _).card≤_
  omega

private theorem scale_power {p H j z : ℕ} (h : j*p≤z*H) (s : ℕ) :
    j^s*p^s≤z^s*H^s := by simpa only [←mul_pow] using Nat.pow_le_pow_left h s

set_option exponentiation.threshold 16384 in
/-- Uniform ordered sampling with replacement. For every fixed true pair,
at most one in 2^24 samples of length 1536 remain ambiguous throughout
this width range. Dividing by the full sample-space size turns the count
into the corresponding probability. -/
theorem finite_sample {l : ℕ} [Fact l.Prime] (lo : Odd l) (large : 2187<l)
    (wide : l≤2^1024) (a b : U l) :
    2^24*(ambiguous a b 1536).card ≤ (l/2)^1536 := by
  let H := l/2
  let P := 31*H/32
  let Q := 3*H/5
  let E := 45837325148672
  have cap : (ambiguous a b 1536).card≤E*P^1536+2^1024*Q^1536 :=
    (seven lo large a b _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : l-1≤2^1024)) _)
  have bp : 32^1536*P^1536≤31^1536*H^1536 := scale_power (Nat.mul_div_le (31*H) 32) _
  have bq : 5^1536*Q^1536≤3^1536*H^1536 := scale_power (Nat.mul_div_le (3*H) 5) _
  have numeric : 2^24*(E*5^1536*31^1536+2^1024*32^1536*3^1536)≤32^1536*5^1536 := by
    dsimp only [E]; decide +kernel
  apply Nat.le_of_mul_le_mul_left (c:=32^1536*5^1536) _ (by positivity)
  calc
    _ ≤ (32^1536*5^1536)*(2^24*(E*P^1536+2^1024*Q^1536)) := by gcongr
    _ = 2^24*((E*5^1536)*(32^1536*P^1536)+(2^1024*32^1536)*(5^1536*Q^1536)) := by ring
    _ ≤ 2^24*((E*5^1536)*(31^1536*H^1536)+(2^1024*32^1536)*(3^1536*H^1536)) := by gcongr
    _ = (2^24*(E*5^1536*31^1536+2^1024*32^1536*3^1536))*H^1536 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ numeric

open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- At each site, equality of the actual prefix readings is exactly equality
of the modular column sums. The public remainder is shared modulo twice the width. -/
theorem reading_iff {l p q a b : ℕ} [NeZero l] (lo : Odd l) (pp : p.Prime) (qp : q.Prime)
    (ap : a.Prime) (bp : b.Prime) (pq : p≠q) (ab : a≠b)
    (po : Odd p) (qo : Odd q) (ao : Odd a) (bo : Odd b)
    (pc : p.Coprime l) (qc : q.Coprime l) (ac : a.Coprime l) (bc : b.Coprime l)
    (prod : p*q ≡ a*b [MOD l*2]) (j : ℕ) :
    (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit)=
      (JacobiEighthParity.characterSum (a*b) (j*(a*b)/l):Bit) ↔
    column (ZMod.unitOfCoprime p pc) j+column (ZMod.unitOfCoprime q qc) j =
      column (ZMod.unitOfCoprime a ac) j+column (ZMod.unitOfCoprime b bc) j := by
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
    FiniteRationalPrefixAmbiguity.raw_four_floors ap bp ab,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j]
  have P:=OddPrimePrefixRecovery.floor_column lo po pc j
  have Q:=OddPrimePrefixRecovery.floor_column lo qo qc j
  have A:=OddPrimePrefixRecovery.floor_column lo ao ac j
  have B:=OddPrimePrefixRecovery.floor_column lo bo bc j
  constructor
  · intro h; linear_combination h+P+Q-A-B
  · intro h; linear_combination h-P-Q+A+B

/-- Four deliberately chosen primes realize the nonresonant comparison (1,8)
against (2,4). The public residue is the same at twice the prime grid width. -/
theorem prime_control : Nat.Prime 65537 ∧ Nat.Prime 917519 ∧ Nat.Prime 983063 ∧
    Nat.Prime 4915277 ∧ Nat.Prime 4915279 ∧
    917519*983063=901978980697 ∧ 4915277*4915279=24159957817283 ∧
    901978980697%131074=65545 ∧ 24159957817283%131074=65545 ∧
    NoRelation 2187 (917519:ZMod 65537) 983063 4915277 4915279 := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by decide,by decide,by decide,by decide,?_⟩
  have a : (917519:ZMod 65537)=1 := by decide +kernel
  have b : (983063:ZMod 65537)=8 := by decide +kernel
  have c : (4915277:ZMod 65537)=2 := by decide +kernel
  have d : (4915279:ZMod 65537)=4 := by decide +kernel
  rw [a,b,c,d]
  exact OddGridNearHalf.powers_of_two (by decide)

end PrimeFactors.OddGridSampleRecovery
