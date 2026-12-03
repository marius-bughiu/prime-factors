import PrimeFactors.OddGridFirstThirdExceptions
import PrimeFactors.OddPrimePrefixRecovery
import PrimeFactors.SquareRootPhasePopulation
import PrimeFactors.SumResiduePrimePairs
import PrimeFactors.PrimeGridWindowPopulation
import Mathlib.NumberTheory.LucasLehmer

/-! # Unconditional population transfer for short parity grids

Count possible residue cells by the product and first ending, then lift each
coordinate to the actual interval of 1024-bit primes. Odd parity doubles the
spacing, so each cell contains at most H² ordered prime pairs when 2dH≥X. -/
namespace PrimeFactors.OddGridFirstThirdPopulation

open Finset MixedPrefixSample NormalizedRowExceptionBudget
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible sample ordered primes

/-- Sorted, distinct 1024-bit prime pairs with full 2048-bit product whose
true first ending belongs to the prescribed list for that public remainder. -/
noncomputable def hits {d : ℕ} (R : ZMod d→Finset (ZMod d)) := eligible.filter fun z=>
  (z.1:ZMod d)∈R ((z.1:ZMod d)*(z.2:ZMod d))

theorem hits_mem {d : ℕ} {R : ZMod d→Finset (ZMod d)} {z : ℕ×ℕ} : z∈hits R ↔
    z∈eligible ∧ (z.1:ZMod d)∈R ((z.1:ZMod d)*(z.2:ZMod d)) := mem_filter

attribute [local irreducible] hits

private theorem pair_info {d : ℕ} (R : ZMod d→Finset (ZMod d)) (z : ℕ×ℕ) (hz : z∈hits R) :
    z.1.Prime ∧ z.2.Prime ∧ z.1<z.2 ∧ X≤z.1 ∧ z.2<2*X ∧ 2*X^2≤z.1*z.2 :=
  PrimeGridWindowPopulation.pair_spec (hits_mem.mp hz).1

private def block (d a : ℕ) := (a-X)/(2*d)

private theorem recover {d p q : ℕ} (odd : Odd d) (pl : X≤p) (ql : X≤q)
    (po : Odd p) (qo : Odd q) (res : (p:ZMod d)=(q:ZMod d)) (blk : block d p=block d q) : p=q := by
  have two : p≡q [MOD 2] := (Nat.odd_iff.mp po).trans (Nat.odd_iff.mp qo).symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (Nat.coprime_two_left.mpr odd)).mp
    ⟨two,(ZMod.natCast_eq_natCast_iff ..).mp res⟩
  have tail : p-X≡q-X [MOD 2*d] := Nat.ModEq.add_left_cancel' X (by simpa only [Nat.add_sub_of_le pl,Nat.add_sub_of_le ql] using both)
  have ep:=Nat.mod_add_div (p-X) (2*d)
  have eq:=Nat.mod_add_div (q-X) (2*d)
  dsimp only [block] at blk
  change (p-X)%(2*d)=(q-X)%(2*d) at tail
  rw [blk,tail] at ep; omega

open OddPrefixShiftKernel

/-- Subtract the two publicly determined floor terms from the parity of the
actual inclusive Jacobi sum through site j. -/
noncomputable def observed (d N j : ℕ) : Bit :=
  (JacobiEighthParity.characterSum N (j*N/d):Bit)-((j*N/d:ℕ):Bit)-((j/d:ℕ):Bit)

theorem measured_row {d p q : ℕ} [NeZero d] (odd : Odd d) (pp : p.Prime) (qp : q.Prime)
    (pq : p≠q) (po : Odd p) (qo : Odd q) (a b : (ZMod d)ˣ)
    (pa : a.val=(p:ZMod d)) (qb : b.val=(q:ZMod d)) (j : ℕ) :
    observed d (p*q) j=column a (j:ZMod d)+column b j := by
  have one {r : ℕ} (u : (ZMod d)ˣ) (hu : u.val=(r:ZMod d)) (ro : Odd r) :
      column u (j:ZMod d)+((j*r/d:ℕ):Bit)=(j:Bit) := by
    have cp := (ZMod.isUnit_iff_coprime r d).mp (hu ▸ u.isUnit)
    have same : ZMod.unitOfCoprime r cp=u := Units.ext (by rw [ZMod.coe_unitOfCoprime,hu])
    simpa only [same] using OddPrimePrefixRecovery.floor_column odd ro cp j
  unfold observed
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq]
  have zero : (j:Bit)+(j:Bit)=0 := by rw [←two_mul,show (2:Bit)=0 by decide,zero_mul]
  linear_combination -(one a pa po)-(one b qb qo)-zero

private theorem unit {d p : ℕ} (dp : d.Prime) (pp : p.Prime) (less : d<p) : (p:ZMod d)≠0 := by
  intro zero
  have dv := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp zero
  exact less.ne ((Nat.prime_dvd_prime_iff_eq dp pp).mp dv)

private theorem odd_factor {p : ℕ} (pr : p.Prime) (lo : X≤p) : Odd p := by
  have x : 2<X := by decide +kernel
  exact pr.odd_of_ne_two (by omega)

/-- The selected products have an actual matching inequivalent pair of
unit endings for every observed site, with the same public product. -/
theorem genuine_iff {d p q : ℕ} [Fact d.Prime] (odd : Odd d) :
    (p,q)∈hits (@ambiguous d _) ↔ (p,q)∈eligible ∧
      ∃ a b c e : (ZMod d)ˣ, a.val=(p:ZMod d) ∧ b.val=(q:ZMod d) ∧
        c.val*e.val=(p:ZMod d)*(q:ZMod d) ∧ ¬Equivalent a.val b.val c.val e.val ∧
        ∀j : ℕ, 0<j → j≤(d+2)/3 → observed d (p*q) j=column c (j:ZMod d)+column e j := by
  rw [hits_mem]
  constructor
  · rintro ⟨eligiblePair,hm⟩
    obtain ⟨_,a,b,c,e,ap,ab,ce,ne,eq⟩:=mem_filter.mp hm
    have bq : b.val=(q:ZMod d):=mul_left_cancel₀ a.ne_zero (by simpa only [ap] using ab : a.val*b.val=a.val*(q:ZMod d))
    obtain ⟨pp,qp,lt,lo,_,_⟩:=PrimeGridWindowPopulation.pair_spec eligiblePair
    exact ⟨eligiblePair,a,b,c,e,ap,bq,ce,ne,fun j jp je=>
      (measured_row odd pp qp lt.ne (odd_factor pp lo) (odd_factor qp (lo.trans lt.le)) a b ap bq j).trans (eq j jp je)⟩
  · rintro ⟨eligiblePair,a,b,c,e,ap,bq,ce,ne,eq⟩
    obtain ⟨pp,qp,lt,lo,_,_⟩:=PrimeGridWindowPopulation.pair_spec eligiblePair
    exact ⟨eligiblePair,mem_filter.mpr ⟨mem_univ _,a,b,c,e,ap,by rw [ap,bq],ce,ne,fun j jp je=>
      (measured_row odd pp qp lt.ne (odd_factor pp lo) (odd_factor qp (lo.trans lt.le)) a b ap bq j).symm.trans (eq j jp je)⟩⟩

/-- No distribution of primes among residue classes is assumed. The only
population input here is that the two actual primes belong to [X,2X). -/
private theorem abstract_cap {d H B : ℕ} [Fact d.Prime] (odd : Odd d) (small : d<X) (cover : X≤H*(2*d))
    (R : ZMod d→Finset (ZMod d)) (cap : ∀ n≠0,(R n).card≤B)
    (T : Finset (ℕ×ℕ)) (bounds : ∀ z∈T,z.1.Prime ∧ z.2.Prime ∧ z.1<z.2 ∧ X≤z.1 ∧ z.2<2*X)
    (allowed_at : ∀ z∈T,(z.1:ZMod d)∈R ((z.1:ZMod d)*(z.2:ZMod d))) : T.card≤d*B*H^2 := by
  classical
  let cells := (univ.erase (0:ZMod d)).biUnion fun n=>(R n).image (Prod.mk n)
  have cells_card : cells.card≤d*B := by
    have le := card_biUnion_le_card_mul (univ.erase (0:ZMod d)) (fun n=>(R n).image (Prod.mk n)) B
      (fun n hn=>card_image_le.trans (cap n (ne_of_mem_erase hn)))
    exact le.trans (Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans_eq (by simp [ZMod.card])))
  let code (z : ℕ×ℕ) := (((z.1:ZMod d)*(z.2:ZMod d),(z.1:ZMod d)),(block d z.1,block d z.2))
  have pos := (Fact.out : d.Prime).pos
  have high {p : ℕ} (pl : X≤p) (ph : p<2*X) : block d p<H := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*d)).mpr
    exact (by omega : p-X<X).trans_le cover
  have map (z) (hz : z∈T) : code z∈cells ×ˢ (range H ×ˢ range H) := by
    have allowed := allowed_at z hz
    obtain ⟨pp,qp,lt,lo,hi⟩:=bounds z hz
    have up:=unit Fact.out pp (small.trans_le lo)
    have uq:=unit Fact.out qp (small.trans (lo.trans_lt lt))
    exact mem_product.mpr ⟨mem_biUnion.mpr ⟨_,mem_erase.mpr ⟨mul_ne_zero up uq,mem_univ _⟩,
      mem_image_of_mem _ allowed⟩,mem_product.mpr ⟨mem_range.mpr (high lo (lt.trans hi)),
        mem_range.mpr (high (lo.trans lt.le) hi)⟩⟩
  have inj : Set.InjOn code (T) := by
    intro z hz y hy same
    obtain ⟨pp,qp,lt,lo,_⟩:=bounds z hz
    obtain ⟨pp',qp',lt',lo',_⟩:=bounds y hy
    have re : (z.1:ZMod d)=(y.1:ZMod d):=congrArg (fun w=>w.1.2) same
    have pr : (z.1:ZMod d)*(z.2:ZMod d)=(y.1:ZMod d)*(y.2:ZMod d):=congrArg (fun w=>w.1.1) same
    rw [←re] at pr
    have re' := mul_left_cancel₀ (unit Fact.out pp (small.trans_le lo)) pr
    apply Prod.ext
    · exact recover odd lo lo' (odd_factor pp lo) (odd_factor pp' lo') re (congrArg (fun w=>w.2.1) same)
    · exact recover odd (lo.trans lt.le) (lo'.trans lt'.le) (odd_factor qp (lo.trans lt.le))
        (odd_factor qp' (lo'.trans lt'.le)) re' (congrArg (fun w=>w.2.2) same)
  calc (T).card = ((T).image code).card := (card_image_of_injOn inj).symm
       _ ≤ (cells ×ˢ (range H ×ˢ range H)).card := card_le_card (image_subset_iff.mpr map)
       _ = cells.card*H^2 := by simp [sq]
       _ ≤ _ := Nat.mul_le_mul_right _ cells_card

/-- No distribution of primes among residue classes is assumed. The only
population input here is that the two actual primes belong to [X,2X). -/
theorem population_cap {d H B : ℕ} [Fact d.Prime] (odd : Odd d) (small : d<X) (cover : X≤H*(2*d))
    (R : ZMod d→Finset (ZMod d)) (cap : ∀ n≠0,(R n).card≤B) :
    (hits R).card≤d*B*H^2 := by
  apply abstract_cap odd small cover R cap
  · intro z hz
    obtain ⟨pp,qp,lt,lo,hi,_⟩:=pair_info R z hz
    exact ⟨pp,qp,lt,lo,hi⟩
  · exact fun _ h=>(hits_mem.mp h).2

open private PrimeFactors.PrimeGridWindowPopulation.pair_injective from PrimeFactors.PrimeGridWindowPopulation

/-- Multiplication identifies the sorted prime-pair population with distinct
actual semiprimes. Accordingly the probability bound counts each product once. -/
theorem distinct_products {d : ℕ} (R : ZMod d→Finset (ZMod d)) :
    ((hits R).image (fun z=>z.1*z.2)).card=(hits R).card := by
  apply PrimeFactors.PrimeGridWindowPopulation.pair_injective
  intro z hz; obtain ⟨pp,qp,lt,_,_,_⟩:=pair_info R z hz
  exact ⟨pp,qp,lt⟩

/-- The factor 21,000,000 is the unconditional cost of passing from all
integer pairs to the project’s eligible prime-pair denominator. -/
theorem fraction {d H B k : ℕ} [Fact d.Prime] (odd : Odd d) (small : d<X) (cover : X≤H*(2*d))
    (R : ZMod d→Finset (ZMod d)) (cap : ∀ n≠0,(R n).card≤B)
    (budget : 21000000*(2^k*(d*B*H^2))≤2^2046) : 2^k*(hits R).card<eligible.card := by
  have cmp:=Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^k) (population_cap odd small cover R cap))
  exact Nat.lt_of_mul_lt_mul_left ((cmp.trans budget).trans_lt ChebyshevPrimeSample.eligible_count)

/-- Prime width with 127 bits and a kernel-checked Lucas–Lehmer certificate. -/
def width : ℕ := 2^127-1

theorem width_prime : width.Prime := by
  apply lucas_lehmer_sufficiency 127 (by decide)
  norm_num

open BilinearRelationMenu OddGridBilinearRankBridge

/-- Shapes of isolated rank-two intersections, shared across every product residue. -/
noncomputable def shapes (d : ℕ) [Fact d.Prime] := univ.filter (Exceptional (menu d))

theorem shape_cap {d : ℕ} [Fact d.Prime] : (shapes d).card≤26^4*(26^4-1) := by
  have lim := BilinearRelationMenu.count (menu d) (shapes d) (fun _ hz=>(mem_filter.mp hz).2)
  have size := BilinearRelationMenu.menu_size (R:=25) (menu d) menu_data
  have bound : (menu d).card≤26^4 := by simpa using size
  exact (lim.trans (Nat.mul_le_mul_left 2 (Nat.choose_le_choose 2 bound))).trans_eq (by rw [Nat.choose_two_right]; decide +kernel)

theorem shape_readout {d : ℕ} [Fact d.Prime] (large : 1250<d) {z : ℕ×ℕ} (hit : z∈hits (@ambiguous d _)) :
    ∃ s∈shapes d, (z.2:ZMod d)=(z.1:ZMod d)*(s.1*s.2) := by
  have h := (hits_mem.mp hit).2
  obtain ⟨_,a,b,c,e,first,ab,ce,diff,same⟩:=mem_filter.mp h
  have prod := ab.trans ce.symm
  have ex := OddGridFirstThirdExceptions.exceptional large a b c e prod diff same
  refine ⟨shape a.val c.val e.val,mem_filter.mpr ⟨mem_univ _,ex⟩,?_⟩
  rw [←first] at ce ⊢
  dsimp only [shape,Prod.fst,Prod.snd]
  field_simp [a.ne_zero]
  linear_combination -a.val*ce

/-- With the true first prime fixed in a counting argument, a list of M ratios
allows at most M·H choices of the second prime. -/
private theorem partner_cap {d H : ℕ} (odd : Odd d) (cover : X≤H*(2*d))
    (T : Finset (ℕ×ℕ)) (P : Finset ℕ) (S : Finset (ZMod d×ZMod d))
    (spec : ∀z∈T,z.1∈P ∧ X≤z.2 ∧ z.2<2*X ∧ Odd z.2)
    (readout : ∀z∈T,∃s∈S,(z.2:ZMod d)=(z.1:ZMod d)*(s.1*s.2)) : T.card≤P.card*(S.card*H) := by
  classical
  let allowed (p : ℕ) := S.image (fun z=>(p:ZMod d)*(z.1*z.2))
  let row (p : ℕ) := ((allowed p) ×ˢ range H).image (Prod.mk p)
  let code (z : ℕ×ℕ) := (z.1,((z.2:ZMod d),block d z.2))
  have pos : 0<d := by obtain ⟨i,hi⟩:=odd;omega
  have map (z) (hz : z∈T) : code z∈P.biUnion row := by
    obtain ⟨p,lo,hi,_⟩:=spec z hz
    obtain ⟨s,hs,eq⟩:=readout z hz
    have cap : block d z.2<H := (Nat.div_lt_iff_lt_mul (by omega : 0<2*d)).mpr ((by omega : z.2-X<X).trans_le cover)
    exact mem_biUnion.mpr ⟨_,p,mem_image_of_mem _ (mem_product.mpr ⟨mem_image.mpr ⟨_,hs,eq.symm⟩,mem_range.mpr cap⟩)⟩
  have inj : Set.InjOn code T := by
    intro z hz y hy same
    obtain ⟨_,lo,_,po⟩:=spec z hz; obtain ⟨_,lo',_,qo⟩:=spec y hy
    exact Prod.ext (congrArg (fun w : ℕ×(ZMod d×ℕ)=>w.1) same) (recover odd lo lo' po qo (congrArg (fun w=>w.2.1) same)
      (congrArg (fun w=>w.2.2) same))
  calc T.card = (T.image code).card := (card_image_of_injOn inj).symm
       _ ≤ (P.biUnion row).card := card_le_card (image_subset_iff.mpr map)
       _ ≤ _ := card_biUnion_le_card_mul _ _ _ (by
         intro p _; apply card_image_le.trans
         rw [card_product,card_range]; exact Nat.mul_le_mul_right _ card_image_le)

open private PrimeFactors.MixedPrefixSample.mem_primes from PrimeFactors.MixedPrefixSample

/-- Conditional counting fixes one true factor only for enumerating the
population. The factor and the shape do not need to be observable. -/
theorem shape_fraction {d H k : ℕ} [Fact d.Prime] (large : 1250<d) (cover : X≤H*(2*d))
    (budget : 41056*(2^k*((26^4*(26^4-1))*H))≤X) :
    2^k*(hits (@ambiguous d _)).card<eligible.card := by
  have odd := (Fact.out : d.Prime).odd_of_ne_two (by omega)
  have cap := partner_cap odd cover (hits (@ambiguous d _)) primes (shapes d) (by
    intro z hz; obtain ⟨pp,qp,lt,lo,hi,_⟩:=pair_info _ z hz
    exact ⟨PrimeFactors.MixedPrefixSample.mem_primes.mpr ⟨⟨lo,lt.trans hi⟩,pp⟩,lo.trans lt.le,hi,odd_factor qp (lo.trans lt.le)⟩)
    (fun _ h=>shape_readout large h)
  have lim:=cap.trans (Nat.mul_le_mul_left primes.card (Nat.mul_le_mul_right H shape_cap))
  have step:=Nat.mul_le_mul_right primes.card budget
  have raised := Nat.mul_le_mul_left 41056 (Nat.mul_le_mul_left (2^k) lim)
  have paid : 41056*(2^k*(hits (@ambiguous d _)).card)≤X*primes.card := by
    apply raised.trans; convert step using 1; ring
  exact Nat.lt_of_mul_lt_mul_left (paid.trans_lt SquareRootPhasePopulation.marginal)

instance : Fact width.Prime := ⟨width_prime⟩

/-- The project already certifies this 511-bit Proth prime. -/
local instance : Fact SumResiduePrimePairs.modulus.Prime := ⟨SumResiduePrimePairs.modulus_prime⟩

theorem at_127 : 2^75*(hits (@ambiguous width _)).card<eligible.card := by
  apply shape_fraction (H:=(X+2*width-1)/(2*width)) <;> decide +kernel

theorem at_511 : 2^458*(hits (@ambiguous SumResiduePrimePairs.modulus _)).card<eligible.card := by
  apply shape_fraction (H:=(X+2*SumResiduePrimePairs.modulus-1)/(2*SumResiduePrimePairs.modulus)) <;> decide +kernel

private theorem counted {d H k : ℕ} [Fact d.Prime] (large : 1250<d) (small : d<X) (cover : X≤H*(2*d))
    (budget : 21000000*(2^k*(d*(2*26^4*(26^4-1))*H^2))≤2^2046) :
    2^k*(hits (@ambiguous d _)).card<eligible.card :=
  fraction ((Fact.out : d.Prime).odd_of_ne_two (by omega)) small cover (@ambiguous d _) (fun _ h=>OddGridFirstThirdExceptions.count large h) budget

/-- With only the general per-product list-size ceiling, both concrete
widths still give a strict unconditional population bound. -/
theorem from_counts : 2^66*(hits (@ambiguous width _)).card<eligible.card ∧
    2^449*(hits (@ambiguous SumResiduePrimePairs.modulus _)).card<eligible.card := by
  constructor
  · exact counted (H:=(X+2*width-1)/(2*width)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact counted (H:=(X+2*SumResiduePrimePairs.modulus-1)/(2*SumResiduePrimePairs.modulus))
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The direct shared scan must reach at least floor(N/3). On every
eligible full-width product this exceeds 2^2045 positions. -/
theorem scan_floor {d p q : ℕ} (dp : 0<d) (ep : (p,q)∈eligible) :
    2^2045 < ((d+2)/3)*(p*q)/d := by
  let J := (d+2)/3
  have cap : d≤3*J := by dsimp [J];omega
  have cover : (p*q/3)*d≤J*(p*q) := calc
    _ ≤ (p*q/3)*(3*J) := Nat.mul_le_mul_left _ cap
    _ = J*((p*q/3)*3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
  obtain ⟨_,_,_,_,_,size⟩:=PrimeGridWindowPopulation.pair_spec ep
  have room : 3*(2^2045+1)≤2*X^2 := by decide +kernel
  exact lt_of_lt_of_le (by have := room.trans size;omega : 2^2045<p*q/3) ((Nat.le_div_iff_mul_le dp).mpr cover)

end PrimeFactors.OddGridFirstThirdPopulation
