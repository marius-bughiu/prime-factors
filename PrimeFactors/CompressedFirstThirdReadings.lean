import PrimeFactors.FiniteObservationSchedules
import PrimeFactors.OddThirdWordCells
import PrimeFactors.OddGridAbsoluteSineMean
import PrimeFactors.OddGridDegreeThirteen

/-! A short sequence of supplied observations from the first third determines
the entire first-third word of any candidate with a prescribed unit product.
The indices for each round depend only on previous answers. -/
namespace PrimeFactors.CompressedFirstThirdReadings

open Finset OddPrefixShiftKernel OddGridHarmonics FiniteObservationSchedules OddThirdWordCells
open scoped Classical

variable {d : ℕ} [Fact d.Prime]

noncomputable def third (d : ℕ) := Icc 1 ((d+2)/3)

abbrev Regular (R : ℕ) (n a c : U d) := NoRelation R a.val (n/a).val c.val (n/c).val

noncomputable def kept (C : Finset (U d)) (n : U d) (S : Finset ℕ) (answers : ℕ→Bit) :=
  C.filter (fun a=>∀j∈S,row n a j=answers j)

/-- The caller supplies exactly one bit for each requested site. -/
noncomputable def extend (S : Finset ℕ) (f : S→Bit) (j : ℕ) : Bit :=
  if h : j∈S then f ⟨j,h⟩ else 0

omit [Fact d.Prime] in
private theorem closed_kept (C : Finset (U d)) (n : U d) (S : Finset ℕ) (f : ℕ→Bit)
    (closed : ∀a∈C,∀x,row n a=row n x → x∈C) :
    ∀a∈kept C n S f,∀x,row n a=row n x → x∈kept C n S f := by
  intro a ha x same
  obtain ⟨inc,passes⟩:=mem_filter.mp ha
  exact mem_filter.mpr ⟨closed a inc x same,fun j hj=>(congrFun same j).symm.trans (passes j hj)⟩

private theorem cell_cap {C : Finset (U d)} {n : U d} {S : Finset ℕ} {R : ℕ}
    (small : R<d) (od : Odd R) (f : ℕ→Bit)
    (separate : ∀a∈C,∀c∈C,Agree (row n) S a c → ¬Regular R n a c) :
    (kept C n S f).card≤(R+1)^4 := by
  classical
  let K := kept C n S f
  by_cases empty : K.Nonempty
  · obtain ⟨a,ha⟩:=empty
    obtain ⟨inc,passes⟩:=mem_filter.mp ha
    have ex : K.image Units.val ⊆ OddGridHarmonicExceptions.exceptional R a.val (n/a).val := by
      intro x hx
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hx
      obtain ⟨old,yes⟩:=mem_filter.mp hc
      have no := separate a inc c old (fun j hj=>(passes j hj).trans (yes j hj).symm)
      apply mem_filter.mpr; refine ⟨mem_univ _,c.ne_zero,?_⟩
      have prod : a.val*(n/a).val=n.val := by rw [←Units.val_mul]; congr 1; simp
      rw [prod,←Units.val_div_eq_div_val]; exact no
    exact (le_of_eq (card_image_of_injective K (fun _ _ h=>Units.ext h)).symm).trans
      ((card_le_card ex).trans (normalized_exceptions small od _ _ a.ne_zero (n/a).ne_zero))
  · change K.card≤_; rw [not_nonempty_iff_eq_empty.mp empty,card_empty]; exact Nat.zero_le _

omit [Fact d.Prime] in
private theorem round {C : Finset (U d)} (n : U d) {R m den keep block : ℕ}
    (wide : 50<d) (bits : (C.image (row n)).card<2^m) (mp : 0<m) (dp : 0<den) (bp : 0<block)
    (decay : 2*keep^block≤den^block)
    (rate : ∀a c : U d,Regular R n a c → den*((third d).filter (fun j=>row n a j=row n c j)).card≤keep*((third d).card)) :
    ∃ S : Finset ℕ,S⊆third d ∧ S.card≤2*block*m ∧ ∀a∈C,∀c∈C,Agree (row n) S a c → ¬Regular R n a c := by
  let W := C.image (row n)
  let bad (x y : ℕ→Bit) := den*((third d).filter (fun j=>x j=y j)).card≤keep*((third d).card)
  have ap : 0<(third d).card := by simp only [third,Nat.card_Icc,Nat.add_sub_cancel]; omega
  obtain ⟨S,sub,size,ok⟩ := sample W (third d) id bad bits ap mp dp bp decay (fun _ _ _ _ h=>h)
  refine ⟨S,sub,size,?_⟩
  intro a ha c hc same reg
  exact ok (row n a) (mem_image_of_mem _ ha) (row n c) (mem_image_of_mem _ hc) same (rate a c reg)

omit [Fact d.Prime] in
private theorem site_total (n a c : U d) :
    ((third d).filter (fun j=>row n a j=row n c j)).card +
      (OddGridDegreeTwentyFive.sites a (n/a) c (n/c) ((d+2)/3)).card=(third d).card :=
  filter_card_add_filter_neg_card_eq_card ..

private theorem rate13 (od : Odd d) (wide : 50<d) (n a c : U d) (reg : Regular 13 n a c) :
    1000*((third d).filter (fun j=>row n a j=row n c j)).card≤981*(third d).card := by
  have found := OddGridDegreeThirteen.prefix_count (J:=(d+2)/3) od wide a (n/a) c (n/c) reg (by omega)
  have total := site_total n a c
  have card : (third d).card=(d+2)/3 := by simp [third,Nat.card_Icc]
  omega

private theorem rate25 (od : Odd d) (wide : 50<d) (n a c : U d) (reg : Regular 25 n a c) :
    400*((third d).filter (fun j=>row n a j=row n c j)).card≤369*(third d).card := by
  have found := OddGridAbsoluteSineMean.prefix_count (J:=(d+2)/3) od wide a (n/a) c (n/c) reg (by omega)
  have total := site_total n a c
  have card : (third d).card=(d+2)/3 := by simp [third,Nat.card_Icc]
  omega

private theorem initial_size {m : ℕ} (wide : 50<d) (bits : d≤2^m) (n : U d) :
    (univ.image (row n)).card<2^m ∧ 0<m := by
  have units : Fintype.card (U d)=d-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : d.Prime)]
  refine ⟨card_image_le.trans_lt (by rw [card_univ,units]; omega),?_⟩
  cases m with
  | zero => simp at bits; omega
  | succ m => omega

private theorem initial {m : ℕ} (od : Odd d) (wide : 50<d) (bits : d≤2^m) (n : U d) :
    ∃ S : Finset ℕ,S⊆third d ∧ S.card≤18*m ∧
      ∀a∈(univ : Finset (U d)),∀c∈(univ : Finset (U d)),Agree (row n) S a c → ¬Regular 25 n a c := by
  obtain ⟨size,mp⟩:=initial_size wide bits n
  apply round n (R:=25) (keep:=369) (den:=400) (block:=9) wide size mp
    (by decide) (by decide) (by decide +kernel) (rate25 od wide n)

private theorem finish (od : Odd d) (wide : 50<d) (n : U d) (C : Finset (U d)) (S : Finset ℕ)
    (closed : ∀a∈C,∀x,row n a=row n x → x∈C)
    (good : ∀a∈C,∀c∈C,Agree (row n) S a c → ¬Regular 13 n a c) (f : ℕ→Bit) :
    ∃ V : Finset ℕ,V⊆third d ∧ V.card≤9605 ∧
      ∀a∈kept C n S f,∀c∈kept C n S f,Agree (row n) V a c → Agree (row n) (third d) a c := by
  classical
  let B:=kept C n S f
  have rawB : B.card≤14^4 := cell_cap (by omega) (by decide : Odd 13) f good
  have wordB := words od (by omega) n B (closed_kept C n S f closed)
  obtain ⟨V,legalV,sizeV,decodes⟩:=complete (B.image (row n)) (third d) id
  refine ⟨V,legalV,by omega,?_⟩
  intro a ha c hc same
  exact decodes _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hc) same

/-- One product-dependent shared first list distinguishes all nonresonant
pairs through degree thirteen. After seeing that list, an additional fixed
list determines the first-third word of any candidate still agreeing. -/
theorem shared {m : ℕ} (od : Odd d) (wide : 50<d) (bits : d≤2^m) (n : U d) :
    ∃ S : Finset ℕ,S⊆third d ∧ S.card≤74*m ∧
      (∀a c,Agree (row n) S a c → ¬Regular 13 n a c) ∧ ∀f : S→Bit,
    ∃ V : Finset ℕ,V⊆third d ∧ V.card≤9605 ∧
      ∀a∈kept univ n S (extend S f),∀c∈kept univ n S (extend S f),Agree (row n) V a c → Agree (row n) (third d) a c := by
  obtain ⟨size,mp⟩:=initial_size wide bits n
  obtain ⟨S,legal,sizeS,good⟩ := round n (R:=13) (keep:=981) (den:=1000) (block:=37) wide size mp
    (by decide) (by decide) (by decide +kernel) (rate13 od wide n)
  exact ⟨S,legal,sizeS,fun a c=>good a (mem_univ _) c (mem_univ _),
    fun f=>finish od wide n univ S (fun _ _ _ _=>mem_univ _) good (extend S f)⟩

/-- Once a sample has removed all degree-25 nonresonant rivals, two further
rounds suffice within its observed cell. -/
theorem after25 (od : Odd d) (wide : 50<d) (n : U d) (P : Finset (U d)) (S : Finset ℕ)
    (closedP : ∀a∈P,∀x,row n a=row n x → x∈P)
    (goodS : ∀a∈P,∀c∈P,Agree (row n) S a c → ¬Regular 25 n a c) (f : S→Bit) :
    ∃ T : Finset ℕ,T⊆third d ∧ T.card≤1258 ∧ ∀g : T→Bit,
    ∃ V : Finset ℕ,V⊆third d ∧ V.card≤9605 ∧
      let C:=kept (kept P n S (extend S f)) n T (extend T g)
      ∀a∈C,∀c∈C,Agree (row n) V a c → Agree (row n) (third d) a c := by
  classical
  let C:=kept P n S (extend S f)
  have rawC : C.card≤26^4 := cell_cap (by omega) (by decide : Odd 25) (extend S f) goodS
  have closedC := closed_kept P n S (extend S f) closedP
  have wordC := words od (by omega) n C closedC
  have num : (C.image (row n)).card<2^17 := by omega
  obtain ⟨T,legalT,sizeT,goodT⟩ := round n (R:=13) (keep:=981) (den:=1000) (block:=37) wide num
    (by decide) (by decide) (by decide) (by decide +kernel) (rate13 od wide n)
  refine ⟨T,legalT,sizeT,?_⟩; intro g
  exact finish od wide n C T closedC goodT (extend T g)

/-- The first list is shared across every first ending at the known product.
Each subsequent list is fixed given the preceding answer strings. Agreement
on the final round leaves one full first-third word, even if several endings
or several complete half-grid words can produce that prefix. -/
theorem compressed {m : ℕ} (od : Odd d) (wide : 50<d) (bits : d≤2^m) (n : U d) :
    ∃ S : Finset ℕ,S⊆third d ∧ S.card≤18*m ∧ ∀f : S→Bit,
    ∃ T : Finset ℕ,T⊆third d ∧ T.card≤1258 ∧ ∀g : T→Bit,
    ∃ V : Finset ℕ,V⊆third d ∧ V.card≤9605 ∧
      let C:=kept (kept univ n S (extend S f)) n T (extend T g)
      ∀a∈C,∀c∈C,Agree (row n) V a c → Agree (row n) (third d) a c := by
  classical
  obtain ⟨S,legal,sizeS,goodS⟩:=initial od wide bits n
  refine ⟨S,legal,sizeS,?_⟩; intro f
  exact after25 od wide n univ S (fun _ _ _ _=>mem_univ _) goodS f

open private from_reading from PrimeFactors.OddGridFactorClasses

/-- The measured Jacobi parity, corrected with two public floors, is the
candidate word used throughout the schedule. The correction needs only the
known product modulo twice the width. -/
theorem actual_row {p q : ℕ} (od : Odd d) (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (pu : p.Coprime d) (qu : q.Coprime d) (j : ℕ) :
    let a:=ZMod.unitOfCoprime p pu
    let b:=ZMod.unitOfCoprime q qu
    row (a*b) a j=(JacobiEighthParity.characterSum (p*q) (j*(p*q)/d):Bit)-
      (j*((p*q)%(d*2))/d:ℕ)-(j/d:ℕ) := by
  dsimp only; rw [row,mul_div_cancel_left]; exact from_reading od pp qp ne po qo pu qu j

theorem numerical_budgets : 18*127+1258+9605=13149 ∧ 18*511+1258+9605=20061 := by decide

end PrimeFactors.CompressedFirstThirdReadings
