import PrimeFactors.PairedGridWordMultiplicity
import PrimeFactors.OddGridFirstThirdExceptions
import PrimeFactors.OddThirdWordCells

/-! A code determining the initial word for every unit row with one fixed
product must have logarithmic length even if the code is adaptive. -/
namespace PrimeFactors.FirstThirdTranscriptCapacity

open Finset OddThirdWordCells NormalizedRowExceptionBudget PairedGridWordMultiplicity
open scoped Classical

/-- The uniform upper bound for raw endings with any inequivalent rival. -/
def slack : ℕ := 2*26^4*(26^4-1)

/-- Any finite transcript alphabet which distinguishes all different initial
words must contain at least one entry per four nonambiguous raw endings. -/
theorem alphabet {d : ℕ} [Fact d.Prime] (large : 1250<d) (n : U d) {T : Type*} [Fintype T]
    (encode : U d → T)
    (determines : ∀ a c, encode a=encode c → ∀j : ℕ, 0<j → j≤(d+2)/3 → row n a j=row n c j) :
    d-1≤slack+4*Fintype.card T := by
  classical
  let B:=ambiguous n.val
  let G:=(univ : Finset (U d)).filter fun x=>x.val∉B
  let A:=(univ : Finset (U d)).filter fun x=>x.val∈B
  have units : Fintype.card (U d)=d-1 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : d.Prime)]
  have split : A.card+G.card=d-1:=by
    rw [←units,←card_univ]
    exact filter_card_add_filter_neg_card_eq_card ..
  have bad : A.card≤slack := by
    apply le_trans _ (OddGridFirstThirdExceptions.count large n.ne_zero)
    exact card_le_card_of_injOn Units.val (fun _ hx=>(mem_filter.mp hx).2) (fun _ _ _ _ eq=>Units.ext eq)
  have bound (z : T) : (G.filter fun x=>encode x=z).card≤4 := by
    let F:=G.filter fun x=>encode x=z
    change F.card≤4
    rcases F.eq_empty_or_nonempty with emp|⟨a,ha⟩
    · simp [emp]
    obtain ⟨ag,az⟩:=mem_filter.mp ha
    let b:=n/a
    have prod (c : U d) : c.val*(n/c).val=n.val := by rw [←Units.val_mul,mul_div_cancel]
    apply le_trans _ (choices_card a.val b.val)
    apply card_le_card_of_injOn Units.val _ (fun _ _ _ _ eq=>Units.ext eq)
    intro c hc
    obtain ⟨_,cz⟩:=mem_filter.mp hc
    apply of_same_third a b c (n/c)
    · rw [show a.val*b.val=n.val from prod a]; exact (mem_filter.mp ag).2
    · exact (prod c).trans (prod a).symm
    · exact determines a c (az.trans cz.symm)
  have good : G.card≤4*Fintype.card T := by
    calc G.card = ∑ z : T,(G.filter fun x=>encode x=z).card := card_eq_sum_card_fiberwise (fun _ _=>mem_univ _)
         _ ≤ ∑ _z : T,4 := sum_le_sum (fun z _=>bound z)
         _ = _ := by simp [Nat.mul_comm]
  omega

/-- A fixed maximum of k binary answers has at most 2^k transcripts. For a
deterministic adaptive scheme, a shorter completed answer is padded to k bits. -/
theorem bits {d k : ℕ} [Fact d.Prime] (large : 1250<d) (n : U d) (encode : U d→Fin k→Bool)
    (determines : ∀ a c, encode a=encode c → ∀j : ℕ, 0<j → j≤(d+2)/3 → row n a j=row n c j) :
    d-1≤slack+4*2^k := by
  simpa using alphabet large n encode determines

/-- A stated hypothetical bit budget is too small as soon as its available
transcripts fail the preceding count. -/
theorem excludes {d k u : ℕ} [Fact d.Prime] (large : 1250<d) (n : U d) (encode : U d→Fin k→Bool)
    (determines : ∀ a c, encode a=encode c → ∀j : ℕ, 0<j → j≤(d+2)/3 → row n a j=row n c j)
    (short : slack+4*2^u < d-1) : u<k := by
  by_contra! h
  have cap : 2^k≤2^u:=Nat.pow_le_pow_right (by decide) h
  have :=bits large n encode determines
  omega

open private skew twice from PrimeFactors.OddGridProfileMultiplicity

/-- The nonflat words consume four endings each. The two possible flat words
consume at least two each, sharpening the uniform full-word upper bound. -/
theorem word_capacity {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 2<d) (n : U d) :
    4*((univ : Finset (U d)).image (row n)).card≤(d-1)+4 := by
  classical
  let W:=(univ : Finset (U d)).image (row n)
  let flat₀ : ℕ→OddPrefixShiftKernel.Bit := fun _=>0
  let flat₁ : ℕ→OddPrefixShiftKernel.Bit := fun j=>if (j:ZMod d)=0 then 0 else 1
  let Z:=W∩{flat₀,flat₁}
  let B:=W\Z
  let fiber (f : ℕ→OddPrefixShiftKernel.Bit):=(univ : Finset (U d)).filter fun a=>row n a=f
  have sub (a : U d) : OddGridProfileMultiplicity.candidates a (n/a) ⊆ fiber (row n a) := by
    intro x hx
    have eq:=(mem_filter.mp hx).2
    rw [mul_div_cancel] at eq
    exact mem_filter.mpr ⟨mem_univ _,funext fun j=>congrFun eq.symm (j:ZMod d)⟩
  have mass (f) (hf : f∈W) : 2≤(fiber f).card ∧ (f∉Z → 4≤(fiber f).card) := by
    obtain ⟨a,_,rfl⟩:=mem_image.mp hf
    let b:=n/a
    have one:(OddGridProfileMultiplicity.candidates a b).card≤(fiber (row n a)).card:=card_le_card (sub a)
    have inW : row n a∈W:=mem_image_of_mem _ (mem_univ _)
    have two : 2^d.primeFactors.card=2 := by simp [(Fact.out : d.Prime).primeFactors]
    by_cases diag : b=a
    · have h:=(OddGridProfileMultiplicity.flat_counts (by omega : 1<d) od a).1
      rw [diag,h,two] at one
      refine ⟨one,fun out=>False.elim (out (mem_inter.mpr ⟨inW,?_⟩))⟩
      have eq : row n a=flat₀ := funext (fun j=>by change OddPrefixShiftKernel.column a j+OddPrefixShiftKernel.column b j=0; rw [diag,twice])
      simp [eq]
    by_cases anti : b= -a
    · have h:=(OddGridProfileMultiplicity.flat_counts (by omega : 1<d) od a).2
      rw [anti,h,two] at one
      refine ⟨one,fun out=>False.elim (out (mem_inter.mpr ⟨inW,?_⟩))⟩
      have eq : row n a=flat₁ := funext (fun j=>by change OddPrefixShiftKernel.column a j+OddPrefixShiftKernel.column b j=_; rw [anti]; exact skew od a j)
      simp [eq]
    · have eq:=(OddGridProfileMultiplicity.ordinary_count (by omega : 1<d) od a b (Ne.symm diag) (fun h=>anti (by rw [h,neg_neg])))
      rw [eq] at one; exact ⟨by omega,fun _=>one⟩
  have sums (s : Finset (ℕ→OddPrefixShiftKernel.Bit)) (c : ℕ) (h : ∀f∈s,c≤(fiber f).card) : s.card*c≤∑f∈s,(fiber f).card := by
    simpa using sum_le_sum (s:=s) h
  have bz:=sums Z 2 (fun f hf=>(mass f (mem_inter.mp hf).1).1)
  have bb:=sums B 4 (fun f hf=>(mass f (mem_sdiff.mp hf).1).2 (mem_sdiff.mp hf).2)
  have zsub : Z⊆W:=inter_subset_left
  have sum : (∑f∈B,(fiber f).card)+(∑f∈Z,(fiber f).card)=d-1 := by
    rw [sum_sdiff zsub]
    have eq:=card_eq_sum_card_image (row n) (univ : Finset (U d))
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : d.Prime)] at eq
    exact eq.symm
  have split:=card_sdiff_add_card_eq_card zsub
  have twoZ : Z.card≤2 := (card_le_card inter_subset_right).trans (card_insert_le .. |>.trans (by simp))
  change B.card+Z.card=W.card at split
  change 4*W.card≤_
  omega

/-- A numbering of all *complete* words supplies an arbitrary binary code.
Its bits may be nonlinear functions of the entire word. -/
theorem storage {d k : ℕ} [Fact d.Prime] (od : Odd d) (wide : 2<d) (n : U d)
    (room : (d-1)+4<4*(2^k+1)) : ∃encode : U d→Fin k→Bool, ∀a c,encode a=encode c → row n a=row n c := by
  classical
  let W:=(univ : Finset (U d)).image (row n)
  have cap:=word_capacity od wide n
  change 4*W.card≤_ at cap
  have le : Fintype.card W≤Fintype.card (Fin k→Bool) := by simp; omega
  obtain ⟨embed⟩:=Function.Embedding.nonempty_of_card_le le
  let w (a : U d) : W:=⟨row n a,mem_image_of_mem _ (mem_univ _)⟩
  exact ⟨fun a=>embed (w a),fun _ _ h=>congrArg Subtype.val (embed.injective h)⟩

/-- When the two cardinal estimates meet a binary boundary, they establish
the exact minimum length for arbitrary encodings of the initial word. -/
theorem exact_length {d k r : ℕ} [Fact d.Prime] (large : 1250<d) (n : U d)
    (lower : slack+4*2^r<d-1) (upper : (d-1)+4<4*(2^(r+1)+1)) :
    (∃encode : U d→Fin k→Bool, ∀a c,encode a=encode c → ∀j : ℕ, 0<j → j≤(d+2)/3 → row n a j=row n c j) ↔ r+1≤k := by
  constructor
  · rintro ⟨encode,h⟩
    exact excludes large n encode h lower
  · intro length
    have pow : 2^(r+1)≤2^k:=Nat.pow_le_pow_right (by decide) length
    have odd:=(Fact.out : d.Prime).odd_of_ne_two (by omega)
    obtain ⟨encode,h⟩:=storage (k:=k) odd (by omega : 2<d) n (by omega)
    exact ⟨encode,fun a c eq j _ _=>congrFun (h a c eq) j⟩

theorem concrete_limits : slack+4*2^124 < (2^127-1)-1 ∧
    slack+4*2^508 < (1813*2^500+1)-1 ∧ slack+4*2^518 < (2^521-1)-1 := by decide +kernel

theorem concrete_storage : ((2^127-1)-1)+4<4*(2^125+1) ∧
    ((1813*2^500+1)-1)+4<4*(2^509+1) ∧ ((2^521-1)-1)+4<4*(2^519+1) := by decide +kernel

end PrimeFactors.FirstThirdTranscriptCapacity
