import PrimeFactors.PublicWheelLookupCosts
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card

/-! Rolling 64-bit masks on the stride-72 Fermat streams. Position i in a
stream represents the sum s+144*i. No product-size wheel is stored. -/
namespace PrimeFactors.PackedFermatStreams
open Finset LocalSumMenu
open scoped Classical

private noncomputable def pack (f : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k+1 => pack f k ||| (if f k then 2^k else 0)

private theorem bit_pack (f : ℕ → Prop) (k i : ℕ) :
    (pack f k).testBit i = true ↔ i < k ∧ f i := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    rw [pack,Nat.testBit_or,Bool.or_eq_true,ih]
    by_cases h : k = i
    · subst k
      by_cases good : f i <;> simp [good]
    · have eq : i < k+1 ↔ i < k := by omega
      by_cases good : f k <;> simp [good,Nat.testBit_two_pow,h,eq]

/-- One table entry for every phase of each prime. -/
noncomputable def mask (n m s : ℕ) : ℕ :=
  pack (fun i => AdmissibleSum (n:ZMod m) ((s+144*i:ℕ):ZMod m)) 64

theorem bit_mask (n m s i : ℕ) :
    (mask n m s).testBit i = true ↔
      i < 64 ∧ AdmissibleSum (n:ZMod m) ((s+144*i:ℕ):ZMod m) := bit_pack _ _ _

theorem word_size (n m s : ℕ) : mask n m s < 2^64 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr (fun h => (not_lt_of_ge hi) ((bit_mask ..).mp h).1)

theorem phase (n m s : ℕ) : mask n m (s%m) = mask n m s := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit_mask,bit_mask]
  simp only [Nat.cast_add,ZMod.natCast_mod]

/-- After seeding a single 64-position word, shift right and append only
one incoming bit for the next phase. -/
theorem roll (n m s : ℕ) : mask n m (s+144) =
    (mask n m s >>> 1) |||
      (if AdmissibleSum (n:ZMod m) ((s+144*64:ℕ):ZMod m) then 2^63 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [bit_mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,bit_mask]
  rw [show s+144+144*i = s+144*(1+i) by omega]
  by_cases e : 63 = i
  · subst i
    split <;> simp_all only [Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit] <;> norm_num
  · have eq : i < 64 ↔ 1+i < 64 := by omega
    split <;> simp only [Nat.testBit_two_pow,decide_eq_true_eq,Nat.zero_testBit,e,eq,Bool.false_eq_true,or_false]

/-- Each odd-prime entry can be built by testing a square discriminant. -/
theorem local_square {m : ℕ} (hm : m.Prime) (odd : m ≠ 2) (n s i : ℕ) :
    (mask n m s).testBit i = true ↔ i < 64 ∧
      IsSquare (((s+144*i:ℕ):ZMod m)^2 - 4*n) := by
  letI : Fact m.Prime := ⟨hm⟩
  rw [bit_mask,admissibleSum_iff_isSquare odd]

noncomputable def primes : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]

noncomputable def p (i : Fin 23) := primes[i.val]'(by exact i.isLt)
noncomputable def period (j : Fin 24) := (primes.take j.val).prod
noncomputable def cap (j : Fin 24) := ((primes.take j.val).map (fun r => (r+1)/2)).prod
noncomputable def step (s b : ℕ) := s+144*(64*b)
noncomputable def word (n s b : ℕ) (j : Fin 24) := mask n (period j) (step s b)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem sizes : primes.sum=1055 ∧ 8*primes.sum=8440 ∧ period 23=384261327324253070792183691221959345 ∧
    cap 23=115936472407958636868403200000 := by decide +kernel

private theorem rule (i : Fin 23) :
    period i.succ=period i.castSucc*p i ∧ cap i.succ=cap i.castSucc*((p i+1)/2) ∧
    (period i.castSucc).Coprime (p i) ∧ (p i).Prime ∧ p i≠2 ∧ p i ∣ period 23 := by
  revert i
  decide +kernel

private theorem stride (j : Fin 24) : Nat.Coprime 144 (period j) ∧ 0 < period j := by
  revert j
  decide +kernel

/-- Each row starts full, regardless of n, the stream origin or the block number. -/
theorem first (n s b : ℕ) : word n s b 0 = 2^64-1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [word,bit_mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact and_iff_left ⟨0,0,Subsingleton.elim (α:=ZMod 1) ..,Subsingleton.elim (α:=ZMod 1) ..⟩

/-- AND the previous result with the phase entry of the next small prime. -/
theorem advance (n s b : ℕ) (i : Fin 23) :
    word n s b i.succ =
      word n s b i.castSucc &&& mask n (p i) (step s b % p i) := by
  rw [phase]
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [word,word,Nat.testBit_and,Bool.and_eq_true,bit_mask,bit_mask,bit_mask,(rule i).1,
    PublicWheelLookupCosts.extend_prefix (rule i).2.2.1]
  tauto

/-- No genuine sum is removed at any stage. -/
theorem keep {n s b i a c : ℕ} (hit : a*c=n) (sum : a+c=s+144*(64*b+i))
    (small : i<64) (j : Fin 24) : (word n s b j).testBit i = true := by
  rw [word,bit_mask,step,show s+144*(64*b)+144*i=a+c by omega]
  exact ⟨small,admissibleSum_of_factor_pair _ hit⟩

private theorem count_cap {n : ℕ} (cop : n.Coprime (period 23)) (j : Fin 24) :
    count n (period j) ≤ cap j := by
  induction j using Fin.induction with
  | zero =>
    change Nat.card {s : ZMod 1 // AdmissibleSum (n:ZMod 1) s} ≤ 1
    letI : Nonempty {s : ZMod 1 // AdmissibleSum (n:ZMod 1) s} :=
      ⟨⟨1+n,1,n,one_mul _,rfl⟩⟩
    exact Nat.card_unique.le
  | succ i prev =>
    obtain ⟨a,b,c,prime,odd,dv⟩ := rule i
    rw [a,b]
    have eq : count n (period i.castSucc*p i)=count n (period i.castSucc)*count n (p i) :=
      card_admissibleSum_crt c n
    rw [eq]
    exact Nat.mul_le_mul prev (IntervalWheelResidues.prime_classes prime odd
      (prime.coprime_iff_not_dvd.mp (cop.of_dvd_right dv).symm))

/-- Bit positions giving the exact square tests if this were the last filter. -/
noncomputable def hits (n s B : ℕ) (j : Fin 24) :=
  (range (64*B)).filter fun i => AdmissibleSum (n:ZMod (period j)) ((s+144*i:ℕ):ZMod (period j))

theorem mem_hits {n s B b i : ℕ} (small : i<64) (j : Fin 24) :
    64*b+i ∈ hits n s B j ↔ b<B ∧ (word n s b j).testBit i = true := by
  rw [word,bit_mask,step,show s+144*(64*b)+144*i = s+144*(64*b+i) by omega,
    hits,mem_filter,mem_range]
  rw [show 64*b+i<64*B ↔ b<B by omega]
  simp [small]

/-- Count a lookup precisely on blocks with a nonzero incoming word. -/
noncomputable def live (n s B : ℕ) (j : Fin 24) :=
  (range B).filter fun b => word n s b j ≠ 0

noncomputable def lookups (n s B : ℕ) :=
  ∑ i : Fin 23, (live n s B i.castSucc).card

theorem live_le (n s B : ℕ) (j : Fin 24) :
    (live n s B j).card ≤ (hits n s B j).card := by
  have sub : live n s B j ⊆ (hits n s B j).image (fun x => x/64) := by
    intro b hb
    obtain ⟨within,nz⟩ := mem_filter.mp hb
    obtain ⟨i,bit⟩ := Nat.ne_zero_implies_bit_true nz
    have low : i < 64 := ((bit_mask ..).mp bit).1
    exact mem_image.mpr ⟨64*b+i,(mem_hits low j).mpr ⟨mem_range.mp within,bit⟩,by omega⟩
  exact (card_le_card sub).trans card_image_le

private theorem live_trivial (n s B : ℕ) (j : Fin 24) :
    (live n s B j).card ≤ B := (card_filter_le ..).trans_eq (card_range _)

theorem short (n s B : ℕ) : lookups n s B ≤ 23*B := by
  simpa using sum_le_sum (s:=univ) (fun i _ => live_trivial n s B (Fin.castSucc (i : Fin 23)))

/-- Code every passing index by its quotient and an admissible sum.
The stride is a unit modulo each prefix product. -/
private theorem hit_rows {n : ℕ} (cop : n.Coprime (period 23)) (s B : ℕ) (j : Fin 24) :
    (hits n s B j).card ≤ (64*B/period j+1)*cap j := by
  let m := period j
  letI : NeZero m := ⟨(stride j).2.ne'⟩
  let A := {x : ZMod m // AdmissibleSum (n:ZMod m) x}
  let S := hits n s B j
  let code (i : S) : Fin (64*B/m+1) × A :=
    (⟨i.val/m,Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp (mem_filter.mp i.property).1)))⟩,
      ⟨((s+144*i.val:ℕ):ZMod m),(mem_filter.mp i.property).2⟩)
  have inject : Function.Injective code := by
    intro a b h
    have quot : a.val/m=b.val/m := congrArg (fun t => t.1.val) h
    have residues : ((s+144*a.val:ℕ):ZMod m)=((s+144*b.val:ℕ):ZMod m) := congrArg (fun t => t.2.val) h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_right_inj] at residues
    have eq : (a.val:ZMod m)=(b.val:ZMod m) :=
      ((ZMod.isUnit_iff_coprime _ _).mpr (stride j).1).mul_left_cancel residues
    have rem := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
    exact Subtype.ext (by simpa only [Nat.div_add_mod] using congrArg₂ (fun q z => m*q+z) quot rem)
  have bound := Nat.card_le_card_of_injective code inject
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Fin _),Fintype.card_fin,
    Nat.card_eq_fintype_card (α:=↥S),Fintype.card_coe] at bound
  change (hits n s B j).card ≤ (64*B/m+1)*count n m at bound
  exact bound.trans (Nat.mul_le_mul_left _ (count_cap cop j))

theorem hit_bound {n : ℕ} (cop : n.Coprime (period 23)) (s B : ℕ) (j : Fin 24) :
    period j * (hits n s B j).card ≤ (64*B+period j)*cap j := by
  let m := period j
  calc
    _ ≤ m*((64*B/m+1)*cap j) := Nat.mul_le_mul_left _ (hit_rows cop s B j)
    _ = (64*B/m*m+m)*cap j := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_mul_le_self ..) _)

/-- Every later stage is a subset of every earlier stage. -/
theorem nested (n s B : ℕ) {j k : Fin 24} (ord : j ≤ k) :
    hits n s B k ⊆ hits n s B j := by
  induction k using Fin.induction with
  | zero =>
    have : j = 0 := Fin.ext (by change j.val ≤ 0 at ord; omega)
    rw [this]
  | succ k ih =>
    rcases ord.eq_or_lt with same|lt
    · rw [same]
    apply Subset.trans _ (ih (show j.val ≤ k.val from Nat.le_of_lt_succ lt))
    intro x hx
    obtain ⟨bound,ok⟩ := mem_filter.mp hx
    rw [(rule k).1,PublicWheelLookupCosts.extend_prefix (rule k).2.2.1] at ok
    exact mem_filter.mpr ⟨bound,ok.1⟩

/-- A short-run guarantee, even for one complete 64-position word. After
only 5 and 7, each full 35-position cycle contributes at most 12 bits. -/
theorem short_roots {n B : ℕ} (cop : n.Coprime (period 23)) (s : ℕ) (pos : 0 < B) :
    (hits n s B 23).card ≤ 24*B := by
  have cap₂ : (hits n s B 2).card ≤ (64*B/35+1)*12 := hit_rows cop s B 2
  exact (card_le_card (nested n s B (by decide : (2 : Fin 24) ≤ 23))).trans (cap₂.trans (by omega))

/-- Size of each measured stream. This worst-case cap uses only the first
six primes and holds for arbitrary starts and all products coprime to the wheel. -/
theorem measured_length {n : ℕ} (cop : n.Coprime (period 23)) (s : ℕ) :
    (hits n s 65536 23).card ≤ 136080 := by
  have cap₆ := hit_rows cop s 65536 6
  exact (card_le_card (nested n s 65536 (by decide : (6 : Fin 24) ≤ 23))).trans cap₆

private noncomputable def ppm (j : Fin 24) : ℕ :=
  [1000000,1000000,1000000,1000000,1000000,1000000,1000000,936915,484611,250122,
    128441,65787,33659,17188,8756,4453,2263,1149,583,296,150,76,39,20][j.val]'(by exact j.isLt)

private theorem prices :
    (∑ i : Fin 23, ppm i.castSucc) < 9000000 ∧ ppm 23=20 ∧
    ∀ j : Fin 24, ppm j=1000000 ∨
      1000000*((64*2^119+period j)*cap j) ≤ period j*(ppm j*2^119) := by
  decide +kernel

private theorem rate {n B : ℕ} (cop : n.Coprime (period 23)) (large : 2^119 ≤ B)
    (s : ℕ) (j : Fin 24) (bill : 1000000*((64*2^119+period j)*cap j) ≤ period j*(ppm j*2^119)) :
    1000000*(hits n s B j).card ≤ ppm j * B := by
  have monotone : (64*B+period j)*2^119 ≤ (64*2^119+period j)*B := by
    nlinarith only [Nat.mul_le_mul_left (period j) large]
  apply le_of_mul_le_mul_left _ (Nat.mul_pos (stride j).2 (by decide : 0 < 2^119))
  calc
    _ = 1000000*((period j*(hits n s B j).card)*2^119) := by ring
    _ ≤ 1000000*(((64*B+period j)*cap j)*2^119) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hit_bound cop s B j))
    _ = 1000000*((64*B+period j)*2^119*cap j) := by ring
    _ ≤ 1000000*((64*2^119+period j)*B*cap j) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ monotone)
    _ = 1000000*((64*2^119+period j)*cap j)*B := by ring
    _ ≤ period j*(ppm j*2^119)*B := Nat.mul_le_mul_right _ bill
    _ = _ := by ring

/-- Count a lookup even for the prime whose mask empties a block.
The root count charges every surviving bit, including multiple bits
in a single word. The bound is uniform in the starting phase. -/
theorem long_run {n B : ℕ} (cop : n.Coprime (period 23)) (large : 2^119 ≤ B)
    (s : ℕ) :
    lookups n s B < 9*B ∧ 1000000*(hits n s B 23).card ≤ 20*B ∧
      1000000*(live n s B 23).card ≤ 20*B := by
  obtain ⟨cost,last,law⟩ := prices
  have alive (j : Fin 24) : 1000000*(live n s B j).card ≤ ppm j * B := by
    rcases law j with h|h
    · rw [h]; exact Nat.mul_le_mul_left _ (live_trivial ..)
    · exact (Nat.mul_le_mul_left _ (live_le ..)).trans (rate cop large s j h)
  have tail : 1000000*(hits n s B 23).card ≤ 20*B := by
    rw [←last]
    exact rate cop large s _ ((law 23).resolve_left (by omega))
  refine ⟨?_,tail,(Nat.mul_le_mul_left _ (live_le ..)).trans tail⟩
  have bound : 1000000*lookups n s B < 9000000*B := calc
    _ = ∑ i : Fin 23, 1000000*(live n s B i.castSucc).card := mul_sum ..
    _ ≤ ∑ i : Fin 23, ppm i.castSucc*B := sum_le_sum fun i _ => alive _
    _ = (∑ i : Fin 23, ppm i.castSucc)*B := (sum_mul ..).symm
    _ < _ := Nat.mul_lt_mul_of_pos_right cost (by omega)
  omega

end PrimeFactors.PackedFermatStreams
