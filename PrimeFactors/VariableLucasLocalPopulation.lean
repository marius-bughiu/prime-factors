import PrimeFactors.VariableLucasLocalMenu
import PrimeFactors.VariableLucasHeightPopulation

/-! # Explicit bounds on divisibility at either unknown prime

The denominator consists of unordered full-width products of distinct
1024-bit primes. A menu entry may be chosen after observing the product. -/
namespace PrimeFactors.VariableLucasLocalPopulation

open Finset MixedPrefixSample VariableLucasRank VariableLucasMenu VariableLucasHeightPopulation
open VariableLucasLocalMenu
open scoped Classical
open private mem_hits from PrimeFactors.VariableLucasLocalMenu
open private interval data lifted from PrimeFactors.VariableLucasHeightPopulation

set_option exponentiation.threshold 16384
set_option maxRecDepth 8192
attribute [local irreducible] localHits eligible

/-- A cardinal bound for any subfamily of the regular parameter box.
The gcd tail in the displayed budget is shared by every menu entry. -/
theorem menu_ratio {b t K L m : ℕ} (lp : 0<L) (wide : b≤511) (M : Finset Parameters)
    (sub : M⊆box b) (size : M.card≤m)
    (budget : (21000000*K)*(2^t*(m*((2^t/2)*(2*(b+1)*(X+2^t)/1023)))+4*(2*X)^2)≤(L*2^t)*2^2046) :
    K*(localHits M).card<L*eligible.card := by
  have cap := VariableLucasLocalMenu.split (M:=M) (b:=b) (T:=2^t) (by positivity)
    (fun s hs=>⟨(data (sub hs)).1,(data (sub hs)).2.1⟩) (fun s hs j jp=>by
      obtain ⟨_,_,p,q,_,one,two,three⟩:=data (sub hs)
      exact Nat.pos_of_ne_zero (VariableLucasDegeneracy.nonzero p q one two three jp))
    (fun _ hs _ hp=>lifted wide (sub hs) hp)
  have small := Nat.mul_le_mul_right ((2^t/2)*(2*(b+1)*(X+2^t)/1023)) size
  have packed := cap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (2^t) small) _)
  have den := Nat.mul_lt_mul_of_pos_left ChebyshevPrimeSample.eligible_count (show 0<L*(2:ℕ)^t by positivity)
  have final := ((Nat.mul_le_mul_left (21000000*K) packed).trans budget).trans_lt den
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000*2^t)
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using final

theorem menu_fraction {b t k m : ℕ} (wide : b≤511) (M : Finset Parameters)
    (sub : M⊆box b) (size : M.card≤m)
    (budget : (21000000*2^k)*(2^t*(m*((2^t/2)*(2*(b+1)*(X+2^t)/1023)))+4*(2*X)^2)≤2^t*2^2046) :
    2^k*(localHits M).card<eligible.card := by
  exact (menu_ratio (L:=1) (t:=t) (K:=2^k) (by decide) wide M sub size (by rw [Nat.one_mul];exact budget)).trans_le (Nat.one_mul _).le

private noncomputable def positiveTrace (b : ℕ) := (box b).filter fun s=>0<s.1

private theorem flip_mem {b : ℕ} {s : Parameters} (hs : s∈box b) : (-s.1,s.2)∈box b := by
  obtain ⟨pair,reg⟩:=mem_filter.mp hs
  obtain ⟨left,right⟩:=mem_product.mp pair
  obtain ⟨lo,hi⟩:=mem_Icc.mp left
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by dsimp only;omega,by dsimp only;omega⟩,right⟩,
    by simpa [Regular,discriminant] using reg⟩

private theorem flip_term (P Q : ℤ) (j : ℕ) : term (-P) Q j=term P Q j := by
  cases j with
  | zero=>rfl
  | succ n=>simpa [term,Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs (VariableLucasDegeneracy.rescale (-1) P Q n)

theorem signed_hits (b : ℕ) : localHits (box b)=localHits (positiveTrace b) := by
  ext z
  rw [mem_hits,mem_hits]
  refine and_congr_right (fun _=>?_);constructor
  · rintro ⟨s,hs,test⟩
    by_cases pos : 0<s.1
    · exact ⟨s,mem_filter.mpr ⟨hs,pos⟩,test⟩
    · have nz := (data hs).2.2.1
      refine ⟨(-s.1,s.2),mem_filter.mpr ⟨flip_mem hs,by dsimp only;omega⟩,?_⟩
      simpa only [Prod.fst,Prod.snd,discriminant,even_two.neg_pow,flip_term] using test
  · rintro ⟨s,hs,test⟩;exact ⟨s,(mem_filter.mp hs).1,test⟩

private theorem positive_size (b : ℕ) : (positiveTrace b).card≤2^b*(2*2^b+1) := by
  have sub : positiveTrace b⊆Icc (1:ℤ) (2^b) ×ˢ interval b := by
    intro s hs
    obtain ⟨hb,pos⟩:=mem_filter.mp hs
    obtain ⟨left,right⟩:=mem_product.mp (mem_filter.mp hb).1
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp left).2⟩,right⟩
  apply (card_le_card sub).trans_eq
  rw [card_product,interval,Int.card_Icc,Int.card_Icc]
  have eq : (2:ℤ)^b=((2^b:ℕ):ℤ) := by norm_cast
  rw [eq];have pos : 0<(2:ℕ)^b:=by positivity
  congr 1 <;> omega

/-- Count a signed box using only one trace sign for each parameter. -/
theorem whole_ratio {b t K L : ℕ} (lp : 0<L) (wide : b≤511)
    (budget : (21000000*K)*(2^t*((2^b*(2*2^b+1))*((2^t/2)*(2*(b+1)*(X+2^t)/1023)))+4*(2*X)^2)≤(L*2^t)*2^2046) :
    K*(localHits (box b)).card<L*eligible.card := by
  rw [signed_hits]
  exact menu_ratio lp wide _ (filter_subset ..) (positive_size b) budget

theorem fraction {b t k : ℕ} (wide : b≤511)
    (budget : (21000000*2^k)*(2^t*((2^b*(2*2^b+1))*((2^t/2)*(2*(b+1)*(X+2^t)/1023)))+4*(2*X)^2)≤2^t*2^2046) :
    2^k*(localHits (box b)).card<eligible.card := by
  exact (whole_ratio (L:=1) (K:=2^k) (t:=t) (by decide) wide (by rw [Nat.one_mul];exact budget)).trans_le (Nat.one_mul _).le

/-- Fixed small-parameter menus contain at most one entry even when one
allows divisibility at either of the two unknown primes independently. -/
theorem singleton {s : Parameters} (hs : s∈box 2) :
    2^488*(localHits {s}).card<eligible.card :=
  menu_fraction (b:=2) (t:=518) (m:=1) (by decide) {s} (singleton_subset_iff.mpr hs) (by simp) (by decide +kernel)

theorem height8 : 2^479*(localHits (box 8)).card<eligible.card := fraction (t:=508) (by decide) (by decide +kernel)
theorem height64 : 2^421*(localHits (box 64)).card<eligible.card := fraction (t:=451) (by decide) (by decide +kernel)
theorem height128 : 2^357*(localHits (box 128)).card<eligible.card := fraction (t:=386) (by decide) (by decide +kernel)
theorem height256 : 2^228*(localHits (box 256)).card<eligible.card := fraction (t:=258) (by decide) (by decide +kernel)
theorem height384 : 2^100*(localHits (box 384)).card<eligible.card := fraction (t:=130) (by decide) (by decide +kernel)
theorem height448 : 2^36*(localHits (box 448)).card<eligible.card := fraction (t:=66) (by decide) (by decide +kernel)
theorem height480 : 2^4*(localHits (box 480)).card<eligible.card := fraction (t:=34) (by decide) (by decide +kernel)
theorem height482 : 2^2*(localHits (box 482)).card<eligible.card := fraction (t:=32) (by decide) (by decide +kernel)

theorem height483 : 2^1*(localHits (box 483)).card<eligible.card := fraction (t:=31) (by decide) (by decide +kernel)
theorem height484 : 100*(localHits (box 484)).card<91*eligible.card := whole_ratio (t:=30) (by decide) (by decide) (by decide +kernel)

end PrimeFactors.VariableLucasLocalPopulation
