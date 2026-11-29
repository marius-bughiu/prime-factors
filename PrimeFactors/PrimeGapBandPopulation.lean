import PrimeFactors.SumResiduePrimePairs
import PrimeFactors.PrimeGridWindowPopulation
import PrimeFactors.GapStride

/-! # How often a large prime divides the gap at 2048 bits

We count the full population of eligible products of distinct 1024-bit primes.
The denominator contains every eligible product. Lower bounds count only pairs
of primes each at least √2 times the lower factor cutoff. Chebyshev's checked
finite estimates supply the auxiliary primes without any analytic premise.
The prime menu is fixed in advance and exponentially large in the input width.
-/

namespace PrimeFactors.PrimeGapBandPopulation

open Finset MixedPrefixSample SumResiduePrimePairs
open private PrimeFactors.ChebyshevPrimeCount.count_for PrimeFactors.ChebyshevPrimeCount.lcm_eq
  PrimeFactors.ChebyshevPrimeCount.introduced PrimeFactors.ChebyshevPrimeCount.mem_primesThrough
  from PrimeFactors.ChebyshevPrimeCount
open private PrimeFactors.SumResiduePrimePairs.member from PrimeFactors.SumResiduePrimePairs
open private PrimeFactors.PrimeGridWindowPopulation.pair_injective from PrimeFactors.PrimeGridWindowPopulation
open private PrimeFactors.FirstSumMenuPopulation.upper_data from PrimeFactors.FirstSumMenuPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

def lower : ℕ := 3*2^510

/-- All auxiliary primes in the half-open band. -/
noncomputable def menu (b : ℕ) := (Ico lower (2^b)).filter Nat.Prime

/-- The square comparison includes just the factors individually large enough
to make every pair in this pool full-width. -/
noncomputable def pool := primes.filter (fun p => 2*X^2≤p^2)

/-- The event itself includes every eligible pair with a gap divisible by at
least one of the supplied moduli, including pairs outside the counting pool. -/
noncomputable def covered (M : Finset ℕ) :=
  eligible.filter fun z => ∃ m∈M, m∣z.2-z.1

private theorem menu_mem {b m : ℕ} : m∈menu b ↔ (lower≤m ∧ m<2^b) ∧ m.Prime := by
  simp only [menu,mem_filter,mem_Ico]

private theorem prime_mem {p : ℕ} : p∈primes ↔ (X≤p ∧ p<2*X) ∧ p.Prime := by
  simp only [primes,mem_filter,mem_Ico]

private theorem pool_mem {p : ℕ} : p∈pool ↔ p∈primes ∧ 2*X^2≤p^2 := mem_filter

private theorem covered_mem {M : Finset ℕ} {z : ℕ×ℕ} : z∈covered M ↔
    z∈eligible ∧ ∃ m∈M,m∣z.2-z.1 := mem_filter

private theorem eligible_mem {p q : ℕ} : (p,q)∈eligible ↔
    p∈primes ∧ q∈primes ∧ p<q ∧ 2*X^2≤p*q := by
  rw [eligible,sample,mem_filter,mem_ordered]
  simp only [and_true]
  exact ⟨fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2.2⟩,
         fun h => ⟨⟨h.1,h.2.1,h.2.2.1.ne,h.2.2.2⟩,h.2.2.1⟩⟩

attribute [local irreducible] pool upperPrimes primes eligible covered menu

private theorem upper_sub : upperPrimes⊆pool := by
  intro p hp
  obtain ⟨pm,_,_,_,_,lo⟩ := PrimeFactors.FirstSumMenuPopulation.upper_data hp
  have sq := Nat.mul_le_mul lo lo
  exact pool_mem.mpr ⟨pm,by nlinarith only [sq,Nat.zero_le (X^2)]⟩

private theorem pool_size : 5*2^1009+1<pool.card :=
  supply.trans_le (card_le_card upper_sub)

private theorem marginal : 3*primes.card<19*pool.card := by
  have pct := ChebyshevPrimeSample.prime_count
  change 11*X<35500*(upperPrimes.card-1) at pct
  have cnt := SquareRootPhasePopulation.prime_upper (x:=X) (k:=1023) rfl
    (by decide +kernel) primes (by
      intro p hp
      obtain ⟨⟨lo,hi⟩,prime⟩ := prime_mem.mp hp
      have ne : p≠X := fun eq => (Nat.Prime.not_prime_pow (by decide : 2≤1023)) (eq ▸ prime)
      exact ⟨lt_of_le_of_ne lo ne.symm,hi,prime⟩)
  have := card_le_card upper_sub
  omega

private theorem full_denominator : eligible.card≤primes.card*pool.card := by
  have sub : eligible ⊆ primes ×ˢ pool := by
    rintro ⟨p,q⟩ h
    obtain ⟨pp,qp,lt,lo,hi,prod⟩ := PrimeGridWindowPopulation.pair_spec (p:=p) (q:=q) h
    have sq := Nat.mul_le_mul_right q lt.le
    exact mem_product.mpr ⟨prime_mem.mpr ⟨⟨lo,lt.trans hi⟩,pp⟩,
      pool_mem.mpr ⟨prime_mem.mpr ⟨⟨lo.trans lt.le,hi⟩,qp⟩,by nlinarith only [sq,prod]⟩⟩
  simpa only [card_product] using card_le_card sub

private theorem menu_count {b K : ℕ} (bp : 1<b) (cap : 2^b≤(2^257)^2)
    (before : lower≤2^b) (num : 2^b < K*((39*((2^b)/30)-32768-
      ChebyshevPrimeSample.budget 7 lower-b*2^257)/b)) : 2^b<K*(menu b).card := by
  let n := 2^b
  have sub : PrimeFactors.ChebyshevPrimeCount.introduced n lower ⊆ menu b := by
    intro p hp
    obtain ⟨mem,lo⟩ := mem_filter.mp hp
    obtain ⟨hi,prime⟩ := PrimeFactors.ChebyshevPrimeCount.mem_primesThrough.mp mem
    have ne : p≠n := fun eq => Nat.Prime.not_prime_pow (by omega : 2≤b) (eq ▸ prime)
    exact menu_mem.mpr ⟨⟨lo.le,lt_of_le_of_ne hi ne⟩,prime⟩
  have cut := PrimeFactors.ChebyshevPrimeCount.count_for (s:=2^257)
    (by positivity) before cap (menu b) sub
  rw [PrimeFactors.ChebyshevPrimeCount.lcm_eq,PrimeFactors.ChebyshevPrimeCount.lcm_eq] at cut
  have l := (ChebyshevPrimePowers.lower (n/30)).trans (Nat.mul_le_mul_left _
    (ChebyshevPrimePowers.L_mono (Nat.mul_div_le n 30)))
  have u := ChebyshevPrimeSample.upper ChebyshevPrimePowers.L ChebyshevPrimePowers.L_mono
    (fun _ h => ChebyshevPrimePowers.L_crude h) ChebyshevPrimePowers.step 7 lower (by decide +kernel)
  have bound : 2^(39*(n/30)) ≤ 2^(32768+ChebyshevPrimeSample.budget 7 lower+b*(2^257+(menu b).card)) := calc
    _ ≤ 2^32768*ChebyshevPrimePowers.L n := l
    _ ≤ 2^32768*(ChebyshevPrimePowers.L lower*n^(2^257+(menu b).card)) := Nat.mul_le_mul_left _ cut
    _ ≤ 2^32768*(2^(ChebyshevPrimeSample.budget 7 lower)*n^(2^257+(menu b).card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ u)
    _ = _ := by dsimp only [n]; rw [←pow_mul,←pow_add,←pow_add,Nat.add_assoc]
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound
  rw [Nat.mul_add] at ex
  apply num.trans_le (Nat.mul_le_mul_left K _)
  dsimp only [n] at ex
  apply (Nat.div_le_iff_le_mul_add_pred (by omega : 0<b)).mpr
  omega

/-- Unconditional prime supply at the actual 512- and 513-bit endpoints. -/
theorem menu_supply :
    2^512<5265*(menu 512).card ∧ 2^513<735*(menu 513).card := by
  constructor <;> apply menu_count <;> decide +kernel

private theorem uniform_energy {b m : ℕ} (top : 2^b≤2^513) (hm : m∈menu b) :
    eligible.card < 13*2^b*(hits pool m).card := by
  obtain ⟨⟨_,hi⟩,prime⟩ := menu_mem.mp hm
  have unit (p : ℕ) (hp : p∈pool) : m.Coprime p := by
    obtain ⟨mem,_⟩ := pool_mem.mp hp
    obtain ⟨⟨lo,_⟩,pr⟩ := prime_mem.mp mem
    have small : m<p := hi.trans_le (top.trans ((by decide +kernel : 2^513≤X).trans lo))
    exact (pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt prime.pos small)).symm
  have e := collision prime.pos unit
  have energy := e.trans (Nat.mul_le_mul_right _ ((Nat.totient_le m).trans hi.le))
  have h : 39*2^b<pool.card := (Nat.mul_le_mul_left 39 top).trans_lt
    ((by decide +kernel : 39*2^513<5*2^1009+1).trans pool_size)
  have hterm := Nat.mul_lt_mul_of_pos_right h (by omega : 0<pool.card)
  have mp := Nat.mul_lt_mul_of_pos_right marginal (by omega : 0<pool.card)
  nlinarith only [full_denominator,mp,energy,hterm]

private theorem pool_eligible {p q : ℕ} (pm : p∈pool) (qm : q∈pool) (lt : p<q) :
    (p,q)∈eligible := by
  obtain ⟨ep,sp⟩ := pool_mem.mp pm
  obtain ⟨eq,_⟩ := pool_mem.mp qm
  have b := Nat.mul_le_mul_left p lt.le
  exact eligible_mem.mpr ⟨ep,eq,lt,by nlinarith only [sp,b]⟩

/-- No two distinct band primes can divide the same positive gap in the full
1024-bit factor interval. This disjointness also holds for the counted subset. -/
theorem unique {p q m r b : ℕ} (eligiblePair : (p,q)∈eligible)
    (hm : m∈menu b) (hr : r∈menu b) (md : m∣q-p) (rd : r∣q-p) : m=r := by
  obtain ⟨_,_,lt,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=p) (q:=q) eligiblePair
  obtain ⟨⟨ml,_⟩,mp⟩ := menu_mem.mp hm
  obtain ⟨⟨rl,_⟩,rp⟩ := menu_mem.mp hr
  by_contra ne
  have d := ((Nat.coprime_primes mp rp).mpr ne).mul_dvd_of_dvd_of_dvd md rd
  have short := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d
  have wide := Nat.mul_le_mul ml rl
  have enough : X≤lower*lower := by decide +kernel
  omega

private theorem mass {b K : ℕ} (top : 2^b≤2^513) (cnt : 2^b<K*(menu b).card) :
    eligible.card < (13*K)*(covered (menu b)).card := by
  let M := menu b
  have disj : (↑M : Set ℕ).PairwiseDisjoint (hits pool) := by
    intro m hm r hr ne
    apply disjoint_left.mpr
    rintro ⟨p,q⟩ h k
    obtain ⟨pm,qm,lt,same⟩ := PrimeFactors.SumResiduePrimePairs.member.mp h
    have d := (Nat.modEq_iff_dvd' lt.le).mp same
    have e := (Nat.modEq_iff_dvd' lt.le).mp (PrimeFactors.SumResiduePrimePairs.member.mp k).2.2.2
    exact ne (unique (pool_eligible pm qm lt) hm hr d e)
  have sub : M.biUnion (hits pool) ⊆ covered M := by
    rintro ⟨p,q⟩ hz
    obtain ⟨m,hm,h⟩ := mem_biUnion.mp hz
    obtain ⟨pm,qm,lt,same⟩ := PrimeFactors.SumResiduePrimePairs.member.mp h
    exact covered_mem.mpr ⟨pool_eligible pm qm lt,m,hm,(Nat.modEq_iff_dvd' lt.le).mp same⟩
  have total := sum_le_sum (s:=M) (fun m hm => (uniform_energy top hm).le)
  rw [sum_const, Nat.nsmul_eq_mul,←mul_sum,←card_biUnion disj] at total
  have cap := total.trans (Nat.mul_le_mul_left _ (card_le_card sub))
  have positive : 0<eligible.card := by have := ChebyshevPrimeSample.eligible_count; omega
  have less := Nat.mul_lt_mul_of_pos_right cnt positive
  apply Nat.lt_of_mul_lt_mul_left (a:=2^b)
  dsimp only [M] at cap
  nlinarith only [less,Nat.mul_le_mul_left K cap]

/-- Fractions have the full eligible population as denominator. -/
theorem population :
    eligible.card < 68445*(covered (menu 512)).card ∧
    eligible.card < 9555*(covered (menu 513)).card := by
  rw [show (68445:ℕ)=13*5265 by decide,show (9555:ℕ)=13*735 by decide]
  exact ⟨mass (b:=512) (K:=5265) (by decide +kernel) menu_supply.1,
   mass (b:=513) (K:=735) (by decide +kernel) menu_supply.2⟩

/-- Unique factorization gives a one-to-one correspondence with the actual
integers on the covered event, just as for the entire eligible population. -/
theorem distinct_products (M : Finset ℕ) :
    ((covered M).image (fun z => z.1*z.2)).card = (covered M).card := by
  apply PrimeFactors.PrimeGridWindowPopulation.pair_injective
  intro z hz
  obtain ⟨p,q,lt,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) (covered_mem.mp hz).1
  exact ⟨p,q,lt⟩

/-- Even listing the certified moduli takes exponentially many entries. -/
theorem menu_sizes : 2^499<(menu 512).card ∧ 2^503<(menu 513).card := by
  obtain ⟨a,b⟩ := menu_supply
  constructor <;> omega

/-- An arbitrary prescribed subset pays linearly for its entries, using the
square-root phase population's unconditional upper bound on the prime marginal. -/
theorem short_menu {b : ℕ} {M : Finset ℕ} (sub : M⊆menu b) :
    lower*(covered M).card ≤ M.card*(41056*eligible.card) := by
  have into : covered M ⊆ M.biUnion (hits primes) := by
    rintro ⟨p,q⟩ h
    obtain ⟨pair,m,mm,div⟩ := covered_mem.mp h
    obtain ⟨pp,qp,lt,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=p) (q:=q) pair
    exact mem_biUnion.mpr ⟨m,mm,PrimeFactors.SumResiduePrimePairs.member.mpr
      ⟨prime_mem.mpr ⟨⟨lo,lt.trans hi⟩,pp⟩,prime_mem.mpr ⟨⟨lo.trans lt.le,hi⟩,qp⟩,lt,
        (Nat.modEq_iff_dvd' lt.le).mpr div⟩⟩
  have single (m : ℕ) (hm : m∈M) : lower*(hits primes m).card ≤ 41056*eligible.card := by
    obtain ⟨⟨ml,_⟩,mp⟩ := menu_mem.mp (sub hm)
    have lim := interval_upper mp.pos (fun p (hp : p∈primes) => (prime_mem.mp hp).1)
    have paid := Nat.mul_le_mul ml lim
    have bound := Nat.mul_le_mul_left primes.card (Nat.mul_div_le X m)
    have marg := SquareRootPhasePopulation.marginal
    nlinarith only [paid,bound,marg]
  calc
    _ ≤ lower*(∑ m∈M, (hits primes m).card) :=
      Nat.mul_le_mul_left lower ((card_le_card into).trans card_biUnion_le)
    _ = ∑ m∈M, lower*(hits primes m).card := mul_sum ..
    _ ≤ ∑ _ ∈ M, 41056*eligible.card := sum_le_sum single
    _ = _ := by simp

/-- A list of at most 2^80 band primes covers fewer than one in 2^416
of all eligible products. The list is fixed across the population. -/
theorem list80 {b : ℕ} {M : Finset ℕ} (sub : M⊆menu b) (small : M.card≤2^80) :
    2^416*(covered M).card<eligible.card := by
  have h := (short_menu sub).trans (Nat.mul_le_mul_right _ small)
  have num : 2^416*(2^80*41056)<lower := by decide +kernel
  by_contra! bad
  have r := Nat.mul_le_mul_left (2^80*41056) bad
  have pos : 0<eligible.card := by have := ChebyshevPrimeSample.eligible_count; omega
  have nz : 0<(covered M).card := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,mul_zero] at bad; omega
  have less := Nat.mul_lt_mul_of_pos_right num nz
  nlinarith only [h,r,less]

/-- The first offset in a public square-root class modulo m² reaches the exact
Fermat midpoint for each hit. Identifying which auxiliary prime works remains
a search over the menu. -/
theorem observable {b p q m : ℕ} (pair : (p,q)∈eligible) (hm : m∈menu b) (div : m∣q-p) :
    (p+q)/2-ceilSqrt (p*q) ∈ squareOffsets (p*q) (ceilSqrt (p*q)) [m,m] := by
  obtain ⟨pp,qp,lt,lo,hi,big⟩ := PrimeGridWindowPopulation.pair_spec (p:=p) (q:=q) pair
  obtain ⟨⟨ml,_⟩,mp⟩ := menu_mem.mp hm
  have gt : 2<X := by decide +kernel
  obtain ⟨u,hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := qp.odd_of_ne_two (by omega)
  let d := (q-p)/2
  have eq : q=p+2*d := by dsimp [d]; omega
  have midpoint : (p+q)/2=p+d := by omega
  have id : ((p+q)/2)^2=p*q+d^2 := by
    rw [midpoint]
    calc
      (p+d)^2 = p*(p+2*d)+d^2 := by ring
      _ = _ := by rw [←eq]
  apply (first_gap_root_iff (D:=d) mp.pos id (by simp [pow_two])).mpr
  have ne : m≠2 := ((by decide +kernel : 2<lower).trans_le ml).ne'
  have cop := (Nat.coprime_primes mp Nat.prime_two).mpr ne
  have mult : m∣d*2 := by
    have equal : q-p=d*2 := by omega
    rwa [←equal]
  have r := ceilSqrt_le_iff.mp (le_refl (ceilSqrt (p*q)))
  have left : X≤ceilSqrt (p*q) := by
    apply Nat.le_of_not_gt
    intro bad
    have badSquare := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    omega
  have enough := (by decide +kernel : X≤lower^2).trans (Nat.pow_le_pow_left ml 2)
  exact ⟨cop.dvd_of_dvd_mul_right mult,by omega⟩

end PrimeFactors.PrimeGapBandPopulation
