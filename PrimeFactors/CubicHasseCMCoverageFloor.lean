import PrimeFactors.CubicHasseCMCoveragePopulation

/-! A distribution-free lower bound for products on which every CM field agrees. -/
namespace PrimeFactors.CubicHasseCMCoverageFloor

open Finset CubicHasseCMCoverage CubicHasseCMCoveragePopulation MixedPrefixSample
open private mem_upper mem_primes from PrimeFactors.MixedPrefixSample
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] upperPrimes primes failedPartners modulus

private noncomputable def code (p : ℕ) := fields.filter fun D=>jacobiSym D p = -1

private lemma same_code {p q : ℕ} (po : Odd p) (qo : Odd q) (eq : code p=code q) :
    IsSquare ((p*q:ℕ):ZMod modulus) := by
  apply (all_agree (po.mul qo)).1
  intro D hd
  have neg : jacobiSym D p = -1 ↔ jacobiSym D q = -1 := by
    have := Finset.ext_iff.mp eq D
    simpa only [code,mem_filter,hd,true_and] using this
  rw [jacobiSym.mul_right' _ po.pos.ne' qo.pos.ne']
  rcases jacobiSym.trichotomy D p with a|a|a <;>
    rcases jacobiSym.trichotomy D q with b|b|b <;> simp_all

private lemma sample_odd (p : ℕ) (hp : p∈upperPrimes) : Odd p := by
  have h:=mem_primes.mp (mem_upper.mp hp).1
  have lower : 2<X := by decide +kernel
  exact h.2.odd_of_ne_two (lower.trans_le h.1.1).ne'

noncomputable def missesAt (p : ℕ) := (failedPartners p).card

noncomputable def totalErrors (P : Finset ℕ) (E : ℕ→ℕ) := ∑p∈P,E p

/-- Ordered unequal products without a negative sign. Each unordered pair
is counted twice. -/
noncomputable abbrev misses := totalErrors upperPrimes missesAt

private theorem energy_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (colors : Finset β) (label : α→β) (errors : α→ℕ)
    (into : P.toSet.MapsTo label colors)
    (cap : ∀p∈P,(P.filter fun q=>label q=label p).card≤errors p+1) :
    P.card^2 ≤ colors.card*((∑p∈P,errors p)+P.card) := by
  let fiber (c : β):=P.filter fun p=>label p=c
  let size (c : β):=(fiber c).card
  have total : P.card=∑c∈colors,size c := card_eq_sum_card_fiberwise into
  have energy:=sum_mul_sq_le_sq_mul_sq colors (fun _=>1) size
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←total] at energy
  have eq : ∑c∈colors,size c^2=∑p∈P,size (label p) := by
    calc
      _ = ∑c∈colors,∑_p∈fiber c,size c := by simp [size,pow_two]
      _ = _ := sum_fiberwise_of_maps_to' into size
  rw [eq] at energy
  refine energy.trans (Nat.mul_le_mul_left _ ?_)
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using sum_le_sum cap

private theorem colors_card : fields.powerset.card=512 := by
  rw [card_powerset,show fields.card=9 by decide +kernel]
  decide

private def capFor (P : Finset ℕ) (E : ℕ→ℕ) : Prop :=
  ∀p∈P,(P.filter fun q=>code q=code p).card≤E p+1

private theorem label_cap : capFor upperPrimes missesAt := by
  intro p hp
  have incl : (upperPrimes.filter fun q=>code q=code p) ⊆ insert p (failedPartners p) := by
    intro q hq
    rw [mem_filter] at hq
    by_cases e:q=p
    · simp [e]
    · apply mem_insert_of_mem
      rw [failedPartners,mem_filter]
      exact ⟨mem_erase.mpr ⟨e,hq.1⟩,same_code (sample_odd p hp) (sample_odd q hq.1) hq.2.symm⟩
  exact (card_le_card incl).trans (card_insert_le ..)

private theorem inside (p : ℕ) : code p ∈ fields.powerset :=
  mem_powerset.mpr (filter_subset _ _)

def squareEstimate (P : Finset ℕ) (E : ℕ→ℕ) : Prop :=
  P.card^2 ≤ 512*(totalErrors P E+P.card)

private theorem quantitative (P : Finset ℕ) (E : ℕ→ℕ) (cap : capFor P E) :
    squareEstimate P E := by
  have h:=energy_bound P fields.powerset code E (fun p _=>inside p) cap
  rw [colors_card] at h
  exact h

/-- The diagonal correction uses exactly H entries for a sample of H primes. -/
theorem square_bound : squareEstimate upperPrimes missesAt :=
  quantitative upperPrimes missesAt label_cap

/-- More than one in 513 ordered distinct pairs belongs to the counted rows. -/
def fractionFloor (P : Finset ℕ) (E : ℕ→ℕ) : Prop :=
  P.card*(P.card-1)<513*(totalErrors P E)

private theorem to_fraction (P : Finset ℕ) (E : ℕ→ℕ)
    (bound : squareEstimate P E) (high : 262144<P.card) :
    fractionFloor P E := by
  unfold fractionFloor
  unfold squareEstimate at bound
  have prod : 262144*P.card < P.card^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right high (by omega)
  have cancel : P.card*(P.card-1)+P.card=P.card^2 := by
    rw [sq,←Nat.mul_succ, show (P.card-1).succ=P.card by omega]
  omega

/-- More than 1/513 of the distinct pairs miss every CM field at the
actual 2,048-bit sample. No analytic hypothesis enters this lower bound. -/
theorem full_width_floor : fractionFloor upperPrimes missesAt := by
  exact to_fraction upperPrimes missesAt square_bound
    ((by decide +kernel : 262144<5*2^1009+1).trans SumResiduePrimePairs.supply)

end PrimeFactors.CubicHasseCMCoverageFloor
