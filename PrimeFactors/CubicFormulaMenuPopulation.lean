import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.CubicRationalFormulaSupport

/-! # Products covered by a fixed menu of positive coefficient norms

The menu must be chosen independently of the input product. Its entries
are pairs of positive norms. Different entries can cover the same pair
of primes, which only lowers the population of their union. -/
namespace PrimeFactors.CubicFormulaMenuPopulation

open Finset MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- The project sample contains only primes at least X=2^1023. -/
noncomputable def largeFactors (m : ℕ) := m.primeFactors.filter (X≤·)

/-- k+1 distinct primes of this size already multiply to 2^(1023*(k+1))
or more. This works even when the norm has repeated prime factors. -/
theorem factor_cap {m k : ℕ} (pos : 0<m) (small : m<2^(1023*(k+1))) :
    (largeFactors m).card≤k := by
  let S := largeFactors m
  have sub : S⊆m.primeFactors := filter_subset ..
  have dvd := (prod_dvd_prod_of_subset S _ id sub).trans (Nat.prod_primeFactors_dvd m)
  have lo : (2^1023)^S.card ≤ ∏ p∈S,p := by
    rw [←prod_const]
    exact prod_le_prod' fun p h => (mem_filter.mp h).2
  rw [←pow_mul] at lo
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((lo.trans (Nat.le_of_dvd pos dvd)).trans_lt small)
  change S.card≤k
  omega

/-- Necessary mixed divisibility, allowing either assignment of norms. -/
def Supports (v z : ℕ×ℕ) : Prop :=
  (z.1∣v.1 ∧ z.2∣v.2) ∨ (z.2∣v.1 ∧ z.1∣v.2)

noncomputable def compatible (v : ℕ×ℕ) := eligible.filter (Supports v)
noncomputable def hits (menu : Finset (ℕ×ℕ)) := menu.biUnion compatible

attribute [local irreducible] eligible ordered primes compatible hits

theorem mem_hits {menu : Finset (ℕ×ℕ)} {z : ℕ×ℕ} :
    z∈hits menu ↔ z∈eligible ∧ ∃v∈menu, Supports v z := by
  simp only [hits,mem_biUnion,compatible,mem_filter]
  constructor
  · rintro ⟨v,hv,pair,share⟩
    exact ⟨pair,v,hv,share⟩
  · rintro ⟨pair,v,hv,share⟩
    exact ⟨v,hv,pair,share⟩

private theorem factor_mem {p m : ℕ} (prime : p∈primes) (pos : 0<m) (dvd : p∣m) :
    p∈largeFactors m := by
  obtain ⟨⟨lo,_⟩,hp⟩ := (show (X≤p ∧ p<2*X) ∧ p.Prime by simpa [primes] using prime)
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,dvd,pos.ne'⟩,lo⟩

/-- A sorted sample counts each assignment only once. There is no factor
of two for exchanging the hidden primes. -/
theorem one_cap {E F : ℕ} (ep : 0<E) (fp : 0<F) :
    (compatible (E,F)).card ≤ (largeFactors E).card*(largeFactors F).card := by
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have sub : compatible (E,F) ⊆ (largeFactors E ×ˢ largeFactors F).image sort := by
    rintro ⟨p,q⟩ mem
    rw [compatible,mem_filter,eligible,sample,mem_filter] at mem
    obtain ⟨⟨pair,lt⟩,orient⟩ := mem
    obtain ⟨hp,hq,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp pair
    rcases orient with ⟨e,f⟩|⟨e,f⟩
    · exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨factor_mem hp ep e,factor_mem hq fp f⟩,
        by simp [sort,min_eq_left lt.le,max_eq_right lt.le]⟩
    · exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨factor_mem hq ep e,factor_mem hp fp f⟩,
        by simp [sort,min_eq_right lt.le,max_eq_left lt.le]⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_product ..))

/-- The strict 5115-bit ceiling permits four possible prime divisors per
norm, hence at most sixteen sorted products per norm pair. -/
theorem sixteen {E F : ℕ} (ep : 0<E) (fp : 0<F) (eb : E<2^5115) (fb : F<2^5115) :
    (compatible (E,F)).card≤16 :=
  (one_cap ep fp).trans (Nat.mul_le_mul (factor_cap (k:=4) ep eb) (factor_cap (k:=4) fp fb))

theorem menu_cap (menu : Finset (ℕ×ℕ))
    (small : ∀v∈menu, 0<v.1 ∧ 0<v.2 ∧ v.1<2^5115 ∧ v.2<2^5115) :
    (hits menu).card≤16*menu.card := by
  rw [hits,Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro v mem
  obtain ⟨ep,fp,eb,fb⟩ := small v mem
  exact sixteen ep fp eb fb

/-- For at most a trillion preselected norm pairs, strictly fewer than
one in 2^1977 eligible 2048-bit semiprimes meets any mixed condition. -/
theorem trillion (menu : Finset (ℕ×ℕ)) (budget : menu.card ≤ 10^12)
    (small : ∀v∈menu, 0<v.1 ∧ 0<v.2 ∧ v.1<2^5115 ∧ v.2<2^5115) :
    2^1977*(hits menu).card<eligible.card := by
  have cap := (menu_cap menu small).trans (Nat.mul_le_mul_left 16 budget)
  have scaled := Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^1977) cap)
  have smallConst : 21000000*(2^1977*(16*10^12))≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((scaled.trans smallConst).trans_lt ChebyshevPrimeSample.eligible_count)

section Rational

open CubicRationalFormulaSupport CubicBaseAgreement
open private PrimeFactors.SingleBasePopulation.eligible_props PrimeFactors.SingleBasePopulation.prime_props
  from PrimeFactors.SingleBasePopulation

abbrev Recipe := (ℤ×ℤ)×(ℤ×ℤ)

def norms (f : Recipe) : ℕ×ℕ :=
  ((directNorm f.1 f.2).natAbs,(conjugateNorm f.1 f.2).natAbs)

/-- The arithmetic experiment may use any roots at all; the input-independent
numerator and denominator of the formula must belong to the fixed menu. -/
noncomputable def rationalHits (menu : Finset Recipe) := eligible.filter fun z =>
  ∃ f∈menu, ∃ r s : ℤ, RootAt (z.1*z.2) r ∧ RootAt (z.1*z.2) s ∧
    Represents (z.1*z.2) f.1 f.2 r s ∧ (z.1*z.2).Coprime (eval f.2 r).natAbs ∧
    1<(readouts (z.1*z.2) r s).1 ∧ (readouts (z.1*z.2) r s).1<z.1*z.2

/-- Identically zero norms cannot support mixed orientations on a unit
denominator. They are allowed in the formula menu and excluded from this image. -/
noncomputable def positiveNorms (menu : Finset Recipe) :=
  (menu.image norms).filter fun v => 0<v.1 ∧ 0<v.2

private theorem oriented {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (p3 : p≠3) (q3 : q≠3)
    {f : Recipe} {r s : ℤ} (root : RootAt (p*q) r) (target : RootAt (p*q) s)
    (formula : Represents (p*q) f.1 f.2 r s) (unit : (p*q).Coprime (eval f.2 r).natAbs)
    (same : Agrees p r s) (flipped : Agrees q (r^2) s) :
    0<(norms f).1 ∧ 0<(norms f).2 ∧ p∣(norms f).1 ∧ q∣(norms f).2 := by
  obtain ⟨de,ce,pd,qd⟩ := oriented_support hp hq p3 q3 root target formula unit same flipped
  exact ⟨Int.natAbs_pos.mpr de.ne',Int.natAbs_pos.mpr ce.ne',
    by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr pd,
    by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr qd⟩

attribute [local irreducible] rationalHits positiveNorms

theorem rational_subset (menu : Finset Recipe) : rationalHits menu ⊆ hits (positiveNorms menu) := by
  rintro ⟨p,q⟩ member
  rw [rationalHits,mem_filter] at member
  obtain ⟨pair,f,mem,r,s,root,target,formula,unit,low,high⟩ := member
  obtain ⟨pm,qm,lt⟩ := PrimeFactors.SingleBasePopulation.eligible_props pair
  obtain ⟨pl,_,hp⟩ := PrimeFactors.SingleBasePopulation.prime_props pm
  obtain ⟨ql,_,hq⟩ := PrimeFactors.SingleBasePopulation.prime_props qm
  have three : 3<X := by decide +kernel
  have p3 : p≠3 := by omega
  have q3 : q≠3 := by omega
  obtain ⟨rp,rq⟩ := root_factors root
  obtain ⟨sp,sq⟩ := root_factors target
  have opp := (separates_iff hp hq lt.ne p3 q3 rp rq sp sq).mp ⟨low,high⟩
  have both : (0<(norms f).1 ∧ 0<(norms f).2) ∧ Supports (norms f) (p,q) := by
    by_cases same : Agrees p r s
    · obtain ⟨ep,fp,left,right⟩ := oriented hp hq p3 q3 root target formula unit same
        ((local_choice hq q3 rq sq).mpr (opp.mp same))
      exact ⟨⟨ep,fp⟩,Or.inl ⟨left,right⟩⟩
    · have swap : p*q=q*p := Nat.mul_comm ..
      obtain ⟨ep,fp,left,right⟩ := oriented hq hp q3 p3 (swap ▸ root) (swap ▸ target)
        (swap ▸ formula) (swap ▸ unit) (by tauto : Agrees q r s) ((local_choice hp p3 rp sp).mpr same)
      exact ⟨⟨ep,fp⟩,Or.inr ⟨left,right⟩⟩
  refine mem_hits.mpr ⟨pair,norms f,?_,both.2⟩
  rw [positiveNorms,mem_filter]
  exact ⟨mem_image_of_mem norms mem,both.1⟩

theorem rational_trillion (menu : Finset Recipe) (budget : menu.card ≤ 10^12)
    (small : ∀f∈menu, (norms f).1<2^5115 ∧ (norms f).2<2^5115) :
    2^1977*(rationalHits menu).card<eligible.card := by
  apply (Nat.mul_le_mul_left _ (card_le_card (rational_subset menu))).trans_lt
  apply trillion
  · rw [positiveNorms]
    exact (card_filter_le ..).trans (card_image_le.trans budget)
  · intro v mem
    rw [positiveNorms,mem_filter] at mem
    obtain ⟨image,pos⟩ := mem
    obtain ⟨f,hm,rfl⟩ := mem_image.mp image
    exact ⟨pos.1,pos.2,small f hm⟩

end Rational

end PrimeFactors.CubicFormulaMenuPopulation
