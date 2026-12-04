import PrimeFactors.PascalMenuPrimePopulation
import PrimeFactors.PascalFiveClassChooser
import PrimeFactors.PascalReadingValueSet

/-! Average fraction of actual upper-box candidate primes surviving a residue test. -/
namespace PrimeFactors.PascalMenuPrimeCandidates
open Finset PascalMenuPrimePopulation
open PascalPrefixPopulation (P Q W)
open private PrimeFactors.PascalMenuPrimePopulation.mem_class PrimeFactors.PascalMenuPrimePopulation.unit_eq
  PrimeFactors.PascalMenuPrimePopulation.center PrimeFactors.PascalMenuPrimePopulation.center_pos
  PrimeFactors.PascalMenuPrimePopulation.eps PrimeFactors.PascalMenuPrimePopulation.loc
  PrimeFactors.PascalMenuPrimePopulation.factorClass_of_band from PrimeFactors.PascalMenuPrimePopulation
open private PrimeFactors.QuarticLocalPopulation.relative from PrimeFactors.QuarticLocalPopulation
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096
attribute [local irreducible] band pairs Finset.univ Fintype.card factorClass

/-- All candidate primes in the upper box whose unit class belongs to the allowed set. -/
noncomputable def candidates (A : Finset U) : Finset ℕ := A.biUnion (band (Q+8))

private theorem upper_mass (A : Finset U) :
    ((candidates A).card:ℝ)=∑u∈A,((band (Q+8) u).card:ℝ) := by
  unfold candidates
  rw [card_biUnion]
  · push_cast; rfl
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro q aq bq
    exact ne (PrimeFactors.PascalMenuPrimePopulation.unit_eq
      ((PrimeFactors.PascalMenuPrimePopulation.mem_class.mp aq).2.1.symm.trans
        (PrimeFactors.PascalMenuPrimePopulation.mem_class.mp bq).2.1))

/-- The denominator includes every prime in the upper box, with no residue condition. -/
theorem mem_all {q : ℕ} : q∈candidates univ ↔ q.Prime ∧ Q+8<q ∧ q≤Q+8+W := by
  simp only [candidates,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨qp,_,lo,hi⟩ := PrimeFactors.PascalMenuPrimePopulation.mem_class.mp h
    exact ⟨qp,lo,hi⟩
  · rintro ⟨qp,lo,hi⟩
    have big := (by decide +kernel : M≤Q+8).trans_lt lo
    have cop := qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)
    refine ⟨ZMod.unitOfCoprime q cop,PrimeFactors.PascalMenuPrimePopulation.mem_class.mpr ⟨qp,?_,lo,hi⟩⟩
    simp only [ZMod.coe_unitOfCoprime,ZMod.val_natCast]

/-- Testing the unit-class condition selects exactly the intended upper-box primes. -/
theorem mem_candidates {A : Finset U} {q : ℕ} :
    q∈candidates A ↔ q∈candidates univ ∧ factorClass q∈A := by
  simp only [candidates,mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨u,hu,hq⟩
    refine ⟨⟨u,hq⟩,?_⟩
    rwa [PrimeFactors.PascalMenuPrimePopulation.factorClass_of_band hq]
  · rintro ⟨⟨u,hq⟩,keep⟩
    rw [PrimeFactors.PascalMenuPrimePopulation.factorClass_of_band hq] at keep
    exact ⟨u,keep,hq⟩

/-- Inclusion of the true residue guarantees inclusion of the actual larger prime. -/
theorem true_survives (allowed : Cell→Finset U) (covers : ∀u : Cell,u.2∈allowed u)
    {p q : ℕ} (actual : (p,q)∈pairs univ) :
    q∈candidates (allowed (factorClass p,factorClass q)) := by
  obtain ⟨_,prime,_,_,lo,hi⟩ := PascalMenuPrimePopulation.mem_all.mp actual
  exact mem_candidates.mpr ⟨mem_all.mpr ⟨prime,lo,hi⟩,covers _⟩

/-- Fraction of the actual candidate primes in the upper box that survive. -/
noncomputable def primeFraction (A : Finset U) : ℝ := ((candidates A).card:ℝ)/(candidates univ).card

/-- Fraction of all unit classes admitted by the same test. -/
noncomputable def classFraction (A : Finset U) : ℝ := (A.card:ℝ)/Fintype.card U

/-- The prime and unit fractions agree to relative error 2^-240 for every set,
including sets selected from a source product or a supplied reading. -/
theorem candidate_bias (h : Estimates) (A : Finset U) :
    |primeFraction A-classFraction A|≤classFraction A/2^240 := by
  let c := PrimeFactors.PascalMenuPrimePopulation.center (Q+8)
  let e := PrimeFactors.PascalMenuPrimePopulation.eps
  have pos : 0<c := PrimeFactors.PascalMenuPrimePopulation.center_pos (Or.inr rfl)
  let w := fun u : U => ((band (Q+8) u).card:ℝ)
  let f := fun u : U => if u∈A then (1:ℝ) else 0
  have scale : (2:ℝ)^240*(1+e)≤(2^240+1)*(1-e) := by
    norm_num [e,PrimeFactors.PascalMenuPrimePopulation.eps]
  have result := PrimeFactors.QuarticLocalPopulation.relative w f
    (l:=(1-e)*c) (u:=(1+e)*c) (f:=(2:ℝ)^240)
    (mul_pos (by norm_num [e,PrimeFactors.PascalMenuPrimePopulation.eps]) pos) (by positivity)
    (by simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right scale pos.le)
    (fun u => PrimeFactors.PascalMenuPrimePopulation.loc h (Or.inr rfl) u)
    (fun u => by dsimp [f]; split_ifs <;> norm_num)
  simpa [primeFraction,classFraction,upper_mass,w,f] using result

private theorem mean_triangle (f g : Cell→ℝ) {d : ℝ}
    (pointwise : ∀u,|f u-g u|≤g u/d) :
    |uniformMean f-uniformMean g|≤uniformMean g/d := by
  unfold uniformMean
  rw [←sub_div,←sum_sub_distrib,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card Cell) : (0:ℝ)≤Fintype.card Cell)]
  have sum := (abs_sum_le_sum_abs (fun u => f u-g u) univ).trans
    (sum_le_sum (fun u _ => pointwise u))
  calc
    _ ≤ (∑ u,g u/d)/Fintype.card Cell := div_le_div_of_nonneg_right sum (Nat.cast_nonneg _)
    _ = _ := by simp only [←sum_div]; ring

/-- Mean surviving prime fraction, sampling an actual source product uniformly
and then an independent, uniformly chosen candidate prime from the upper box. -/
noncomputable def actualCandidateMean (allowed : Cell→Finset U) : ℝ :=
  actualMean (fun u => primeFraction (allowed u))

theorem over_pairs (allowed : Cell→Finset U) :
    actualCandidateMean allowed=
      (∑ z∈pairs univ,primeFraction (allowed (factorClass z.1,factorClass z.2)))/(pairs univ).card :=
  mean_over_pairs _

/-- The mean over the source products of the actual surviving prime fraction
differs from the uniform class model by relative error at most 2^-238. -/
theorem surviving_mean (h : Estimates) (allowed : Cell→Finset U) :
    let baseline := uniformMean (fun u => classFraction (allowed u))
    |actualCandidateMean allowed-baseline|≤baseline/2^238 := by
  let g := fun u : Cell => classFraction (allowed u)
  let f := fun u : Cell => primeFraction (allowed u)
  change |actualMean f-uniformMean g|≤uniformMean g/2^238
  have gpos (u : Cell) : 0≤g u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have fpos (u : Cell) : 0≤f u := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have expected : 0≤uniformMean g := div_nonneg
    (sum_nonneg (fun i _ => gpos i)) (Nat.cast_nonneg _)
  have first := mean_bias h f fpos
  have second := mean_triangle f g (fun u => candidate_bias h (allowed u))
  have gap := abs_sub_le (actualMean f) (uniformMean f) (uniformMean g)
  linarith only [gap,first,second,(abs_le.mp second).2,expected]

open PascalFiveClassChooser (Vec Local prime crt two)
open PascalReadingCurve (reading)

private noncomputable def localMatches (i : Fin 5) (a x : Local i) : Finset (Local i) :=
  univ.filter fun y => reading (a:ZMod (prime i)) y=reading (a:ZMod (prime i)) x

private theorem local_size (i : Fin 5) (a x : Local i) :
    (localMatches i a x).card=
      (PascalReadingValueSet.inputs (a:ZMod (prime i)) (reading (a:ZMod (prime i)) x)).card := by
  apply card_bij (fun (u : Local i) _ => (u:ZMod (prime i)))
  · intro u hu
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨u.ne_zero,mem_univ _⟩,(mem_filter.mp hu).2⟩
  · intro u _ v _ h
    exact Units.ext h
  · intro z hz
    obtain ⟨dom,matchLabel⟩ := mem_filter.mp hz
    let u := Units.mk0 z (mem_erase.mp dom).1
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,matchLabel⟩,rfl⟩

private noncomputable def pullback (i : Fin 5) (A : Finset (Local i)) : Finset U :=
  (univ.filter (fun v : Vec => v i∈A)).map crt.symm.toEquiv.toEmbedding

private theorem mem_pullback (i : Fin 5) (A : Finset (Local i)) (u : U) :
    u∈pullback i A ↔ crt u i∈A := by
  constructor
  · intro hit
    obtain ⟨v,hv,eq⟩ := mem_map.mp hit
    change crt.symm v=u at eq
    rw [←eq,crt.apply_symm_apply]
    exact (mem_filter.mp hv).2
  · intro hit
    exact mem_map.mpr ⟨crt u,mem_filter.mpr ⟨mem_univ _,hit⟩,crt.symm_apply_apply _⟩

private theorem fraction_pullback (i : Fin 5) (A : Finset (Local i)) :
    classFraction (pullback i A)=(A.card:ℝ)/(prime i-1:ℕ) := by
  have num : Fintype.card U=5322240 := (Fintype.card_congr crt.toEquiv).trans PascalFiveClassChooser.card_vec
  have m : ∀j : Fin 5,(5322240/(prime j-1))*(prime j-1)=5322240 := by decide +kernel
  have pos : ∀j : Fin 5,0<prime j-1 := by decide +kernel
  have eq : ((5322240/(prime i-1):ℕ):ℝ)*((prime i-1:ℕ):ℝ)=5322240 := by exact_mod_cast m i
  rw [classFraction,pullback,card_map,PascalFiveClassChooser.selected,num]
  push_cast only [Nat.cast_mul]
  apply (div_eq_div_iff (by norm_num) (Nat.cast_ne_zero.mpr (pos i).ne')).mpr
  rw [mul_assoc,eq]
  norm_num

/-- Select the observation prime using only twice the source product modulo M. -/
noncomputable def parameter (z : Cell) : Vec := crt (two*z.1*z.2)

/-- All full-modulus candidate classes matching the supplied reading at the chosen prime. -/
noncomputable def allowedReading (pick : Vec→Fin 5) (z : Cell) : Finset U :=
  let a := parameter z
  let i := pick a
  pullback i (localMatches i (a i) (crt z.2 i))

theorem mem_allowedReading (pick : Vec→Fin 5) (z : Cell) (v : U) :
    v∈allowedReading pick z ↔
      let a := parameter z
      let i := pick a
      reading (a i : ZMod (prime i)) (crt v i)=reading (a i : ZMod (prime i)) (crt z.2 i) := by
  simp only [allowedReading,mem_pullback,localMatches,mem_filter,mem_univ,true_and]

/-- Every local survivor has the same number of complementary CRT coordinates. -/
theorem reading_fraction (pick : Vec→Fin 5) (z : Cell) :
    classFraction (allowedReading pick z)=
      let a := parameter z
      let i := pick a
      ((PascalReadingValueSet.inputs (a i : ZMod (prime i))
        (reading (a i : ZMod (prime i)) (crt z.2 i))).card:ℝ)/(prime i-1:ℕ) := by
  simp only [allowedReading,fraction_pullback,local_size]

/-- The expected fraction of upper-box primes left by the chosen Pascal reading.
The uniform comparison uses the observed fiber size divided by its local unit count. -/
theorem reading_mean (h : Estimates) (pick : Vec→Fin 5) :
    let baseline := uniformMean fun z =>
      let a := parameter z
      let i := pick a
      ((PascalReadingValueSet.inputs (a i : ZMod (prime i))
        (reading (a i : ZMod (prime i)) (crt z.2 i))).card:ℝ)/(prime i-1:ℕ)
    |actualCandidateMean (allowedReading pick)-baseline|≤baseline/2^238 := by
  simpa only [reading_fraction] using surviving_mean h (allowedReading pick)

theorem true_reading_survives (pick : Vec→Fin 5) {p q : ℕ} (actual : (p,q)∈pairs univ) :
    q∈candidates (allowedReading pick (factorClass p,factorClass q)) :=
  true_survives _ (fun u => (mem_allowedReading pick u u.2).mpr rfl) actual

private theorem local_residue {n : ℕ} (h : n.Coprime M) (i : Fin 5) :
    (crt (factorClass n) i : ZMod (prime i))=(n:ZMod (prime i)) := by
  rw [factorClass,dif_pos h]
  exact PascalFiveClassChooser.crt_nat h i

/-- On an actual source product the proposed candidate test is exactly the
comparison with its supplied doubled Pascal reading, at the single public choice. -/
theorem uses_reading (pick : Vec→Fin 5) {p q q' : ℕ} (actual : (p,q)∈pairs univ)
    (eligible : q'∈candidates univ) :
    let z := (factorClass p,factorClass q)
    let i := pick (parameter z)
    q'∈candidates (allowedReading pick z) ↔
      reading (2*(p:ZMod (prime i))*q) (q':ZMod (prime i))=
        2*(FactorSumPascalCoefficient.raw (p*q):ZMod (prime i)) := by
  intro z i
  obtain ⟨pp,qp,pl,ph,ql,qh⟩ := PascalMenuPrimePopulation.mem_all.mp actual
  obtain ⟨q'p,q'l,_⟩ := mem_all.mp eligible
  have cop {n : ℕ} (primeN : n.Prime) (big : M<n) : n.Coprime M :=
    primeN.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)
  have cp := cop pp ((by decide +kernel : M≤P).trans_lt pl)
  have cq := cop qp ((by decide +kernel : M≤Q+8).trans_lt ql)
  have cq' := cop q'p ((by decide +kernel : M≤Q+8).trans_lt q'l)
  have sep := ph.trans (by decide +kernel : P+W≤Q+8)
  have lt := sep.trans_lt ql
  have bal := qh.trans_lt ((by decide +kernel : Q+8+W≤2*P).trans_lt (Nat.mul_lt_mul_of_pos_left pl (by decide)))
  have twoSmall := (by decide +kernel : 2≤P).trans_lt pl
  have rq := local_residue cq i
  have unit : (q:ZMod (prime i))≠0 := rq ▸ (crt (factorClass q) i).ne_zero
  have obs := PascalReadingCurve.actual pp qp lt (pp.odd_of_ne_two twoSmall.ne')
    (qp.odd_of_ne_two (twoSmall.trans lt).ne') bal unit
  have a : (parameter z i : ZMod (prime i))=2*(p:ZMod (prime i))*q := by
    change ((PascalFiveClassChooser.chart (factorClass p,factorClass q)).1 i : ZMod (prime i))=_
    rw [PascalFiveClassChooser.public_coordinate,local_residue cp,local_residue cq]
  rw [mem_candidates,and_iff_right eligible,mem_allowedReading]
  change (reading (parameter z i : ZMod (prime i)) (crt (factorClass q') i)=
    reading (parameter z i : ZMod (prime i)) (crt (factorClass q) i)) ↔ _
  rw [a,rq,local_residue cq',obs]

end PrimeFactors.PascalMenuPrimeCandidates
