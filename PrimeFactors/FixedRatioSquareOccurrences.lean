import PrimeFactors.FixedRatioPrimePartnerCap
import PrimeFactors.QuotientStripInitialSquares
import PrimeFactors.ShiftedEndpointPopulation

/-!
# Every square in the fixed 3:2 trace interval

If a real factor pair has ratio strictly between 1 and 9/4, its 3:2 trace
is below five times the square root of its product. For ordered primes
within a factor of two, that threshold separates the 3:2 sum from every
other allocation of the multiplier six. Consequently the previously
counted genuine-sum occurrences describe every successful square in the
fixed prime-pair experiment.
-/

namespace PrimeFactors.FixedRatioSquareOccurrences

open Finset MixedPrefixSample QuotientStripFixedRationalPrimeBand
open QuotientStripTraceWidth QuotientStripTraceWitnesses QuotientStripAdaptiveTrace
open QuotientStripFixedRationalMirror (occurrences)
open private PrimeFactors.QuotientStripFixedRationalMirror.nonzero_live from
  PrimeFactors.QuotientStripFixedRationalMirror
open private PrimeFactors.QuotientStripInitialSquares.coordinates from
  PrimeFactors.QuotientStripInitialSquares
open scoped Classical
attribute [local irreducible] primes eligible occurrences
set_option exponentiation.threshold 4096

/-- The threshold applies throughout any closed ratio interval inside (1, 9/4). -/
theorem live_bounds {K lo hi : ℝ} {z : ℤ} (kp : 0<K) (l : 1<lo) (order : lo≤hi)
    (h : hi<9/4) (mem : z∈liveLabels K lo hi 3 2) : 0<z ∧ (z:ℝ)^2<25*K^2 := by
  obtain ⟨x,_,xp,tr,rat⟩ := realizes_live kp l.le order mem
  let y := K^2/x
  have xy : x*y=K^2 := by dsimp [y]; field_simp
  have eqn : K^2/x^2=y/x := by dsimp [y]; rw [div_div,pow_two x]
  rw [eqn] at rat
  have left := (lt_div_iff₀ xp).mp (l.trans_le rat.1)
  have right := (div_lt_iff₀ xp).mp (rat.2.trans_lt h)
  have lt : 0<(y-x)*(9*x-4*y) := mul_pos (by linarith only [left]) (by linarith only [right])
  have val : 3*x+2*y=z := by
    unfold trace at tr
    dsimp [y]; norm_num at tr; rwa [mul_div_assoc] at tr
  have yp : 0<y := by dsimp [y]; positivity
  refine ⟨by exact_mod_cast (show 0<(z:ℝ) by rw [←val]; positivity),?_⟩
  rw [←val,←xy]
  nlinarith only [lt]

/-- Among all square discriminants of multiplier six below 25N in squared
trace, the only sum possible is 3p+2q. The size assumption excludes the
trivial possibility that both primes divide the same coordinate. -/
theorem isolated {p q : ℕ} {z : ℤ} (pp : p.Prime) (qp : q.Prime) (order : p<q)
    (balance : q≤2*p) (size : 25≤p*q) (zp : 0<z) (low : z^2<25*(p*q:ℕ))
    (sq : IsSquare (z^2-24*(p*q:ℕ))) : z=((3*p+2*q:ℕ):ℤ) := by
  have target : IsSquare (z^2-4*(6*(p*q):ℕ)) := by
    convert sq using 1
    push_cast
    ring
  obtain ⟨x,y,prod,sum⟩ := PrimeFactors.QuotientStripInitialSquares.coordinates zp target
  have prodPos : 0<x*y := prod ▸ Nat.mul_pos (by decide) (Nat.mul_pos pp.pos qp.pos)
  have xp := Nat.pos_of_mul_pos_right prodPos
  have yp := Nat.pos_of_mul_pos_left prodPos
  have large : (25:ℤ)≤(p*q:ℕ) := by exact_mod_cast size
  have small : z<((p*q:ℕ):ℤ) := by
    by_contra! bad
    have comp := mul_le_mul (large.trans bad) bad (by positivity : (0:ℤ)≤(p*q:ℕ)) (by omega : 0≤z)
    nlinarith only [comp,low]
  have cap : x+y<p*q := by exact_mod_cast sum.trans_lt small
  have nontrivial : 1<(p*q).gcd x := by
    have gp := Nat.gcd_pos_of_pos_right (p*q) xp
    by_contra! one
    have cop : (p*q).Coprime x := by change (p*q).gcd x=1; omega
    have divides : p*q∣x*y := prod ▸ dvd_mul_left _ _
    exact (Nat.not_dvd_of_pos_of_lt yp (by omega : y<p*q)) (cop.dvd_of_dvd_mul_left divides)
  have proper := (Nat.le_of_dvd xp (Nat.gcd_dvd_right (p*q) x)).trans_lt (by omega : x<p*q)
  obtain ⟨b,a,mult,lab⟩ := ShiftedEndpointPopulation.allocation pp qp order.ne prod nontrivial proper
  have six : a*b=6 := (Nat.mul_comm a b).trans mult.symm
  have opts : (a,b)∈Nat.divisorsAntidiagonal 6 := Nat.mem_divisorsAntidiagonal.mpr ⟨six,by decide⟩
  have choices : ∀ s∈Nat.divisorsAntidiagonal 6,
      s=(3,2) ∨ s=(2,3) ∨ s=(6,1) ∨ s=(1,6) := by decide
  rcases choices _ opts with h|h|h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [←sum,lab]
  all_goals
    have upper : 2*p+3*q≤x+y := by
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      omega
    have le : 2*(p:ℤ)+3*q≤z := by rw [←sum]; exact_mod_cast upper
    have nonneg : 0≤((q:ℤ)-p)*(9*q-4*p) := by
      have ord : (p:ℤ)≤q := by exact_mod_cast order.le
      exact mul_nonneg (by linarith only [ord]) (by linarith only [ord,Int.natCast_nonneg p])
    have sqLe := mul_self_le_mul_self (by positivity : (0:ℤ)≤2*(p:ℤ)+3*q) le
    push_cast at low
    nlinarith only [low,sqLe,nonneg]

/-- The square implication holds for any interval inside (1,9/4), using
the public product to define the real trace enclosure. -/
theorem unique_square {p q : ℕ} {z : ℤ} {lo hi : ℝ} (pp : p.Prime) (qp : q.Prime)
    (order : p<q) (balance : q≤2*p) (size : 25≤p*q) (l : 1<lo) (ord : lo≤hi)
    (h : hi<9/4) (m : z∈enclosure (Real.sqrt (p*q:ℕ)) lo hi 3 2)
    (sq : IsSquare (z^2-24*(p*q:ℕ))) : z=((3*p+2*q:ℕ):ℤ) := by
  have nz : z≠0 := by
    rintro rfl
    obtain ⟨d,hd⟩ := sq
    have pos : (0:ℤ)<(p*q:ℕ) := by exact_mod_cast Nat.mul_pos pp.pos qp.pos
    nlinarith only [hd,sq_nonneg d,pos]
  obtain ⟨zp,b⟩ := live_bounds (K:=Real.sqrt (p*q:ℕ)) (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos pp.pos qp.pos))
    l ord h (PrimeFactors.QuotientStripFixedRationalMirror.nonzero_live nz m)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at b
  exact isolated pp qp order balance size zp (by exact_mod_cast b) sq

/-- Any signed integer label passing the square test in the published band. -/
noncomputable def squarePairs : Finset (ℕ×ℕ) := eligible.filter fun t =>
  ∃ z∈labels (t.1*t.2) 15, IsSquare (z^2-24*(t.1*t.2:ℕ))

theorem squarePairs_eq : squarePairs=occurrences := by
  ext ⟨p,q⟩
  rw [squarePairs,QuotientStripFixedRationalMirror.occurrences,mem_filter,mem_filter]
  constructor
  · rintro ⟨el,z,mem,sq⟩
    refine ⟨el,?_⟩
    rw [eligible,sample,mem_filter] at el
    obtain ⟨pm,qm,_,size,_⟩ := MixedPrefixSample.mem_ordered.mp el.1
    rw [primes,mem_filter,mem_Ico] at pm qm
    have bal : q≤2*p := by omega
    have big : 25≤p*q := (by decide +kernel : 25≤2*X^2).trans size
    obtain rfl := unique_square pm.2 qm.2 el.2 bal big (by norm_num [radius])
      (by norm_num [radius]) (by norm_num [radius]) mem sq
    exact mem
  · rintro ⟨el,lab⟩
    exact ⟨el,_,lab,3*(p:ℤ)-2*q,by push_cast; ring⟩

/-- Unconditional upper bound on the fraction of eligible prime pairs
yielding any square hit on the fixed row. -/
theorem rare : 2^487*squarePairs.card<eligible.card := by
  rw [squarePairs_eq]
  exact FixedRatioPrimePartnerCap.elementary.1

theorem rare_bt (bt : WeightedCrowdingEstimates.BrunTitchmarsh) :
    2^491*squarePairs.card<eligible.card := by
  rw [squarePairs_eq]
  exact (FixedRatioPrimePartnerCap.brun_titchmarsh bt).1

end PrimeFactors.FixedRatioSquareOccurrences
