import PrimeFactors.CubicHasseNodalOrderMenuScaled
import PrimeFactors.CubicHasseBooleanDifferences
import PrimeFactors.CubicHasseNodalDegree

/-! Supplied difference values at one uniform starting residue. -/
noncomputable section
namespace PrimeFactors.CubicHasseNodalOrderMenuReadings

open Polynomial Finset Function CubicHasseCoefficient CubicHasseGeneralPeak CubicHasseNodalOrderMenu
open CubicHasseNodalDegree (model)
open scoped Polynomial Classical
open private residual from PrimeFactors.CubicHasseBooleanDifferences
open private branch_data local_vanishing from PrimeFactors.CubicHasseGeneralPeak
open private transport from PrimeFactors.CubicHasseDegreeDecoder
open private residue_count from PrimeFactors.CubicHasseSeparation
open private value_dvd from PrimeFactors.CubicHasseContent

noncomputable def hits (N r : ℕ) [NeZero N] : Finset (ZMod N) := univ.filter fun c =>
  let z := (fwdDiff (1 : ℤ))^[r] (reading (model ℤ) N) (c.val : ℤ)
  1 < N.gcd z.natAbs ∧ N.gcd z.natAbs < N

private theorem many {p q h k d r : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=2*h+1)
    (hq : q=2*k+1) (ne : p≠q) (pq : p<2*q) (qp : q<2*p)
    (below : (localPoly (model ℤ) p q).degree < (r : WithBot ℕ))
    (degree : (localPoly (model ℤ) q p).degree = (d : WithBot ℕ))
    (fits : r≤d) (short : 4*(d-r)<q) : 3*(p*q) < 4*(hits (p*q) r).card := by
  let F:=model ℤ
  let P:=localPoly F q p
  let f:=reading F (p*q)
  have cubic : F.natDegree ≤ 3 := by unfold F model; compute_degree
  have ppos := (Fact.out : p.Prime).one_lt
  have qpos := (Fact.out : q.Prime).one_lt
  have non : P≠0 := by intro z;change P.degree = _ at degree; simp [z] at degree
  have nd : P.natDegree=d := (degree_eq_iff_natDegree_eq non).mp degree
  obtain ⟨rep, small, _⟩:=branch_data hq hp ne.symm pq F cubic
  rw [Nat.mul_comm q p] at rep
  change P.natDegree<q at small
  have lead : P.coeff d≠0 := by rw [←nd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr non
  obtain ⟨G, degG, leading, representation⟩ := residual P nd.le lead (by omega)
    (step:=1) one_ne_zero r fits
  have nonG : G≠0 := by intro z; simp [z] at leading
  have localReading (s : ℤ) : (((fwdDiff (1 : ℤ))^[r] f s : ℤ):ZMod q) = G.eval (s:ZMod q) := by
    rw [transport _ (fun x : ZMod q=>P.eval x) rep,representation]
  let good := univ.filter fun t:ZMod q => G.eval t ≠ 0
  have roots : (univ.filter fun t:ZMod q => G.eval t=0).card ≤ G.natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht; exact (mem_roots nonG).mpr (mem_filter.mp ht).2
  have all := filter_card_add_filter_neg_card_eq_card (s:=univ) (fun t:ZMod q=>G.eval t=0)
  rw [card_univ,ZMod.card] at all
  have enough : 3*q < 4*good.card := by change _ + good.card = q at all; omega
  let co := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne
  have count := residue_count co good
  have subset : (univ.filter fun c:ZMod (p*q)=>(c.val:ZMod q)∈good) ⊆ hits (p*q) r := by
    intro c hc
    let z := (fwdDiff (1:ℤ))^[r] f (c.val:ℤ)
    have left : p∣z.natAbs := (local_vanishing hp hq ne qp F cubic (c.val:ℤ) below.le).mpr below
    have g := (mem_filter.mp (mem_filter.mp hc).2).2
    have right : ¬q∣z.natAbs := by
      intro divides
      have zero := (value_dvd z).mp divides
      change (((fwdDiff (1 : ℤ))^[r] f (c.val:ℤ) : ℤ):ZMod q)=0 at zero
      rw [localReading,Int.cast_natCast] at zero
      exact g zero
    have eq : (p*q).gcd z.natAbs=p := by
      rw [Nat.mul_comm]; exact Nat.gcd_mul_of_coprime_of_dvd ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr right) left
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change 1<(p*q).gcd z.natAbs ∧ (p*q).gcd z.natAbs<p*q
    rw [eq]; exact ⟨ppos, by nlinarith⟩
  have bound := card_le_card subset
  rw [count] at bound
  nlinarith [Nat.mul_lt_mul_of_pos_left enough (by omega : 0<p)]

/-- The arithmetic separation certificate guarantees the success fraction for
actual numeric differences at this order. -/
theorem at_separating {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) (sep : Separates p q r) : 3*(p*q) < 4*(hits (p*q) r).card := by
  obtain ⟨atP,atQ⟩ := CubicHasseNodalDegree.local_orders po qo lt band
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  rcases sep with ⟨low,fit,small⟩ | ⟨low,fit,small⟩
  · apply many hp hq lt.ne (by omega) band _ atQ fit small
    rw [atP];exact WithBot.coe_lt_coe.mpr low
  · have changeProduct {N M : ℕ} [NeZero N] [NeZero M] (eq : N=M) :
        (3*N < 4*(hits N r).card) ↔ (3*M < 4*(hits M r).card) := by subst M; rfl
    apply (changeProduct (Nat.mul_comm p q)).2
    apply many hq hp lt.ne.symm band (by omega) _ atP fit small
    rw [atQ];exact WithBot.coe_lt_coe.mpr low

/-- Outside the exact tie, at least one publicly scheduled order gives a
proper gcd on more than three quarters of the composite starting residues. -/
theorem coverage {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (lt : p<q) (band : q<2*p) :
    2*q=3*p+1 ∨ ∃r∈menu (p*q), 3*(p*q) < 4*(hits (p*q) r).card := by
  rcases covers po qo lt band with tie | ⟨r, mem, sep⟩
  · exact Or.inl tie
  · exact Or.inr ⟨r,mem,at_separating po qo lt band sep⟩

/-- The quadratic precheck or a list of at most 184 supplied orders, with
the uniform-start success bound on the latter branch. -/
theorem full_width {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (low:2^1023≤p)
    (high:p*q<2^2048) (lt:p<q) (band:q<2*p) :
    let orders := CubicHasseNodalOrderMenuScaled.scaledMenu (p*q) (2^510)
    (CubicHasseNodalOrderMenuScaled.weightedHit (p*q) ∨ ∃r∈orders, 3*(p*q) < 4*(hits (p*q) r).card) ∧
      orders.card ≤ 184 := by
  have pp := (Fact.out : p.Prime)
  have qp := (Fact.out : q.Prime)
  obtain ⟨hit | ⟨r,mem,sep⟩,card⟩ := CubicHasseNodalOrderMenuScaled.full_width pp qp low high lt band
  · exact ⟨Or.inl hit,card⟩
  · exact ⟨Or.inr ⟨r,mem,at_separating (pp.odd_of_ne_two (by omega)) (qp.odd_of_ne_two (by omega)) lt band sep⟩,card⟩

end PrimeFactors.CubicHasseNodalOrderMenuReadings
