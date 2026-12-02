import PrimeFactors.FiniteRationalPrefixAmbiguity
import Mathlib.NumberTheory.PrimesCongruentOne

/-! # Two factor-ending patterns that first separate at one third

On a grid where three has an odd unit square root modulo twice the width,
the factor endings (1,3) and (s,s) have the same public product. For an
increasing sequence of prefix readings the first separating numerator is
exactly the ceiling of a third of the width. -/

namespace PrimeFactors.ThirdGridPrefixObstruction

open FiniteRationalPrefixAmbiguity JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit
  PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero from PrimeFactors.FiniteRationalPrefixAmbiguity

noncomputable def reading (N d j : ℕ) : ZMod 2 := characterSum N (j*N/d)

private theorem delta {p q a b d s : ℕ}
    (pp : p.Prime) (qp : q.Prime) (pq : p≠q) (ap : a.Prime) (bp : b.Prime) (ab : a≠b)
    (pm : p≡1 [MOD d*2]) (qm : q≡3 [MOD d*2]) (am : a≡s [MOD d*2])
    (bm : b≡s [MOD d*2]) (root : s*s≡3 [MOD d*2]) (j : ℕ) :
    reading (p*q) d j + (j/d : ℕ) + (j*3/d : ℕ) = reading (a*b) d j := by
  have prod : p*q≡a*b [MOD d*2] :=
    (show p*q≡3 [MOD d*2] by simpa only [one_mul] using pm.mul qm).trans ((am.mul bm).trans root).symm
  rw [reading,reading,raw_four_floors pp qp pq,raw_four_floors ap bp ab,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit pm,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit qm,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit am,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit bm,mul_one]
  linear_combination PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((j*s/d:ℕ):ZMod 2)

/-- Every earlier numerator gives the same parity. The limiting site itself
does distinguish the pair. -/
theorem first_split {p q a b d s : ℕ} (size : 3<d)
    (pp : p.Prime) (qp : q.Prime) (pq : p≠q) (ap : a.Prime) (bp : b.Prime) (ab : a≠b)
    (pm : p≡1 [MOD d*2]) (qm : q≡3 [MOD d*2]) (am : a≡s [MOD d*2])
    (bm : b≡s [MOD d*2]) (root : s*s≡3 [MOD d*2]) :
    let k := (d+2)/3
    (∀j<k, reading (p*q) d j = reading (a*b) d j) ∧ reading (p*q) d k ≠ reading (a*b) d k := by
  have h := delta pp qp pq ap bp ab pm qm am bm root
  let k := (d+2)/3
  have cap : k<d := by dsimp [k]; omega
  constructor
  · intro j early
    have under : j*3<d := by dsimp [k] at *; omega
    simpa only [Nat.div_eq_of_lt (by omega : j<d),Nat.div_eq_of_lt under,Nat.cast_zero,add_zero] using h j
  · have one : k*3/d=1 := Nat.div_eq_of_lt_le (by dsimp [k]; omega) (by dsimp [k]; omega)
    have changes := h k
    rw [Nat.div_eq_of_lt cap,one,Nat.cast_zero,Nat.cast_one,add_zero] at changes
    intro same
    rw [same] at changes
    exact one_ne_zero (add_eq_left.mp changes)

private theorem lift {m r : ℕ} [NeZero m] (unit : r.Coprime m) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p≡r [MOD m] := by
  obtain ⟨p,h,pp,pc⟩ := Nat.forall_exists_prime_gt_and_eq_mod (ZMod.unitOfCoprime r unit).isUnit B
  exact ⟨p,h,pp,(ZMod.natCast_eq_natCast_iff ..).mp (by simpa using pc)⟩

/-- For every suitable grid width the obstruction occurs for products of
distinct primes above any prescribed lower bound. -/
theorem realizations {d s : ℕ} (size : 3<d) (three : Nat.Coprime 3 (d*2))
    (unit : s.Coprime (d*2)) (root : s*s≡3 [MOD d*2]) (B : ℕ) :
    ∃ p q a b : ℕ, B<p ∧ p<q ∧ q<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡a*b [MOD d*2] ∧ (∀j<(d+2)/3, reading (p*q) d j = reading (a*b) d j) ∧
      reading (p*q) d ((d+2)/3) ≠ reading (a*b) d ((d+2)/3) := by
  letI : NeZero (d*2) := ⟨by omega⟩
  obtain ⟨p,pB,pp,pm⟩ := lift (Nat.coprime_one_left (d*2)) B
  obtain ⟨q,pq,qp,qm⟩ := lift three p
  obtain ⟨a,qa,ap,am⟩ := lift unit q
  obtain ⟨b,ab,bp,bm⟩ := lift unit a
  have prod : p*q≡3 [MOD d*2] := by simpa only [one_mul] using pm.mul qm
  exact ⟨p,q,a,b,pB,pq,qa,ab,pp,qp,ap,bp,prod.trans ((am.mul bm).trans root).symm,
    first_split size pp qp pq.ne ap bp ab.ne pm qm am bm root⟩

/-- Every prime width equal to one modulo twelve has the required unit
square root of three modulo twice the width. -/
theorem root_at_prime {d : ℕ} (prime : d.Prime) (class_one : d≡1 [MOD 12]) :
    3<d ∧ Nat.Coprime 3 (d*2) ∧ ∃ s : ℕ, s.Coprime (d*2) ∧ s*s≡3 [MOD d*2] := by
  have cl : d%12=1 := class_one
  have size := prime.one_lt
  have odd : Odd d := Nat.odd_iff.mpr (by omega)
  have cp : Nat.Coprime 3 (d*2) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes (by decide : Nat.Prime 3) prime).mpr (by omega),by decide⟩
  letI : Fact d.Prime := ⟨prime⟩
  have sym : jacobiSym (3:ℕ) d=1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide : Odd 3) (by omega : d%4=1),
      jacobiSym.mod_left,←Int.natCast_mod,show d%3=1 by omega]
    norm_num
  obtain ⟨v,hv⟩ := ZMod.isSquare_of_jacobiSym_eq_one sym
  let s := d+(d+1)*v.val
  have sm : s≡v.val [MOD d] := by simp [s,Nat.ModEq,Nat.add_mul]
  have so : Odd s := by
    dsimp [s]
    exact odd.add_even ((show Even (d+1) from Nat.even_iff.mpr (by omega)).mul_right _)
  have vr : v.val*v.val≡3 [MOD d] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_ofNat,Int.cast_ofNat] using hv.symm
  have sr := (sm.mul sm).trans vr
  have rt : s*s≡3 [MOD d*2] := (Nat.modEq_and_modEq_iff_modEq_mul odd.coprime_two_right).mp
    ⟨sr,show (s*s)%2=1 from Nat.odd_iff.mp (so.mul so)⟩
  have cu : (s*s).Coprime (d*2) := rt.gcd_eq.trans cp
  exact ⟨by omega,cp,s,(Nat.coprime_mul_iff_left.mp cu).1,rt⟩

/-- The first-split obstruction occurs on arbitrarily large prime grids
and on actual prime factors above any separate size bound. -/
theorem unbounded_grids (L B : ℕ) :
    ∃ d : ℕ, L<d ∧ d.Prime ∧ ∃ p q a b : ℕ, B<p ∧ p<q ∧ q<a ∧ a<b ∧
      p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧ p*q≡a*b [MOD d*2] ∧
      (∀j<(d+2)/3, reading (p*q) d j=reading (a*b) d j) ∧
      reading (p*q) d ((d+2)/3)≠reading (a*b) d ((d+2)/3) := by
  obtain ⟨d,prime,big,cong⟩ := Nat.exists_prime_gt_modEq_one L (by decide : 12≠0)
  obtain ⟨size,co,s,unit,root⟩ := root_at_prime prime cong
  exact ⟨d,big,prime,realizations size co unit root B⟩

/-- At width thirteen the first four positive readings agree. The fifth
distinguishes the equal endings from the pair congruent to one and three. -/
theorem example_thirteen :
    1537%26=731%26 ∧ (∀j<5, reading 1537 13 j=reading 731 13 j) ∧ reading 1537 13 5≠reading 731 13 5 := by
  refine ⟨by decide,?_⟩
  exact first_split (d:=13) (s:=17) (p:=53) (q:=29) (a:=17) (b:=43)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end PrimeFactors.ThirdGridPrefixObstruction
