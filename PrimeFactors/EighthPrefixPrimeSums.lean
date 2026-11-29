import PrimeFactors.FiniteRationalPrefixAmbiguity
import PrimeFactors.DelayedGridSeparation

/-! # Distinct sum residues above an identical first eighth of the grid

Match two residue patterns to a common product modulo 16D². Their two
sums agree below the top half-period bit but differ in that bit, even
when the common sum sign modulo eight is supplied. Dirichlet's theorem
realizes these modular examples with four arbitrarily large primes. -/

namespace PrimeFactors.EighthPrefixPrimeSums

open JacobiResidueLift DyadicParityLaneCollapse

def modulus (D : ℕ) := 16*D^2
def first (D : ℕ) := (1+D,1+7*D)
def second (D : ℕ) := (1+3*D,1+5*D+8*D^2)

theorem products {D : ℕ} (div : 16∣D) :
    (first D).1*(first D).2 ≡ (second D).1*(second D).2 [MOD modulus D] := by
  obtain ⟨k,hk⟩:=div
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  refine ⟨1+24*(k:ℤ),?_⟩
  dsimp [first,second,modulus]
  rw [hk]
  push_cast
  ring

theorem sum_change (D : ℕ) :
    (second D).1+(second D).2 = (first D).1+(first D).2+8*D^2 := by
  dsimp [first,second]; ring

/-- The two allowed signed sums differ, and the difference survives even
after identifying a sum with its additive inverse. -/
theorem distinct_sums {D : ℕ} (pos : 0<D) :
    let a:=(first D).1+(first D).2
    let b:=(second D).1+(second D).2
    ¬a≡b [MOD modulus D] ∧ ¬(a+b)≡0 [MOD modulus D] ∧ a%8=2 ∧ b%8=2 := by
  dsimp only
  have big : 0<8*D^2:=by positivity
  have m : modulus D=2*(8*D^2):=by dsimp [modulus]; ring
  have aa : ((first D).1+(first D).2)%8=2 := by dsimp [first]; omega
  have bb : ((second D).1+(second D).2)%8=2 := by rw [sum_change]; omega
  refine ⟨?_,?_,aa,bb⟩
  · intro same
    rw [sum_change] at same
    let A:=(first D).1+(first D).2
    have z : 8*D^2≡0 [MOD modulus D] := Nat.ModEq.add_left_cancel' A
      (show A+8*D^2≡A+0 [MOD modulus D] by simpa [A] using same.symm)
    have le:=Nat.le_of_dvd big (Nat.modEq_zero_iff_dvd.mp z)
    omega
  · intro eq
    have eight : 8∣modulus D := ⟨2*D^2,by dsimp [modulus]; ring⟩
    have low:=eq.of_dvd eight
    change (_+_)%8=0 at low
    rw [Nat.add_mod,aa,bb] at low
    contradiction

private theorem primes {D : ℕ} (pos : 0<D) (div : 16∣D) (a b B : ℕ) :
    ∃ p q,B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧
      p≡1+D*a [MOD modulus D] ∧ q≡1+D*b [MOD modulus D] := by
  letI : NeZero (modulus D):=⟨by dsimp [modulus]; positivity⟩
  have unit (k : ℕ) : IsUnit ((1+D*k:ℕ):ZMod (modulus D)) := by
    apply (ZMod.isUnit_iff_coprime ..).mpr
    have cp : (1+D*k).Coprime D := (Nat.coprime_add_mul_left_left ..).mpr (Nat.coprime_one_left D)
    exact (cp.of_dvd_right div).mul_right (cp.pow_right 2)
  obtain ⟨p,gt,pp,pa⟩:=Nat.forall_exists_prime_gt_and_eq_mod (unit a) B
  obtain ⟨q,lt,qp,qb⟩:=Nat.forall_exists_prime_gt_and_eq_mod (unit b) p
  exact ⟨p,q,gt,lt,pp,qp,(ZMod.natCast_eq_natCast_iff ..).mp pa,(ZMod.natCast_eq_natCast_iff ..).mp qb⟩

/-- Each size bound admits a pair of honest prime products in these two
patterns, with every factor larger than the bound. -/
theorem realize {D : ℕ} (pos : 0<D) (div : 16∣D) (B : ℕ) :
    ∃ p q a b, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p≡(first D).1 [MOD modulus D] ∧ q≡(first D).2 [MOD modulus D] ∧
      a≡(second D).1 [MOD modulus D] ∧ b≡(second D).2 [MOD modulus D] := by
  obtain ⟨p,q,bp,pq,pp,qp,pe,qe⟩:=primes pos div 1 7 B
  obtain ⟨a,b,ba,ab,ap,bb,ae,be⟩:=primes pos div 3 (5+8*D) B
  refine ⟨p,q,a,b,bp,pq,ba,ab,pp,qp,ap,bb,?_,?_,?_,?_⟩
  · simpa [first] using pe
  · simpa [first,Nat.mul_comm] using qe
  · simpa [second,Nat.mul_comm] using ae
  · convert be using 1
    dsimp [second]
    ring


open JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from
  PrimeFactors.FiniteRationalPrefixAmbiguity

/-- Parity of the inclusive prefix at the indicated numerator and denominator. -/
noncomputable def parity (N L j : ℕ) : ZMod 2 := (characterSum N (j*N/L):ZMod 2)

private theorem grid_parity {p q D a j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pe : p≡DelayedGridSeparation.factor D a [MOD (8*D)*2])
    (qe : q≡DelayedGridSeparation.factor D (8-a) [MOD (8*D)*2]) (short : j<8*D) :
    parity (p*q) (8*D) j=(DelayedGridSeparation.raw D a j : ZMod 2) := by
  rw [parity,FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (pe.mul qe),
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit pe,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit qe,Nat.div_eq_of_lt short]
  simp only [DelayedGridSeparation.raw,threeFloors,ZMod.natCast_mod,Nat.cast_add,
    Nat.cast_zero,add_zero,CharTwo.sub_eq_add]

/-- Even knowing the common sum sign modulo eight and the public product
modulo 16D², every numerator through D can leave two different sum residues.
At D+1 the first different binary reading actually occurs. -/
theorem first_eighth {D : ℕ} (pos : 0<D) (div : 16∣D) (B : ℕ) :
    let M:=modulus D
    ∃ p q a b, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡a*b [MOD M] ∧ (p+q)%8=2 ∧ (a+b)%8=2 ∧
      a+b≡p+q+8*D^2 [MOD M] ∧ ¬p+q≡a+b [MOD M] ∧ ¬(p+q+(a+b))≡0 [MOD M] ∧
      (∀ j≤D,parity (p*q) (8*D) j=parity (a*b) (8*D) j) ∧
        parity (p*q) (8*D) (D+1)≠parity (a*b) (8*D) (D+1) := by
  obtain ⟨p,q,a,b,bp,pq,ba,ab,pp,qp,ap,bb,pe,qe,ae,be⟩:=realize pos div B
  have twoL : 8*D*2 ∣ modulus D := ⟨D,by dsimp [modulus]; ring⟩
  have eight : 8∣modulus D:=⟨2*D^2,by dsimp [modulus]; ring⟩
  have hbe : (second D).2≡DelayedGridSeparation.factor D (8-3) [MOD 8*D*2] := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.modEq_iff_dvd]
    obtain ⟨k,hk⟩:=div
    refine ⟨-(8*(k:ℤ)),?_⟩
    dsimp [second,DelayedGridSeparation.factor]
    rw [hk]; push_cast; ring
  have pe' : p≡DelayedGridSeparation.factor D 1 [MOD 8*D*2] := by simpa [first,DelayedGridSeparation.factor] using pe.of_dvd twoL
  have qe' : q≡DelayedGridSeparation.factor D (8-1) [MOD 8*D*2] := qe.of_dvd twoL
  have ae' : a≡DelayedGridSeparation.factor D 3 [MOD 8*D*2] := ae.of_dvd twoL
  have be':=(be.of_dvd twoL).trans hbe
  have faithful1 (j : ℕ) (jl : j<8*D) := grid_parity pp qp pq.ne pe' qe' jl
  have faithful3 (j : ℕ) (jl : j<8*D) := grid_parity ap bb ab.ne ae' be' jl
  have sa:=pe.add qe
  have sb:=ae.add be
  obtain ⟨diff,opp,asig,bsig⟩:=distinct_sums pos
  have align : a+b≡p+q+8*D^2 [MOD modulus D] := by
    rw [sum_change] at sb
    exact sb.trans (sa.add_right _).symm
  refine ⟨p,q,a,b,bp,pq,ba,ab,pp,qp,ap,bb,((pe.mul qe).trans (products div)).trans (ae.mul be).symm,
    Eq.trans (sa.of_dvd eight) asig,Eq.trans (sb.of_dvd eight) bsig,align,
    fun h=>diff ((sa.symm.trans h).trans sb),fun h=>opp ((sa.add sb).symm.trans h),?_,?_⟩
  · intro j jl
    have small : j<8*D:=by omega
    rw [faithful1 j small,faithful3 j small]
    exact congrArg (Nat.cast : ℕ→ZMod 2) ((DelayedGridSeparation.first_menus pos div).2.2.2.2 j (by omega) trivial)
  · have small : D+1<8*D:=by omega
    rw [faithful1 _ small,faithful3 _ small]
    intro hit
    have e:=(ZMod.natCast_eq_natCast_iff ..).mp hit
    exact (DelayedGridSeparation.first_menus pos div).2.2.2.1
      (by simpa only [Nat.ModEq,DelayedGridSeparation.raw,Nat.mod_mod] using e)

end PrimeFactors.EighthPrefixPrimeSums
