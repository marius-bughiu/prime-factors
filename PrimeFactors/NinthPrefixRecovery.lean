import PrimeFactors.NinthPrefixNormalization
import PrimeFactors.NinthPrefixRefinement

/-! # The sharp limiting endpoint for the fifth signed-sum bit

At denominator H = 64·2^k, the first floor(H/9)+1 numerators determine
the oriented sum modulo 32. The last endpoint approaches 1/9 from above. -/

namespace PrimeFactors.NinthPrefixRecovery

open NinthPrefixRefinement JacobiEighthParity

private theorem align {k p q a b : ℕ} (po : Odd p) (qo : Odd q) (ao : Odd a) (bo : Odd b)
    (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈menu k,raw (width k) p q j=raw (width k) a b j)
    (pRep : Represents 64 p q 1 9) (aRep : Represents 64 a b 3 3) : False := by
  let H:=width k
  have pos : 0<H := by dsimp [H,width]; positivity
  have md : 64∣H := dvd_mul_right ..
  have cop {t : ℕ} (odd : Odd t) : H.Coprime t := by
    have e : H=2^(6+k) := by dsimp [H,width]; rw [pow_add]; rfl
    rw [e]
    exact ((Nat.coprime_two_right.mpr odd).pow_right (6+k)).symm
  obtain ⟨p',q',pc,qc,prod1,raw1⟩:=NinthPrefixNormalization.normalize pos md (cop po) (cop qo)
    (by decide : 0<1) (by decide) (by decide : 0<9) (by decide) pRep
  obtain ⟨a',b',ac,bc,prod2,raw2⟩:=NinthPrefixNormalization.normalize pos md (cop ao) (cop bo)
    (by decide : 0<3) (by decide) (by decide : 0<3) (by decide) aRep
  apply normalized_sparse k p' q' a' b' ⟨pc,qc,ac,bc⟩ ((prod1.trans prod).trans prod2.symm)
  intro j hj
  exact ((raw1 j).trans (same j hj)).trans (raw2 j).symm

/-- Equality of the scheduled raw readings and the public product remainder
forces the same signed-sum residue, with no assumption on prime sizes. -/
theorem determines {k p q a b : ℕ} (one : (p*q)%8=1)
    (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈menu k,raw (width k) p q j=raw (width k) a b j) :
    oriented (p+q)=oriented (a+b) := by
  have md : 64∣width k := dvd_mul_right ..
  have prod64:=prod.of_dvd md
  have one' : (a*b)%8=1 := Eq.trans (prod64.of_dvd (by decide : 8∣64)).symm one
  obtain ⟨po,qo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (p*q)%2=1 by omega))
  obtain ⟨ao,bo⟩:=Nat.odd_mul.mp (Nat.odd_iff.mpr (show (a*b)%2=1 by omega))
  have reduced := base_readings k p q a b same
  by_contra different
  obtain ⟨pRep,aRep⟩|⟨aRep,pRep⟩:=base_sparse one prod64 reduced different
  · exact align po qo ao bo prod same pRep aRep
  · exact align ao bo po qo prod.symm (fun j hj=>(same j hj).symm) aRep pRep

/-- The observations here are parities of actual integer Jacobi sums. -/
theorem measured {k p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (one : (p*q)%8=1)
    (prod : p*q≡a*b [MOD width k])
    (same : ∀ j∈menu k,(characterSum (p*q) (j*(p*q)/width k):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/width k):ZMod 2)) : oriented (p+q)=oriented (a+b) := by
  apply determines one prod
  intro j hj
  have size : 64≤width k := by dsimp [width]; have:=Nat.two_pow_pos k; omega
  have bound := menu_bound k hj
  have proper : j<width k := by omega
  have eq:=same j hj
  rw [TripledDyadicPrefix.actual pp qp pq proper,TripledDyadicPrefix.actual ap bp ab proper] at eq
  have mod:=(ZMod.natCast_eq_natCast_iff ..).mp eq
  change TripledDyadicPrefix.raw j (width k) p q % 2 = TripledDyadicPrefix.raw j (width k) a b % 2 at mod
  simpa only [raw,TripledDyadicPrefix.raw,Nat.mod_mod] using mod

/-- For each positive error 1/r, some finite grid stops strictly between
1/9 and 1/9+1/r. The inequality is written without rational division. -/
theorem within (r : ℕ) (_positive : 0<r) :
    ∃ k, width k<9*(width k/9+1) ∧ 9*r*(width k/9+1)<(r+9)*width k := by
  refine ⟨r,by omega,?_⟩
  have gt : r<width r := by dsimp [width]; have h:=Nat.lt_two_pow_self (n:=r); omega
  have cost : 9*(width r/9+1)≤width r+9 := by omega
  nlinarith only [Nat.mul_le_mul_left r cost,gt]

end PrimeFactors.NinthPrefixRecovery
