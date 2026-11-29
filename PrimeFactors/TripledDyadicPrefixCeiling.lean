import PrimeFactors.DyadicPrefixSumCeiling

/-! # Matching the first and third numerators at all finite dyadic depths

The small prime pairs (3,59) and (13,53) already share two exact XORs.
Congruence lifting preserves both XORs of the representative pairs. -/

namespace PrimeFactors.TripledDyadicPrefixCeiling

open JacobiEighthParity
open private PrimeFactors.DyadicPrefixSumCeiling.prime_pair PrimeFactors.DyadicPrefixSumCeiling.xor_congr
  PrimeFactors.DyadicPrefixSumCeiling.digit from PrimeFactors.DyadicPrefixSumCeiling
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

private theorem aligned (x y u v c k : ℕ) (gap : u*v=x*y+512) (mid : u+v=2*c)
    (odd : c%2=1) : ∃ t, (u+256*t)*(v+256*t)≡x*y [MOD 2^(k+9)] := by
  obtain ⟨t,z,eq⟩:=DyadicPrefixSumCeiling.lift_quadratic 1 c 128 odd (by decide) k
  refine ⟨t,?_⟩
  have expanded : (u+256*t)*(v+256*t)=x*y+512*(1+c*t+128*t^2) := by
    rw [show (u+256*t)*(v+256*t)=u*v+256*t*(u+v)+65536*t^2 by ring,gap,mid]
    ring
  rw [expanded,eq,pow_add]
  change x*y+512*(2^k*z)≡x*y [MOD 2^k*512]
  rw [show 512*(2^k*z)=2^k*512*z by ring]
  simp [Nat.ModEq]

private theorem common (u v t j : ℕ) (ul : j*u<256) (vl : j*v<256) :
    ((j*(u+256*t)) ^^^ (j*(v+256*t)))=(j*u) ^^^ (j*v) := by
  rw [show j*(u+256*t)=j*u+256*(j*t) by ring, show j*(v+256*t)=j*v+256*(j*t) by ring]
  exact DyadicPrefixSumCeiling.common_high_xor (h:=8) ul vl (j*t)

private theorem profiles {p q a b m : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p≠q)
    (ap : a.Prime) (bp : b.Prime) (ab : a≠b) (prod : p*q≡a*b [MOD 2^m]) (j : ℕ)
    (xr : ((j*p) ^^^ (j*q)) ≡ ((j*a) ^^^ (j*b)) [MOD 2^m]) (i : ℕ) (lt : i<m) :
    (characterSum (p*q) (j*(p*q)/2^i):ZMod 2)=(characterSum (a*b) (j*(a*b)/2^i):ZMod 2) := by
  have sub : 2^i*2∣2^m := pow_dvd_pow 2 (by omega : i+1≤m)
  have num:=PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (prod.of_dvd sub) j
  have xe:=PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (xr.of_dvd sub) 1
  simp only [one_mul] at xe
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
    FiniteRationalPrefixAmbiguity.raw_four_floors ap bp ab,num]
  simp only [CharTwo.sub_eq_add]
  rw [add_assoc _ _ ((j*q/2^i:ℕ):ZMod 2),add_assoc _ _ ((j*b/2^i:ℕ):ZMod 2),
    PrimeFactors.DyadicPrefixSumCeiling.digit (j*p) (j*q) i,
    PrimeFactors.DyadicPrefixSumCeiling.digit (j*a) (j*b) i,xe]

/-- Prime products agreeing in a specified public residue and both complete
prefix lists to depth `k+8`, with the indicated unsigned sums modulo 256. -/
def Matching (k B N S T : ℕ) : Prop :=
  let M:=2^(k+9)
  ∃ p q a b, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
    p*q≡N [MOD M] ∧ a*b≡N [MOD M] ∧ (p+q)%256=S ∧ (a+b)%256=T ∧
    ∀ j, (j=1 ∨ j=3) → ∀ i<k+9, (characterSum (p*q) (j*(p*q)/2^i):ZMod 2)=
      (characterSum (a*b) (j*(a*b)/2^i):ZMod 2)

/-- Matching small-residue XORs lift simultaneously for both numerators. -/
theorem family (x y u v c k B : ℕ) (ox : Odd x) (oy : Odd y) (ou : Odd u) (ov : Odd v)
    (ul : 3*u<256) (vl : 3*v<256) (gap : u*v=x*y+512) (mid : u+v=2*c) (odd : c%2=1)
    (base : ∀ j : ℕ, (j=1 ∨ j=3) → ((j*u) ^^^ (j*v))=(j*x) ^^^ (j*y)) :
    Matching k B (x*y) ((x+y)%256) ((u+v)%256) := by
  obtain ⟨t,eq⟩:=aligned x y u v c k gap mid odd
  have lifted (a : ℕ) (o : Odd a) : Odd (a+256*t) := Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp o; omega)
  obtain ⟨p,q,gt,pq,pp,qp,pc,qc⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair (k+9) B x y ox oy
  obtain ⟨a,b,at',ab,ap,bp,ac,bc⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair (k+9) B _ _ (lifted u ou) (lifted v ov)
  have first:=pc.mul qc
  have second:=(ac.mul bc).trans eq
  have div : 256∣2^(k+9) := pow_dvd_pow 2 (by omega : 8≤k+9)
  have s1:=(pc.add qc).of_dvd div
  have s2:=(ac.add bc).of_dvd div
  refine ⟨p,q,a,b,gt,pq,at',ab,pp,qp,ap,bp,first,second,s1,?_,?_⟩
  · change (a+b)%256=(u+256*t+(v+256*t))%256 at s2
    omega
  · intro j sel i small
    apply profiles pp qp pq.ne ap bp ab.ne (first.trans second.symm) j _ i small
    have xr:=PrimeFactors.DyadicPrefixSumCeiling.xor_congr (ac.mul_left j) (bc.mul_left j)
    rw [common _ _ _ _ (by rcases sel with rfl|rfl <;> omega) (by rcases sel with rfl|rfl <;> omega),base j sel] at xr
    exact (PrimeFactors.DyadicPrefixSumCeiling.xor_congr (pc.mul_left j) (qc.mul_left j)).trans xr.symm

/-- The product class 177 has both 194 and 66 for the oriented sum. -/
theorem ceiling (k B : ℕ) : Matching k B 177 62 66 := by
  apply family 3 59 13 53 33 k B <;> first | decide | (rintro j (rfl|rfl) <;> decide)

/-- The class 49 modulo 256 has the same obstruction, with public bits
matched to 305 at the higher precisions. -/
theorem other_ceiling (k B : ℕ) : Matching k B 305 66 62 := by
  apply family 5 61 19 43 31 k B <;> first | decide | (rintro j (rfl|rfl) <;> decide)

/-- Small distinct primes instantiate all eighteen comparisons through
index eight, including the initial improper fractions. -/
theorem small : (3*59)%512=(13*53)%512 ∧ (3+59)%256=62 ∧ (13+53)%256=66 ∧
    ∀ j, (j=1 ∨ j=3) → ∀ i<9, (characterSum (3*59) (j*(3*59)/2^i):ZMod 2)=
      (characterSum (13*53) (j*(13*53)/2^i):ZMod 2) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro j sel i small
  apply profiles (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (m:=9) (by decide) j _ i small
  rcases sel with rfl|rfl <;> decide

end PrimeFactors.TripledDyadicPrefixCeiling
