import PrimeFactors.FiniteRationalPrefixAmbiguity

/-! # A lower cutoff for the fifth bit of the oriented prime sum

For the residue pairs `(1,9)` and `(3,3)`, the first profile is identically
zero at any admitted denominator. The second has parity `⌊9x⌋+⌊x⌋` at the
fraction `x`. Their oriented sums already differ modulo 32. -/

namespace PrimeFactors.ShortPrefixFifthBit

open Finset JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

private theorem realize {T : ℕ} [NeZero T] (x y B : ℕ) (ux : x.Coprime T) (uy : y.Coprime T) :
    ∃ p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p≡x [MOD T] ∧ q≡y [MOD T] := by
  obtain ⟨p,gt,pp,pc⟩:=Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime ..).mpr ux) B
  obtain ⟨q,lt,qp,qc⟩:=Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime ..).mpr uy) p
  exact ⟨p,q,gt,lt,pp,qp,(ZMod.natCast_eq_natCast_iff ..).mp pc,(ZMod.natCast_eq_natCast_iff ..).mp qc⟩

private theorem profile {T p q x y : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (px : p≡x [MOD T]) (qy : q≡y [MOD T]) {d : ℕ} (den : d*2∣T) (j : ℕ) :
    (characterSum (p*q) (j*(p*q)/d):ZMod 2)=
      (j*(x*y)/d:ℕ)-(j*x/d:ℕ)-(j*y/d:ℕ)+(j/d:ℕ) := by
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit ((px.mul qy).of_dvd den),
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (px.of_dvd den),
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (qy.of_dvd den)]

/-- Arbitrarily many public low bits can agree while every denominator in
the specified finite menu realizes both elementary profiles, including at
improper fractions. The unsigned sums 10 and 6 orient to 10 and 26. -/
theorem exact_profiles (D : Finset ℕ) (units : ∀ d∈D, Nat.Coprime 3 d) (k B : ℕ) :
    ∃ p q a b : ℕ, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡9 [MOD 2^(k+5)] ∧ a*b≡9 [MOD 2^(k+5)] ∧ (p+q)%32=10 ∧ (a+b)%32=6 ∧
      ∀ d∈D, ∀ j : ℕ, (characterSum (p*q) (j*(p*q)/d):ZMod 2)=0 ∧
        (characterSum (a*b) (j*(a*b)/d):ZMod 2)=((9*j/d+j/d:ℕ):ZMod 2) := by
  let F:=∏ d∈D,d
  let T:=2^(k+5)*F
  have pos (d : ℕ) (hd : d∈D) : 0<d := by
    by_contra! h
    have hu:=units d hd
    simp [show d=0 by omega] at hu
  letI : NeZero T := ⟨(Nat.mul_pos (by positivity) (Finset.prod_pos pos)).ne'⟩
  have co : Nat.Coprime 3 T := Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 2).pow_right _) (Nat.coprime_prod_right_iff.mpr units)
  obtain ⟨p,q,pbig,pq,pp,qp,pc,qc⟩:=realize 1 9 B (Nat.coprime_one_left T) (co.pow_left 2)
  obtain ⟨a,b,abig,ab,ap,bp,ac,bc⟩:=realize 3 3 B co co
  have wide : 2^(k+5)∣T := dvd_mul_right ..
  have short : 32∣T := (pow_dvd_pow 2 (by omega : 5≤k+5)).trans wide
  refine ⟨p,q,a,b,pbig,pq,abig,ab,pp,qp,ap,bp,(pc.mul qc).of_dvd wide,(ac.mul bc).of_dvd wide,
    (pc.add qc).of_dvd short,(ac.add bc).of_dvd short,?_⟩
  intro d hd j
  have den : d*2∣T := by
    rw [Nat.mul_comm d 2]
    exact mul_dvd_mul (dvd_pow_self 2 (by omega : k+5≠0)) (Finset.dvd_prod_of_mem id hd)
  constructor
  · rw [profile pp qp pq.ne pc qc den]
    simp only [Nat.one_mul,Nat.mul_one]; ring
  · rw [profile ap bp ab.ne ac bc den]
    simp only [Nat.reduceMul,Nat.mul_comm 9 j,Nat.cast_add,CharTwo.sub_eq_add]
    rw [add_assoc _ _ ((j*3/d:ℕ):ZMod 2),CharTwo.add_self_eq_zero,add_zero]

/-- All numerators strictly below one ninth at all specified denominators
can yield zero even for these two incompatible oriented sum residues. -/
theorem short (D : Finset ℕ) (units : ∀ d∈D, Nat.Coprime 3 d) (k B : ℕ) :
    ∃ p q a b : ℕ, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡9 [MOD 2^(k+5)] ∧ a*b≡9 [MOD 2^(k+5)] ∧ (p+q)%32=10 ∧ (a+b)%32=6 ∧
      ∀ d∈D, ∀ j : ℕ, 9*j<d → (characterSum (p*q) (j*(p*q)/d):ZMod 2)=0 ∧
        (characterSum (a*b) (j*(a*b)/d):ZMod 2)=0 := by
  obtain ⟨p,q,a,b,pbig,pq,abig,ab,pp,qp,ap,bp,pc,ac,st,su,all⟩:=exact_profiles D units k B
  refine ⟨p,q,a,b,pbig,pq,abig,ab,pp,qp,ap,bp,pc,ac,st,su,?_⟩
  intro d hd j cut
  obtain ⟨left,right⟩:=all d hd j
  exact ⟨left,by rw [right,Nat.div_eq_of_lt cut,Nat.div_eq_of_lt (by omega : j<d)]; rfl⟩

end PrimeFactors.ShortPrefixFifthBit
