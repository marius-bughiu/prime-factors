import PrimeFactors.CubicHasseTrinomialBlocks

/-! The exact ambiguity left by imposing the trinomial recurrence directly
in the composite residue ring, even with a long true initial prefix. -/
noncomputable section
namespace PrimeFactors.CubicHasseTrinomialMixed
open CubicHasseTrinomial CubicHasseTrinomialBlocks CubicHasseCoefficient CubicHasseSextic
open private deg survives from PrimeFactors.CubicHasseSextic
open private product_half from PrimeFactors.TranslatedHasse

def Rule {R : Type*} [CommRing R] (u : ℕ→R) :=
  ∀ n : ℕ,((n:R)+1)*u (n+1)=3*(2*n+1)*u n+3*n*u (n-1)

private theorem map_rule {R S : Type*} [CommRing R] [CommRing S] (f : R→+*S)
    {u : ℕ→R} (h : Rule u) : Rule (fun n=>f (u n)) := by
  intro n
  simpa only [map_add,map_mul,map_one,map_ofNat,map_natCast] using congrArg f (h n)

theorem half_template {p h : ℕ} [Fact p.Prime] (hp : p=2*h+1) :
    T (ZMod p) h≠0 ↔ p%3=1 := by
  rw [←root_specialization,←shift_eval,own_constant hp (deg _),Polynomial.eval_C,
    survives (by omega : h<p) (neg_ne_zero.mpr one_ne_zero)]
  omega

/-- The extra anchor value in the ordinary prime field is exactly the missing
datum. Multiplying it by the nonzero half-template gives the target there. -/
theorem anchor_iff {q k : ℕ} [Fact q.Prime] (hq : q=2*k+1) (split : q%3=1)
    {u v : ℕ→ZMod q} (ur : Follows u) (vr : Follows v) (m : ℕ) :
    u (k+q*m)=v (k+q*m) ↔ u (q*m)=v (q*m) := by
  rw [determined ur m k (by omega),determined vr m k (by omega)]
  exact mul_left_inj' ((half_template hq).mpr split)

/-- At the mixed prime product every residue whose inert-prime coordinate
is zero is reachable, and no other one is reachable, using the recurrence
and even the exact initial segment up to the start of the target q-block. -/
theorem range_iff {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*h+1) (hq : q=2*k+1) (inert : p%3=2) (split : q%3=1) (z : ZMod (p*q)) :
    let e:=ZMod.chineseRemainder (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)
      |>.mpr (show p≠q by omega))
    (∃u : ℕ→ZMod (p*q),Rule u ∧ (∀i<q*h,u i=T (ZMod (p*q)) i) ∧ u ((p*q-1)/2)=z) ↔
      (e z).1=0 := by
  dsimp only
  let e:=ZMod.chineseRemainder (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)
    |>.mpr (show p≠q by omega))
  let left:=(RingHom.fst _ _).comp e.toRingHom
  let right:=(RingHom.snd _ _).comp e.toRingHom
  have P:T (ZMod p) h=0:=by
    by_contra nz;have := (half_template hp).mp nz;omega
  have Q : T (ZMod q) k≠0:=(half_template hq).mpr split
  have L : (p*q-1)/2=h+p*k:=product_half hp hq
  have R : (p*q-1)/2=k+q*h:=by rw [Nat.mul_comm];exact product_half hq hp
  change _ ↔ left z=0
  constructor
  · rintro ⟨u,rule,_,last⟩
    rw [←last,L]
    have w:=determined (u:=fun n=>left (u n)) (map_rule left rule) k h (by omega)
    rw [P,mul_zero] at w
    exact w
  · intro lz
    obtain ⟨v,vr,before,last⟩:=ambiguity h k (by omega) Q (right z)
    let u (i : ℕ) := e.symm (T (ZMod p) i,v i)
    have coords (i : ℕ) : e (u i)=(T (ZMod p) i,v i):=e.apply_symm_apply _
    refine ⟨u,?_,?_,?_⟩
    · intro n;apply e.injective
      simp only [map_mul,map_add,map_natCast,map_ofNat,map_one,coords]
      apply Prod.ext
      · exact recurrence n
      · exact vr n
    · intro i lt;apply e.injective;rw [coords]
      apply Prod.ext
      · exact (map_T left i).symm
      · exact (before i lt).trans (map_T right i).symm
    · apply e.injective;rw [coords];apply Prod.ext
      · change T (ZMod p) ((p*q-1)/2)=left z
        rw [L,determined (u:=T (ZMod p)) recurrence k h (by omega),P,mul_zero,lz]
      · simpa only [R] using last

end PrimeFactors.CubicHasseTrinomialMixed
