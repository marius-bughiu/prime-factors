import PrimeFactors.FactorClueSumPrecision

/-! # Exact sum precision from odd factor residues modulo eight

The pre-existing fixed-divisor theorem handles an arbitrary supplied factor
class. Its specialization here determines the four powers of two and constructs
an explicit alternative modular factor pair at any requested product precision.
The alternatives are odd residue classes with no primality assumption. -/

namespace PrimeFactors.EightResidueSumPrecision

open FactorClueSumPrecision

/-- Number of forced low bits, classified by the difference of the actual odd factors. -/
def bits (p q : ℕ) : ℕ :=
  if p%4≠q%4 then 4 else if p%8≠q%8 then 5 else if p%16=q%16 then 6 else 7

/-- Equivalent classifier computed from the product and the supplied factor class. -/
def observedBits (N a : ℕ) : ℕ :=
  if N%4=3 then 4 else if N%8=5 then 5 else if N%16=(a*a)%16 then 6 else 7

private theorem bounds (p q : ℕ) : 4≤bits p q ∧ bits p q≤7 := by
  unfold bits
  split_ifs <;> decide

private theorem periodic_bits (p q : ℕ) : bits (p%16) (q%16) = bits p q := by
  simp only [bits,Nat.mod_mod_of_dvd _ (by decide : 4∣16),Nat.mod_mod_of_dvd _ (by decide : 8∣16),
    Nat.mod_mod]

private theorem observed_period {N K a : ℕ} (h : N≡K [MOD 16]) : observedBits N a=observedBits K a := by
  unfold observedBits
  rw [show N%4=K%4 from h.of_dvd (by decide),show N%8=K%8 from h.of_dvd (by decide),show N%16=K%16 from h]

private theorem greatest_period {N K a : ℕ} (h : N≡K [MOD 16]) : greatest N a 8=greatest K a 8 := by
  change Int.gcd (8*((a:ℤ)^2-N+a*8)) 128 = Int.gcd (8*((a:ℤ)^2-K+a*8)) 128
  apply gcd_of_congruent
  have hz : (N:ℤ)%16=(K:ℤ)%16 := by exact_mod_cast h
  change (8*((a:ℤ)^2-N+a*8))%128 = (8*((a:ℤ)^2-K+a*8))%128
  omega

private theorem residue_table : ∀ p q : Fin 16, p.val%2=1 → q.val%2=1 →
    observedBits (p.val*q.val) (p.val%8)=bits p.val q.val ∧
    greatest (p.val*q.val) (p.val%8) 8=2^(bits p.val q.val) := by decide +kernel

/-- The four exact moduli are 16, 32, 64 and 128. The last two are separated
by comparing the supplied product and the squared residue modulo 16. -/
theorem classification {p q : ℕ} (po : p%2=1) (qo : q%2=1) :
    observedBits (p*q) (p%8)=bits p q ∧ greatest (p*q) (p%8) 8=2^(bits p q) := by
  let P : Fin 16 := ⟨p%16,Nat.mod_lt _ (by decide)⟩
  let Q : Fin 16 := ⟨q%16,Nat.mod_lt _ (by decide)⟩
  have prod : p*q ≡ P.val*Q.val [MOD 16] := (Nat.mod_modEq ..).symm.mul (Nat.mod_modEq ..).symm
  have h := residue_table P Q (by dsimp [P]; omega) (by dsimp [Q]; omega)
  dsimp only [P,Q] at h
  rw [periodic_bits,Nat.mod_mod_of_dvd _ (by decide : 8∣16)] at h
  rw [observed_period prod,greatest_period prod]
  exact h

private theorem odd_coprime {a : ℕ} (odd : a%2=1) (k : ℕ) : a.Coprime (2^k) :=
  ((Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm).pow_right k

/-- The previous general fixed-divisor result specializes to an exact
if-and-only-if for all powers of two. -/
theorem pinned_iff {p q : ℕ} (po : p%2=1) (qo : q%2=1) (k : ℕ) :
    Pinned (2^k) (p*q) (p%8) 8 ↔ k≤bits p q := by
  have cop : (p%8).Coprime 8 := odd_coprime (by omega) 3
  have support : 2^k ∣ 8^k := pow_dvd_pow_of_dvd (by decide) _
  rw [unique_precision cop ⟨k,support⟩,(classification po qo).2,Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)]

/-- The forced sum is the unique solution of a*S = a²+N at the predicted
modulus. This uses only the supplied class a and the public product N. -/
theorem readout {p q : ℕ} (po : p%2=1) (qo : q%2=1) :
    let m := 2^(observedBits (p*q) (p%8))
    ((p%8:ℕ):ZMod m)*((p:ZMod m)+q) = ((p%8:ℕ):ZMod m)^2 + (p*q:ℕ) := by
  have clue : ∃ t, p=p%8+8*t := ⟨p/8,(Nat.mod_add_div p 8).symm⟩
  have h := factor_sum (p:=p) (q:=q) rfl (show (p%8).Coprime 8 from odd_coprime (by omega) 3) clue
  rw [(classification po qo).2] at h
  dsimp only
  rw [(classification po qo).1]
  exact h

/-- Move the first root eight units, or sixteen in the exceptional seven-bit case. -/
def shift (p q : ℕ) : ℕ := if bits p q=7 then 16 else 8

private theorem shift_failure {p q : ℕ} (po : p%2=1) (qo : q%2=1) :
    ¬ ((2^(bits p q+1):ℕ):ℤ) ∣ (shift p q:ℤ)*((p:ℤ)-q+shift p q) := by
  simp only [shift,bits]
  split_ifs <;> norm_num1 <;> omega


/-- Two candidate pairs with the supplied residue for the first factor and
the same product at the predicted modulus have the same ordinary sum there. -/
theorem agreement {p q x y : ℕ} (po : p%2=1) (qo : q%2=1)
    (classEq : x%8=p%8) (product : x*y ≡ p*q [MOD 2^(bits p q)]) :
    x+y ≡ p+q [MOD 2^(bits p q)] := by
  let m := 2^(bits p q)
  have pin := (pinned_iff po qo (bits p q)).2 le_rfl
  have canonical (z w : ℕ) (cls : z%8=p%8) (zw : z*w ≡ p*q [MOD m]) :
      ((p%8:ℕ):ZMod m)*((z:ZMod m)+w) = ((p%8:ℕ):ZMod m)^2 + (p*q:ℕ) := by
    have shape : p%8+8*(z/8)=z := cls ▸ Nat.mod_add_div z 8
    have cast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr zw
    rw [Nat.cast_mul] at cast
    have result := pin (z/8) w (by rw [shape]; exact cast)
    rwa [shape] at result
  have unit : IsUnit ((p%8:ℕ):ZMod m) :=
    (ZMod.isUnit_iff_coprime ..).mpr (odd_coprime (by omega) _)
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  push_cast
  exact unit.mul_left_cancel ((canonical x y classEq product).trans (canonical p q rfl Nat.ModEq.rfl).symm)

private theorem inverse_witness (x p q k : ℕ) (odd : x%2=1) :
    ∃ y : ℕ, x*y ≡ p*q [MOD 2^k] := by
  let u := ZMod.unitOfCoprime x (odd_coprime odd k)
  let z := (↑u⁻¹ : ZMod (2^k))*((p*q:ℕ):ZMod (2^k))
  refine ⟨z.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,←show (u : ZMod (2^k))=x from ZMod.coe_unitOfCoprime ..]
  simp [z,←mul_assoc]

private theorem difference_obstruction {p q s y m : ℕ}
    (prod : (p+s)*y ≡ p*q [MOD m]) (sum : (p+s)+y ≡ p+q [MOD m]) :
    (m:ℤ) ∣ (s:ℤ)*((p:ℤ)-q+s) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have pr := (ZMod.natCast_eq_natCast_iff ..).mpr prod
  have su := (ZMod.natCast_eq_natCast_iff ..).mpr sum
  push_cast at pr su ⊢
  linear_combination ((p:ZMod m)+s)*su-pr

/-- At every requested power of two, a lift with the same product and both
original factor classes fails at the next sum bit. The chosen first factor
moves by eight or sixteen according to the public precision branch. -/
theorem sharp_at_every_depth {p q : ℕ} (po : p%2=1) (qo : q%2=1) (k : ℕ) :
    ∃ y : ℕ, (p+shift p q)%8=p%8 ∧ y%8=q%8 ∧
      (p+shift p q)*y ≡ p*q [MOD 2^k] ∧
      ¬(p+shift p q)+y ≡ p+q [MOD 2^(bits p q+1)] := by
  let K := max k (bits p q+1)
  have cls : (p+shift p q)%8=p%8 := by simp only [shift]; split <;> omega
  have odd : (p+shift p q)%2=1 := by omega
  obtain ⟨y,prod⟩ := inverse_witness (p+shift p q) p q K odd
  have limit : bits p q+1≤K := le_max_right ..
  have eight : 8∣2^K := Nat.pow_dvd_pow 2 (by have := (bounds p q).1; omega : 3≤K)
  have base : p*y≡p*q [MOD 8] := ((show p≡p+shift p q [MOD 8] from cls.symm).mul_right y).trans
    (prod.of_dvd eight)
  refine ⟨y,cls,Nat.ModEq.cancel_left_of_coprime (odd_coprime po 3).symm base,
    prod.of_dvd (Nat.pow_dvd_pow 2 (le_max_left k _)),?_⟩
  intro sumEq
  exact shift_failure po qo (difference_obstruction (prod.of_dvd (Nat.pow_dvd_pow 2 limit)) sumEq)

/-- Concrete alternatives modulo 256 for all four branches. Only the
original pair is chosen from primes. -/
theorem controls :
    ∀ z ∈ ([(19,4,25,187),(13,5,25,101),(97,6,25,25),(41,7,33,153)] : List (ℕ×ℕ×ℕ×ℕ)),
      let q := z.1
      let b := z.2.1
      let x := z.2.2.1
      let y := z.2.2.2
      bits 17 q = b ∧ x%8=17%8 ∧ y%8=q%8 ∧ x*y≡17*q [MOD 256] ∧
        x+y≡17+q [MOD 2^b] ∧ ¬x+y≡17+q [MOD 2^(b+1)] := by
  decide +kernel

end PrimeFactors.EightResidueSumPrecision
