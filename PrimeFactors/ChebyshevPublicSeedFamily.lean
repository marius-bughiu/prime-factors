import PrimeFactors.ChebyshevOrbitShapeRealization
import PrimeFactors.SingleBaseRepeat
import PrimeFactors.ReducedSlopes

/-! A public power and trace comparison on the family `p=3G+1, q=5G+1`.
The input units are sampled before applying the public exponent. -/
namespace PrimeFactors.ChebyshevPublicSeedFamily

open Finset ChebyshevOrbitShapeRealization TraceFoldedRight

/-- The trace of a public power of the unit input. -/
noncomputable def seed {R : Type*} [CommRing R] (D : ℕ) (u : Rˣ) : R := trace 1 (u^D)

noncomputable def difference {R : Type*} [CommRing R] (D : ℕ) (u : Rˣ) : R := step (seed D u)-seed D u

noncomputable def readout {N : ℕ} (u : (ZMod N)ˣ) : ℕ := (difference (N-1) u).val.gcd N

noncomputable def successes (N p : ℕ) [NeZero N] : Finset (ZMod N)ˣ :=
  univ.filter (fun u => readout u = p)

/-- A trace is fixed by the quadratic step exactly when its underlying
unit is a cube root of one. This includes the unit one itself. -/
theorem difference_zero {F : Type*} [Field F] (D : ℕ) (u : Fˣ) :
    difference D u=0 ↔ (u^D)^3=1 := by
  let y := u^D
  have stepEq : step (trace 1 y) = trace 1 (y^2) := by simpa using iterate_trace y 1
  change step (trace 1 y)-trace 1 y=0 ↔ y^3=1
  rw [sub_eq_zero,stepEq,field_match]
  constructor
  · rintro (eq|inv)
    · have h : y=1 := mul_right_cancel (b:=y) (by simpa only [one_mul,←pow_two] using eq)
      simp [h]
    · simpa only [pow_succ y 2] using inv
  · exact fun h => Or.inr (by simpa only [pow_succ y 2] using h)

/-- The same ratio promise has a deterministic square test using only `N`. -/
theorem square_identity {G p q : ℕ} (hp : p=3*G+1) (hq : q=5*G+1) :
    15*(p*q)+1=(15*G+4)^2 := by rw [hp,hq]; ring

theorem recover_parameter {G p q : ℕ} (hp : p=3*G+1) (hq : q=5*G+1) :
    ((15*(p*q)+1).sqrt-4)/15=G := by rw [square_identity hp hq,Nat.sqrt_eq']; omega

private theorem degree {G p q : ℕ} (hp : p=3*G+1) (hq : q=5*G+1) :
    p*q-1 = G*(15*G+8) := by
  rw [hp,hq]
  have prod : (3*G+1)*(5*G+1) = G*(15*G+8)+1 := by ring
  omega

private theorem powered {n k G D : ℕ} [Fact n.Prime] (s : n-1 = k*G) (d : G∣D)
    (u : (ZMod n)ˣ) : (u^D)^k=1 := by
  rw [←pow_mul]
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (orderOf_dvd_card (x:=u)).trans
  rw [ZMod.card_units,s,mul_comm D k]
  exact Nat.mul_dvd_mul_left k d

/-- Every input fixes the trace at `p`. At `q` a fixed trace is equivalent
to the public power already being one there. -/
theorem local_behavior {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    (∀ u : (ZMod p)ˣ, difference (p*q-1) u=0) ∧
    (∀ u : (ZMod q)ˣ, difference (p*q-1) u=0 ↔ u^(p*q-1)=1) := by
  have d : G ∣ p*q-1 := ⟨_,degree hp hq⟩
  refine ⟨fun u => (difference_zero ..).mpr (powered (by omega : p-1=3*G) d u),?_⟩
  intro u
  rw [difference_zero]
  refine ⟨fun cube => ?_,fun one => by rw [one,one_pow]⟩
  have five := powered (by omega : q-1=5*G) d u
  apply orderOf_eq_one_iff.mp
  exact Nat.dvd_one.mp (Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr cube)
    (orderOf_dvd_iff_pow_eq_one.mpr five))

private theorem map_difference {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (D : ℕ) (u : Rˣ) : f (difference D u) = difference D (Units.map f.toMonoidHom u) := by
  have inverse : f (↑((u^D)⁻¹) : R) = (↑(((Units.map f.toMonoidHom u)^D)⁻¹) : S) := by
    change (↑(Units.map f.toMonoidHom ((u^D)⁻¹)) : S) = _
    rw [map_inv,map_pow]
  simp only [difference,step,seed,trace,Units.val_one,one_mul,map_add,map_sub,map_pow,map_ofNat,
    inverse,Units.val_pow_eq_pow_val,Units.coe_map,MonoidHom.coe_coe]
  rfl

/-- On every product of two distinct primes, the trace comparison gives
exactly the gcd of the ordinary shifted power `u^(3D)−1`. -/
theorem ordinary_power_gcd {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (D : ℕ) (u : (ZMod (p*q))ˣ) :
    (difference D u).val.gcd (p*q) = (((u : ZMod (p*q))^(3*D)-1).val).gcd (p*q) := by
  let w := (u : ZMod (p*q))^(3*D)-1
  have mask {s : ℕ} [Fact s.Prime] (ds : s ∣ p*q) :
      (difference D u).val.gcd s = w.val.gcd s := by
    let f := ZMod.castHom ds (ZMod s)
    have cast (v : ZMod (p*q)) : (v.val : ZMod s)=f v := by rw [←map_natCast f,ZMod.natCast_zmod_val]
    have zero : f (difference D u)=0 ↔ f w=0 := by
      rw [map_difference,difference_zero]
      change _ ↔ f ((u : ZMod (p*q))^(3*D)-1)=0
      rw [map_sub,map_one,map_pow,sub_eq_zero,mul_comm 3 D,pow_mul,Units.ext_iff]
      rfl
    have div : s ∣ (difference D u).val ↔ s ∣ w.val := by
      rw [← ZMod.natCast_zmod_eq_zero_iff_dvd,← ZMod.natCast_zmod_eq_zero_iff_dvd,cast,cast]
      exact zero
    by_cases h : s ∣ w.val
    · rw [Nat.gcd_eq_right (div.mpr h),Nat.gcd_eq_right h]
    · have prime := (Fact.out : s.Prime)
      rw [(prime.coprime_iff_not_dvd.mpr (fun x => h (div.mp x))).symm.gcd_eq_one,
        (prime.coprime_iff_not_dvd.mpr h).symm.gcd_eq_one]
  change _ = w.val.gcd (p*q)
  rw [cop.gcd_mul,cop.gcd_mul,mask (dvd_mul_right p q),mask (dvd_mul_left q p)]

noncomputable def unitCrt {p q : ℕ} (cop : p.Coprime q) :
    (ZMod (p*q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits

/-- The only two possible public gcd outputs are `p` and the full modulus. -/
theorem readout_rule {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1)
    (cop : p.Coprime q) (u : (ZMod (p*q))ˣ) :
    readout u = if ((unitCrt cop u).2)^(p*q-1)=1 then p*q else p := by
  let v := (difference (p*q-1) u).val
  let first := (RingHom.fst (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder cop).toRingHom
  let second := (RingHom.snd (ZMod p) (ZMod q)).comp (ZMod.chineseRemainder cop).toRingHom
  have project {s : ℕ} (f : ZMod (p*q) →+* ZMod s) : (v : ZMod s) = difference (p*q-1) (Units.map f.toMonoidHom u) := by
    change ((difference (p*q-1) u).val : ZMod s)=_
    rw [←map_natCast f,ZMod.natCast_zmod_val,map_difference]
  have pzero : (v : ZMod p)=0 := (project first).trans ((local_behavior hp hq).1 _)
  have qtest : (v : ZMod q)=0 ↔ ((unitCrt cop u).2)^(p*q-1)=1 :=
    (project second) ▸ (local_behavior hp hq).2 _
  have pd := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp pzero
  change v.gcd (p*q)=_
  split_ifs with one
  · exact Nat.gcd_eq_right (cop.mul_dvd_of_dvd_of_dvd pd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp (qtest.mpr one)))
  · have qd : ¬ q∣v := fun h => one (qtest.mp ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr h))
    rw [Nat.gcd_comm,mul_comm p q]
    exact Nat.gcd_mul_of_coprime_of_dvd ((Fact.out : q.Prime).coprime_iff_not_dvd.mpr qd) pd

private theorem family_coprime {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    p.Coprime q := by
  have := (Fact.out : p.Prime).one_lt
  exact (Nat.coprime_primes Fact.out Fact.out).mpr (by omega)

/-- The kernel of the public power on the `q` coordinate has `G` elements. -/
theorem kernel_count {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    (univ.filter (fun u : (ZMod q)ˣ => u^(p*q-1)=1)).card=G := by
  rw [FrobeniusFixedCounts.cyclic_count,ZMod.card_units,Nat.gcd_comm,Nat.mul_comm p q,
    gcd_predecessor_product (Fact.out : q.Prime).pos (Fact.out : p.Prime).pos,
    show q-1=5*G by omega,show p-1=3*G by omega,Nat.gcd_mul_right]
  simp

/-- Exactly `12 G²` of the `15 G²` units give the actual proper gcd `p`. -/
theorem success_count {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    (successes (p*q) p).card=12*G^2 := by
  classical
  let cop := family_coprime hp hq
  let good := univ.filter (fun u : (ZMod q)ˣ => u^(p*q-1)≠1)
  have split := filter_card_add_filter_neg_card_eq_card (s:=(univ : Finset (ZMod q)ˣ))
    (fun u => u^(p*q-1)=1)
  rw [kernel_count hp hq,card_univ,ZMod.card_units] at split
  have qc : good.card=4*G := by change G+good.card=q-1 at split; omega
  let e := unitCrt cop
  have np : p*q ≠ p := (lt_mul_of_one_lt_right (Fact.out : p.Prime).pos (Fact.out : q.Prime).one_lt).ne'
  have box : successes (p*q) p = ((univ : Finset (ZMod p)ˣ) ×ˢ good).map e.symm.toEquiv.toEmbedding := by
    ext u
    rw [mem_map_equiv]
    change u ∈ successes (p*q) p ↔ e u ∈ _
    simp only [successes,good,mem_product,mem_filter,mem_univ,true_and]
    rw [readout_rule hp hq cop]
    change (if (e u).2^(p*q-1)=1 then p*q else p)=p ↔ (e u).2^(p*q-1)≠1
    split_ifs with one <;> simp [one,np]
  rw [box,card_map,card_product,card_univ,ZMod.card_units,qc,show p-1=3*G by omega]
  ring

theorem four_fifths {G p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hp : p=3*G+1) (hq : q=5*G+1) :
    5*(successes (p*q) p).card=4*Fintype.card (ZMod (p*q))ˣ := by
  have := (Fact.out : p.Prime).one_lt
  rw [success_count hp hq,SingleBaseRepeat.unit_count Fact.out Fact.out (by omega),
    show p-1=3*G by omega,show q-1=5*G by omega]
  ring

end PrimeFactors.ChebyshevPublicSeedFamily
