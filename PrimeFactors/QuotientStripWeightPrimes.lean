import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-!
# Exact local information at primes dividing the line weights

For a primitive direction and factors with product N, gcd(z,uv) divides N.
If N is a unit modulo m and every prime of m divides a weight, the weighted
sum parametrizes the unit labels bijectively. One gcd therefore checks
the joint local condition at these primes, to any prescribed precisions.
-/

namespace PrimeFactors.QuotientStripWeightPrimes

/-- The two components of the weight gcd see the opposite coordinates. -/
theorem weight_gcd {u v : ℕ} (prim : u.Coprime v) (x y : ℕ) :
    (u*x+v*y).gcd (u*v) = y.gcd u * x.gcd v := by
  rw [prim.gcd_mul]
  congr 1
  · rw [Nat.mul_comm u x,Nat.gcd_mul_right_add_left,prim.symm.gcd_mul_left_cancel]
  · rw [Nat.add_comm,Nat.mul_comm v y,Nat.gcd_mul_right_add_left,prim.gcd_mul_left_cancel]

theorem weight_gcd_dvd {u v : ℕ} (prim : u.Coprime v) (x y : ℕ) :
    (u*x+v*y).gcd (u*v) ∣ x*y := by
  rw [weight_gcd prim, Nat.mul_comm x y]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_left ..)

private theorem unit_from_reductions {m : ℕ} [NeZero m] (a : ZMod m)
    (localUnit : ∀ p : ℕ, p.Prime → ∀ h : p∣m, ZMod.castHom h (ZMod p) a ≠ 0) :
    IsUnit a := by
  have cop : a.val.Coprime m := Nat.coprime_of_dvd fun p hp pa pm => by
    have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd a.val p).mpr pa
    have he := congrArg (ZMod.castHom pm (ZMod p)) (ZMod.natCast_zmod_val a)
    exact (localUnit p hp pm) (he.symm.trans (by simpa only [map_natCast] using hz))
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val m).mpr cop

private theorem weighted_unit {m u v : ℕ} [NeZero m] (prim : u.Coprime v)
    (support : ∀ p : ℕ, p.Prime → p∣m → p∣u*v)
    {a b : ZMod m} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (u*a+v*b) := by
  apply unit_from_reductions
  intro p hp pm
  letI : Fact p.Prime := ⟨hp⟩
  let red := ZMod.castHom pm (ZMod p)
  change red _ ≠ 0
  rw [map_add,map_mul,map_mul,map_natCast,map_natCast]
  have notBoth (pu : p∣u) (pv : p∣v) := hp.not_dvd_one (prim.gcd_eq_one ▸ Nat.dvd_gcd pu pv)
  rcases hp.dvd_mul.mp (support p hp pm) with pu|pv
  · rw [(ZMod.natCast_zmod_eq_zero_iff_dvd u p).mpr pu,zero_mul,zero_add]
    exact mul_ne_zero (fun h => notBoth pu ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)) (hb.map red).ne_zero
  · rw [(ZMod.natCast_zmod_eq_zero_iff_dvd v p).mpr pv,zero_mul,add_zero]
    exact mul_ne_zero (fun h => notBoth ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h) pv) (ha.map red).ne_zero

private theorem unique_first {m u v : ℕ} [NeZero m] (prim : u.Coprime v)
    (support : ∀ p : ℕ, p.Prime → p∣m → p∣u*v)
    {n x y a b : ZMod m} (hn : IsUnit n) (hxy : x*y=n) (hab : a*b=n)
    (equal : (u:ZMod m)*x+v*y=u*a+v*b) : x=a := by
  have hxa : IsUnit (x*a) := (isUnit_of_mul_isUnit_left (hxy ▸ hn)).mul
    (isUnit_of_mul_isUnit_left (hab ▸ hn))
  have unit : IsUnit ((u:ZMod m)*(x*a)-v*n) := by
    simpa only [mul_neg,←sub_eq_add_neg] using weighted_unit prim support hxa hn.neg
  have h : (x-a)*((u:ZMod m)*(x*a)-v*n)=0 := calc
    _ = (x-a)*(u*(x*a))-v*(x*(a*b)-a*(x*y)) := by rw [hxy,hab]; ring
    _ = x*a*((u*x+v*y)-(u*a+v*b)) := by ring
    _ = 0 := by rw [equal,sub_self,mul_zero]
  exact sub_eq_zero.mp (unit.mul_right_cancel (h.trans (zero_mul _).symm))

/-- At any joint modulus supported by the primes of the weights, a unit product
has exactly one ordered local pair for every unit label and none for a nonunit
label. Both weights and all prime-power exponents may vary. -/
theorem exact_weight_primes {m u v : ℕ} [NeZero m] (prim : u.Coprime v)
    (support : ∀ p : ℕ, p.Prime → p∣m → p∣u*v) {n z : ZMod m} (hn : IsUnit n) :
    (∃! xy : ZMod m × ZMod m, xy.1*xy.2=n ∧ u*xy.1+v*xy.2=z) ↔ IsUnit z := by
  classical
  constructor
  · rintro ⟨⟨x,y⟩,⟨hxy,rfl⟩,_⟩
    have h : IsUnit (x*y) := hxy ▸ hn
    exact weighted_unit prim support (isUnit_of_mul_isUnit_left h) (isUnit_of_mul_isUnit_right h)
  · intro hz
    let partner (x : (ZMod m)ˣ) := hn.unit/x
    have prod (x : (ZMod m)ˣ) : (x:ZMod m)*(partner x:ZMod m)=n := by
      change ↑(x*(hn.unit/x))=n
      rw [mul_comm x,div_mul_cancel,hn.unit_spec]
    let line (x : (ZMod m)ˣ) := (weighted_unit prim support x.isUnit (partner x).isUnit).unit
    have formula (x : (ZMod m)ˣ) :
        (line x:ZMod m) = u*(x:ZMod m)+v*(partner x:ZMod m) := IsUnit.unit_spec _
    have inj : Function.Injective line := by
      intro a b h
      apply Units.ext
      exact unique_first prim support hn (prod a) (prod b)
        ((formula a).symm.trans ((congrArg (fun t : (ZMod m)ˣ => (t:ZMod m)) h).trans (formula b)))
    obtain ⟨x,hit⟩ := Finite.surjective_of_injective inj hz.unit
    have hx : u*(x:ZMod m)+v*(partner x:ZMod m)=z := by rw [←formula,hit,hz.unit_spec]
    refine ⟨⟨x,partner x⟩,⟨prod x,hx⟩,?_⟩
    rintro ⟨a,b⟩ ⟨hp,hs⟩
    have same := unique_first prim support hn hp (prod x) (hs.trans hx.symm)
    change a = (x:ZMod m) at same
    change a*b=n at hp
    rw [same] at hp
    exact Prod.ext same (x.isUnit.mul_left_cancel (hp.trans (prod x).symm))

/-- Forgetting uniqueness gives the exact test used to discard a label. -/
theorem exact_image {m u v : ℕ} [NeZero m] (prim : u.Coprime v)
    (support : ∀ p : ℕ, p.Prime → p∣m → p∣u*v) {n z : ZMod m} (hn : IsUnit n) :
    (∃ x y : ZMod m, x*y=n ∧ u*x+v*y=z) ↔ IsUnit z := by
  constructor
  · rintro ⟨x,y,h,rfl⟩
    have unit : IsUnit (x*y) := h ▸ hn
    exact weighted_unit prim support (isUnit_of_mul_isUnit_left unit) (isUnit_of_mul_isUnit_right unit)
  · intro hz
    obtain ⟨⟨x,y⟩,pair,_⟩ := (exact_weight_primes prim support hn).mpr hz
    exact ⟨x,y,pair⟩

/-- A single gcd checks the exact image at every precision at all primes of
the weights simultaneously, provided the input is coprime to the weights. -/
theorem all_weight_moduli {u v n z : ℕ} (prim : u.Coprime v) (wp : 0<u*v)
    (unit : n.Coprime (u*v)) :
    z.Coprime (u*v) ↔ ∀ m : ℕ, 0<m → (∀ p : ℕ, p.Prime → p∣m → p∣u*v) →
      ∃ x y : ZMod m, x*y=n ∧ u*x+v*y=z := by
  have reduce {a m : ℕ} (h : a.Coprime (u*v)) (supp : ∀ p : ℕ, p.Prime → p∣m → p∣u*v) :
      a.Coprime m := Nat.coprime_of_dvd fun p hp pa pm =>
    hp.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd pa (supp p hp pm))
  constructor
  · intro hz m mp supp
    letI : NeZero m := ⟨mp.ne'⟩
    exact (exact_image prim supp ((ZMod.isUnit_iff_coprime ..).mpr (reduce unit supp))).mpr
      ((ZMod.isUnit_iff_coprime ..).mpr (reduce hz supp))
  · intro all
    letI : NeZero (u*v) := ⟨wp.ne'⟩
    have support (p : ℕ) (_ : p.Prime) (dvd : p∣u*v) := dvd
    exact (ZMod.isUnit_iff_coprime ..).mp
      ((exact_image prim support ((ZMod.isUnit_iff_coprime ..).mpr unit)).mp (all (u*v) wp support))

end PrimeFactors.QuotientStripWeightPrimes
