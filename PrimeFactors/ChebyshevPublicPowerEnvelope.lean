import PrimeFactors.ChebyshevLargeSeedControl
import PrimeFactors.ChebyshevRareShortRepeats

/-! A publicly selected Dickson degree sends every seed into a trace envelope
whose two exponents divide the two local group orders. -/
namespace PrimeFactors.ChebyshevPublicPowerEnvelope

open Finset Polynomial TraceFoldedRight ChebyshevRareShortRepeats

/-- The parameter-one Dickson polynomial, evaluated in the input ring. -/
noncomputable abbrev value {R : Type*} [CommRing R] (d : ℕ) (x : R) : R :=
  (dickson 1 (1:R) d).eval x

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) (x : R) :
    f (value d x) = value d (f x) := by
  unfold value
  rw [← eval₂_hom, eval₂_eq_eval_map, map_dickson, map_one]

private theorem trace_power {F : Type*} [Field F] (z : Fˣ) (d : ℕ) :
    value d (trace 1 z) = trace 1 (z^d) := by
  simp only [value, trace, Units.val_one, one_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val, dickson_one_one_eval_add_inv _ _ (mul_inv_cancel₀ z.ne_zero), inv_pow]

/-- Any divisor h common to the degree and the group exponent can be removed
from the latter after the degree is applied. -/
theorem reduced_order {G : Type*} [Group G] {z : G} {d T h : ℕ}
    (order : orderOf z ∣ T) (hd : h ∣ d) (ht : h ∣ T) :
    orderOf (z^d) ∣ T/h := by
  apply orderOf_dvd_iff_pow_eq_one.mpr
  rw [←pow_mul, show d*(T/h)=T*(d/h) by
    calc d*(T/h) = ((d/h)*h)*(T/h) := by rw [Nat.div_mul_cancel hd]
         _ = ((T/h)*h)*(d/h) := by ring
         _ = T*(d/h) := by rw [Nat.div_mul_cancel ht], pow_mul,
    orderOf_dvd_iff_pow_eq_one.mp order, one_pow]

/-- This covers all inputs, including the repeated-root traces and zero degree. -/
theorem membership {p d a b : ℕ} [Fact p.Prime] (x : ZMod p)
    (am : a ∣ p-1) (ad : a ∣ d) (bm : b ∣ p+1) (bd : b ∣ d) :
    value d x ∈ envelope p ((p-1)/a) ((p+1)/b) := by
  obtain ⟨z,tr,ord⟩ := ChebyshevTailBound.lift_order x
  exact mem_envelope.mpr ⟨z^d, by rw [map_value, tr, trace_power],
    ord.imp (fun h => reduced_order h ad am) (fun h => reduced_order h bd bm)⟩

theorem gcd_membership {p : ℕ} [Fact p.Prime] (x : ZMod p) (d : ℕ) :
    value d x ∈ envelope p ((p-1)/d.gcd (p-1)) ((p+1)/d.gcd (p+1)) :=
  membership x (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)
    (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)

/-- Distinct output residues under a given degree. -/
noncomputable def outputs (p d : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.image (value d)

open private PrimeFactors.ChebyshevRareShortRepeats.trace_cover from PrimeFactors.ChebyshevRareShortRepeats

/-- Counting roots before identifying reciprocal traces gives a simple bound
valid for any positive exponents, with no parity condition. -/
theorem envelope_size {p e f : ℕ} [Fact p.Prime] (ep : 0<e) (fp : 0<f) :
    (envelope p e f).card ≤ e+f := by
  classical
  have count := card_le_card (PrimeFactors.ChebyshevRareShortRepeats.trace_cover (p:=p) ep fp)
  rw [card_image_of_injective _ (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective] at count
  have cap (t : ℕ) : (nthRootsFinset t (1:AlgebraicClosure (ZMod p))).card ≤ t :=
    (Multiset.toFinset_card_le _).trans (card_nthRoots t _)
  exact (count.trans card_image_le).trans ((card_union_le ..).trans (Nat.add_le_add (cap e) (cap f)))

theorem outputs_size {p d a b : ℕ} [Fact p.Prime]
    (am : a ∣ p-1) (ad : a ∣ d) (bm : b ∣ p+1) (bd : b ∣ d) (ep : 0<(p-1)/a)
    (fp : 0<(p+1)/b) : (outputs p d).card ≤ (p-1)/a+(p+1)/b := by
  refine (card_le_card ?_).trans (envelope_size (p:=p) ep fp)
  intro x hx
  obtain ⟨t,_,rfl⟩ := mem_image.mp hx
  exact membership t am ad bm bd

open ChebyshevLargeSeedControl ChebyshevSignedOrderControl

local instance : Fact p.Prime := ⟨p_prime⟩
local instance : Fact q.Prime := ⟨q_prime⟩

/-- Both hidden fields in the original chosen product have the same two
cancellations for degree N−1. -/
theorem selected_gcd :
    (N-1).gcd (p-1)=2^600*r ∧ (N-1).gcd (p+1)=2*s ∧
    (N-1).gcd (q-1)=2^600*r ∧ (N-1).gcd (q+1)=2*s := by decide +kernel

/-- The previously necessary envelopes now contain every output of public
preprocessing, regardless of the initial seed. -/
theorem selected (x : ZMod p) (y : ZMod q) :
    value (N-1) x ∈ envelope p ((p-1)/r) ((p+1)/s) ∧
    value (N-1) y ∈ envelope q ((q-1)/r) ((q+1)/s) :=
  ⟨membership x (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   membership y (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

/-- The selected degree can be evaluated in the single public ring modulo N.
Reduction to either factor sends this very output to its respective envelope. -/
theorem selected_public (seed : ZMod N) :
    (ZMod.castHom (show p∣N from dvd_mul_right p q) (ZMod p)) (value (N-1) seed) ∈
      envelope p ((p-1)/r) ((p+1)/s) ∧
    (ZMod.castHom (show q∣N from dvd_mul_left q p) (ZMod q)) (value (N-1) seed) ∈
      envelope q ((q-1)/r) ((q+1)/s) := by
  rw [map_value,map_value]
  exact selected _ _

/-- Fewer than one in 2^135 distinct residues can occur as preprocessed
outputs in either factor field. This counts output support, without making
any assertion about the relative frequencies or subsequent repeats. -/
theorem selected_size :
    2^135*(outputs p (N-1)).card < p ∧ 2^135*(outputs q (N-1)).card < q := by
  have cap {z : ℕ} [Fact z.Prime]
      (am : 2^600*r ∣ z-1) (bm : 2*s ∣ z+1)
      (ep : 0<(z-1)/(2^600*r)) (fp : 0<(z+1)/(2*s))
      (bound : 2^135*((z-1)/(2^600*r)+(z+1)/(2*s)) < z) :
      2^135*(outputs z (N-1)).card < z :=
    (Nat.mul_le_mul_left _ (outputs_size am (by decide +kernel) bm (by decide +kernel) ep fp)).trans_lt bound
  exact ⟨cap (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    cap (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

end PrimeFactors.ChebyshevPublicPowerEnvelope
