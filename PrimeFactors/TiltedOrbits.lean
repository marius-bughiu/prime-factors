import PrimeFactors.RotationSquareRootCount
import PrimeFactors.TraceFoldedRight
import Mathlib.Data.List.Lex

/-! Choose an orientation of a unit factor pair before selecting any weights.
The order of the CRT digits is arbitrary, so the first digit may be the largest prime. -/
namespace PrimeFactors.TiltedOrbits

open Finset RotationSquareRootCount TraceFoldedRight

/-- CRT key, most significant coordinate first. -/
noncomputable def digits (L : List ℕ) (x : ℕ) := L.map fun r => x % r

/-- Until encountering strict inequality the generator only follows the
smaller digits and the tied digits. A strict choice frees the whole suffix. -/
theorem step (r x y : ℕ) (L : List ℕ) :
    digits (r::L) x ≤ digits (r::L) y ↔
      x%r < y%r ∨ (x%r = y%r ∧ digits L x ≤ digits L y) := by
  change x%r :: digits L x ≤ y%r :: digits L y ↔ _
  rw [le_iff_lt_or_eq, List.cons.injEq, le_iff_lt_or_eq (a := digits L x)]
  change List.Lex (· < ·) (x%r :: digits L x) (y%r :: digits L y) ∨ _ ↔ _
  generalize x%r = u, y%r = v
  constructor
  · rintro (h|⟨he,h⟩)
    · cases h with
      | rel lt => exact Or.inl lt
      | cons lt => exact Or.inr ⟨rfl,Or.inl lt⟩
    · exact Or.inr ⟨he,Or.inr h⟩
  · rintro (h|⟨he,h|h⟩)
    · exact Or.inl (.rel h)
    · rw [he]
      exact Or.inl (.cons h)
    · exact Or.inr ⟨he,h⟩

/-- Complementing both nonzero digits at every prime reverses the order
at the first strict comparison. This can be used after exchanging two lanes. -/
theorem reverse {L : List ℕ} {j k j' k' : ℕ}
    (complements : ∀ r ∈ L, j%r + j'%r = r ∧ k%r + k'%r = r)
    (lt : digits L j < digits L k) : digits L k' < digits L j' := by
  induction L with
  | nil => exact (lt_irrefl [] lt).elim
  | cons r L ih =>
    obtain ⟨hj,hk⟩ := complements r (by simp)
    rw [←not_le, step] at lt ⊢
    intro h
    rcases h with h|⟨he,h⟩
    · exact lt (Or.inl (by omega))
    · have hlt : digits L j < digits L k := by
        exact lt_of_not_ge fun h' => lt (Or.inr ⟨by omega,h'⟩)
      exact not_le_of_gt (ih (fun s hs => complements s (List.mem_cons_of_mem _ hs)) hlt) h

theorem digits_congr {x y : ℕ} {L : List ℕ} (co : L.Pairwise Nat.Coprime)
    (eq : digits L x = digits L y) : x ≡ y [MOD L.prod] := by
  induction L with
  | nil => simp [Nat.ModEq,Nat.mod_one]
  | cons r L ih =>
    obtain ⟨eqr,eqL⟩ := List.cons.inj eq
    rw [List.prod_cons, ←Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp co).1)]
    exact ⟨eqr,ih co.of_cons eqL⟩

variable {m : ℕ} [NeZero m]

noncomputable def key (L : List ℕ) (x : (ZMod m)ˣ) := digits L (x : ZMod m).val

theorem key_injective {L : List ℕ} (co : L.Pairwise Nat.Coprime) (prod : L.prod = m) :
    Function.Injective (key (m:=m) L) := by
  intro x y he
  have eq := digits_congr co he
  rw [prod] at eq
  apply Units.ext
  apply ZMod.val_injective m
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt (ZMod.val_lt _)] using eq

noncomputable def kept (L : List ℕ) (N : (ZMod m)ˣ) :=
  univ.filter fun x => key L x ≤ key L (N / x)

/-- Every factorization of the unit target has a kept orientation. This uses
neither chosen weights nor any estimate on the width of the later interval. -/
theorem coverage (L : List ℕ) {N x y : (ZMod m)ˣ} (pair : x*y=N) :
    x ∈ kept L N ∨ y ∈ kept L N := by
  rw [←pair]
  simpa [kept] using le_total (key L x) (key L y)

/-- A pair has both orientations kept exactly when the residues coincide. -/
theorem both {L : List ℕ} (co : L.Pairwise Nat.Coprime) (prod : L.prod = m)
    {N x y : (ZMod m)ˣ} (pair : x*y=N) :
    x ∈ kept L N ∧ y ∈ kept L N ↔ x=y := by
  rw [←pair]
  simp only [kept,mem_filter,mem_univ,true_and,mul_div_cancel_left,mul_div_cancel_right]
  exact ⟨fun h => key_injective co prod (le_antisymm h.1 h.2), fun h => by simp [h]⟩

/-- A fixed point of j ↦ N/j is exactly an ordinary square root of N.
A root of a unit is automatically a unit, including at a composite modulus. -/
theorem fixed_count {A : ℕ} {N : (ZMod m)ˣ} (target : (A : ZMod m) = N) :
    (univ.filter fun x : (ZMod m)ˣ => x = N / x).card = (residues m A).card := by
  apply card_bij (fun (x : (ZMod m)ˣ) _ => (x : ZMod m).val)
  · intro x hx
    have e := eq_mul_inv_iff_mul_eq.mp ((div_eq_mul_inv N x) ▸ (mem_filter.mp hx).2 : x=N*x⁻¹)
    refine mem_residues.mpr ⟨ZMod.val_lt _, (ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
    rw [Nat.cast_pow, ZMod.natCast_zmod_val, pow_two, target, ←Units.val_mul, e]
  · intro x _ y _ eq
    exact Units.ext (ZMod.val_injective m eq)
  · intro z hz
    obtain ⟨lt,eq⟩ := mem_residues.mp hz
    have e := (ZMod.natCast_eq_natCast_iff ..).mpr eq
    rw [Nat.cast_pow,pow_two,target] at e
    have unit : IsUnit (z : ZMod m) := isUnit_of_mul_isUnit_left (e.symm ▸ N.isUnit)
    refine ⟨unit.unit,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [div_eq_mul_inv,eq_mul_inv_iff_mul_eq]
      apply Units.ext
      simpa only [Units.val_mul,IsUnit.unit_spec] using e
    · rw [IsUnit.unit_spec,ZMod.val_natCast,Nat.mod_eq_of_lt lt]

/-- Number of visited residues, counting a fixed orbit only once. -/
theorem count {L : List ℕ} (co : L.Pairwise Nat.Coprime) (prod : L.prod = m)
    {A : ℕ} {N : (ZMod m)ˣ} (target : (A : ZMod m) = N) :
    2 * (kept L N).card = m.totient + (residues m A).card := by
  letI : LinearOrder (ZMod m)ˣ := LinearOrder.lift' (key L) (key_injective co prod)
  have h := orbit_count univ (fun x => N / x) (fun _ _ => mem_univ _)
    (fun x _ => div_div_cancel N x)
  rw [card_univ,ZMod.card_units_eq_totient] at h
  rw [←fixed_count target]
  convert h using 2
  · congr 1
    ext x
    simp only [kept,representatives,mem_filter]

/-- Over a squarefree product of odd primes, either there are no fixed
lanes, or their number is exactly two to the number of primes. -/
theorem count_cases {L : List ℕ} (co : L.Pairwise Nat.Coprime) (prod : L.prod = m)
    (primes : ∀ r ∈ L, r.Prime ∧ r ≠ 2) {A : ℕ} {N : (ZMod m)ˣ}
    (target : (A : ZMod m) = N) :
    2 * (kept L N).card = m.totient ∨
    2 * (kept L N).card = m.totient + 2^L.length := by
  rw [count co prod target]
  rcases (residues m A).eq_empty_or_nonempty with h|⟨y,hy⟩
  · exact Or.inl (by simp [h])
  have unit := (ZMod.isUnit_iff_coprime A m).mp (target.symm ▸ N.isUnit)
  have root := (mem_residues.mp hy).2
  rw [←prod] at unit root
  have e := list_count primes co unit root
  rw [prod] at e
  exact Or.inr (by rw [e])

/-- Local inverses modulo the prime squares combine to an inverse at the
full squared modulus. The local digits need not form a global small lift. -/
theorem combine_inverse {L : List ℕ} (co : L.Pairwise Nat.Coprime) {J B : ℕ}
    (localInv : ∀ r ∈ L, J*B ≡ 1 [MOD r^2]) :
    J*B ≡ 1 [MOD L.prod^2] := by
  induction L with
  | nil => simp [Nat.ModEq,Nat.mod_one]
  | cons r L ih =>
    have cop := Nat.coprime_list_prod_right_iff.mpr (List.pairwise_cons.mp co).1
    rw [List.prod_cons,mul_pow,←Nat.modEq_and_modEq_iff_modEq_mul (cop.pow 2 2)]
    exact ⟨localInv _ (by simp),ih co.of_cons fun q hq => localInv q (List.mem_cons_of_mem _ hq)⟩

/-- The CRT digit and its inverse may be lifted together. The lift J
need only reduce to the chosen j, so no inverse of the canonical j is needed. -/
theorem lifted_label {m J B j a t N : ℤ} (lift : m ∣ J-j) (inverse : m^2 ∣ J*B-1)
    (stationary : m ∣ t*N-a*j^2) :
    m^2 ∣ (a*J+t*N*B)*j-(a*j^2+t*N) := by
  have d : m ∣ a*j*J-t*N := by
    convert (dvd_mul_of_dvd_right lift (a*j)).sub stationary using 1
    ring
  have h := mul_dvd_mul (dvd_mul_of_dvd_left lift B) d
  rw [←pow_two] at h
  convert h.add (dvd_mul_of_dvd_left inverse (t*N-a*j*(J-j))) using 1
  ring

/-- A toy input with a tie at 11, strict order at 7 and opposite order at 5.
The retained lane is the residue of the larger prime. -/
theorem factor_control :
    Nat.Prime 1451 ∧ Nat.Prime 1583 ∧ 1451*1583 = 2296933 ∧
    digits [11,7,5] 1583 = [10,1,3] ∧ digits [11,7,5] 1451 = [10,2,1] ∧
    digits [11,7,5] 1583 < digits [11,7,5] 1451 ∧
    137103 % 385 = 43 ∧ 1583 % 385 = 43 ∧ (137103*2892) % 385^2 = 1 ∧
    (83*2296933) % 385 = (61*43^2) % 385 ∧
    (61*137103+83*2296933*2892) % 385^2 = 216996 % 385^2 ∧
    61*1583+83*1451 = 216996 ∧
    216996^2 = 4*61*83*2296933+23870^2 := by decide +kernel

end PrimeFactors.TiltedOrbits
