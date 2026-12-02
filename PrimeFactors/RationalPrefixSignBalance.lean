import PrimeFactors.FiniteRationalPrefixAmbiguity

/-! # Exact sign balance within a rational Jacobi-prefix observation class

The finite measure assigns equal weight to ordered pairs of unit residues with
a fixed product. The complete observation allows every numerator at each
positive denominator whose double divides the modulus. -/

namespace PrimeFactors.RationalPrefixSignBalance

open Finset
open scoped Classical
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit
  PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor
  PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero from PrimeFactors.FiniteRationalPrefixAmbiguity

variable {T : ℕ} [NeZero T]

abbrev Row (T : ℕ) := (ZMod T)ˣ × (ZMod T)ˣ
abbrev Denominator (T : ℕ) := {d : ℕ // 0 < d ∧ d*2 ∣ T}
abbrev Profile (T : ℕ) := Denominator T → ℕ → ZMod 2

/-- All inclusive rational prefix parities, written on canonical unit representatives. -/
noncomputable def profile (z : Row T) : Profile T := fun d j =>
  let a := z.1.val.val
  let b := z.2.val.val
  (j*(a*b)/d.val : ℕ) - (j*a/d.val : ℕ) - (j*b/d.val : ℕ) + (j/d.val : ℕ)

/-- For distinct primes the modular formula agrees with the actual Jacobi sum
at every numerator, including endpoints beyond one complete period. -/
theorem prime_profile {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (diff : p≠q)
    (pc : p.Coprime T) (qc : q.Coprime T) (d : Denominator T) (j : ℕ) :
    (JacobiEighthParity.characterSum (p*q) (j*(p*q)/d.val) : ZMod 2) =
      profile (ZMod.unitOfCoprime p pc,ZMod.unitOfCoprime q qc) d j := by
  have reduced (n : ℕ) (unit : n.Coprime T) :
      n ≡ (ZMod.unitOfCoprime n unit).val.val [MOD d.val*2] := by
    apply Nat.ModEq.of_dvd d.property.2
    exact (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val (n : ZMod T)).symm
  have x := reduced p pc
  have y := reduced q qc
  exact (FiniteRationalPrefixAmbiguity.raw_four_floors pp qp diff j d.val).trans (by
    simp only [profile]
    rw [PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (x.mul y) j,
      PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit x j,
      PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit y j])

omit [NeZero T] in
/-- Clearing a common factor from the endpoint fraction leaves the reading
unchanged. In particular every allowed denominator embeds in the T/2 grid. -/
theorem rescale (z : Row T) (d e : Denominator T) (k : ℕ) (hk : 0<k)
    (scale : e.val=d.val*k) (j : ℕ) : profile z e (j*k)=profile z d j := by
  have term (a : ℕ) : j*k*a/e.val=j*a/d.val := by
    rw [scale,mul_right_comm,Nat.mul_div_mul_right _ _ hk]
  simp only [profile,term]
  rw [scale,Nat.mul_div_mul_right _ _ hk]

omit [NeZero T] in
/-- At each denominator it suffices to retain the first twice-denominator
numerators, even when the profile is indexed by all natural numerators. -/
theorem reduce_numerator (z : Row T) (d : Denominator T) (j : ℕ) :
    profile z d (j%(d.val*2))=profile z d j := by
  have eq : j%(d.val*2)≡j [MOD d.val*2] := Nat.mod_mod _ _
  have term (a : ℕ) :
      (((j%(d.val*2))*a/d.val : ℕ):ZMod 2)=(j*a/d.val : ℕ) := by
    simpa only [mul_comm a] using PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit eq a
  simp only [profile,term]
  rw [show ((j%(d.val*2)/d.val:ℕ):ZMod 2)=(j/d.val:ℕ) by simpa using term 1]

private noncomputable def reflect (z : Row T) : Row T := (-z.1,-z.2)

private theorem canonical (a : (ZMod T)ˣ) : T ∣ a.val.val + (-a).val.val := by
  apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,Units.val_neg,add_neg_cancel]

/-- Simultaneous negation preserves the complete profile of every unit pair. -/
theorem profile_neg (z : Row T) : profile (-z.1,-z.2) = profile z := by
  funext d j
  have div := d.property.2
  have sub := (dvd_mul_right d.val 2).trans div
  have prod : z.1.val.val*z.2.val.val ≡ (-z.1).val.val*(-z.2).val.val [MOD d.val*2] := by
    apply Nat.ModEq.of_dvd div
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_mul,ZMod.natCast_zmod_val,Units.val_neg,neg_mul_neg]
  have first := PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor d.property.1
    ((ZMod.val_coe_unit_coprime z.1).symm.of_dvd_left sub) (div.trans (canonical z.1)) j
  have second := PrimeFactors.FiniteRationalPrefixAmbiguity.mirrored_floor d.property.1
    ((ZMod.val_coe_unit_coprime z.2).symm.of_dvd_left sub) (div.trans (canonical z.2)) j
  simp only [profile]
  rw [PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j]
  linear_combination first - second -
    PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((j*(-z.1).val.val/d.val : ℕ) : ZMod 2) +
    PrimeFactors.FiniteRationalPrefixAmbiguity.twice_zero ((j*z.2.val.val/d.val : ℕ) : ZMod 2)

/-- A predicate on the complete profile includes selecting a single observed
word, retaining only selected readings, or grouping words in any fashion. -/
noncomputable def observed (r : (ZMod T)ˣ) (accept : Profile T → Prop) : Finset (Row T) :=
  univ.filter fun z => z.1*z.2=r ∧ accept (profile z)

private theorem mem_observed {z : Row T} {r : (ZMod T)ˣ} {accept : Profile T → Prop} :
    z ∈ observed r accept ↔ z.1*z.2=r ∧ accept (profile z) := by simp [observed]

private theorem stable {z : Row T} {r : (ZMod T)ˣ} {accept : Profile T → Prop}
    (mem : z ∈ observed r accept) : reflect z ∈ observed r accept := by
  simpa only [mem_observed,reflect,neg_mul_neg,profile_neg] using mem_observed.mp mem

/-- At every divisor of the common modulus, counts for opposite sums agree
after conditioning on an arbitrary event in the full profile. -/
theorem symmetric (r : (ZMod T)ˣ) (accept : Profile T → Prop) {m : ℕ} (h : m∣T) (s : ZMod m) :
    let S := observed r accept
    let sum (z : Row T) := ZMod.castHom h (ZMod m) (z.1.val+z.2.val)
    (S.filter fun z => sum z=s).card = (S.filter fun z => sum z= -s).card := by
  let sum (z : Row T) := ZMod.castHom h (ZMod m) (z.1.val+z.2.val)
  have flip (z : Row T) : sum (reflect z) = -sum z := by
    simp only [sum,reflect,Units.val_neg,←neg_add,map_neg]
  refine card_bij' (fun z _ => reflect z) (fun z _ => reflect z) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨mem,yes⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨stable mem,(flip z).trans (congrArg Neg.neg yes)⟩
  · intro z hz
    obtain ⟨mem,yes⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨stable mem,(flip z).trans ((congrArg Neg.neg yes).trans (neg_neg s))⟩
  all_goals intro z _; simp [reflect]

/-- For a fixed product congruent to one modulo eight, exactly half of any
observed class has sum two, and exactly half has sum six. -/
theorem half (r : (ZMod T)ˣ) (h : 8∣T) (one : ZMod.castHom h (ZMod 8) r.val=1)
    (accept : Profile T → Prop) :
    let S := observed r accept
    let sum (z : Row T) := ZMod.castHom h (ZMod 8) (z.1.val+z.2.val)
    2*(S.filter fun z => sum z=2).card=S.card ∧
    2*(S.filter fun z => sum z=6).card=S.card := by
  let S := observed r accept
  let sum (z : Row T) := ZMod.castHom h (ZMod 8) (z.1.val+z.2.val)
  have two_cases (z : Row T) (hz : z∈S) : sum z=2 ∨ sum z=6 := by
    have eq := congrArg (fun u : (ZMod T)ˣ => ZMod.castHom h (ZMod 8) u.val) (mem_observed.mp hz).1
    simp only [Units.val_mul,map_mul,one] at eq
    have table : ∀ a b : ZMod 8, a*b=1 → a+b=2 ∨ a+b=6 := by decide
    simpa only [sum,map_add] using table _ _ eq
  have parts : (S.filter fun z => ¬sum z=2)=(S.filter fun z => sum z=6) := by
    ext z
    simp only [mem_filter]
    constructor
    · exact fun ⟨hz,ne⟩ => ⟨hz,(two_cases z hz).resolve_left ne⟩
    · exact fun ⟨hz,eq⟩ => ⟨hz,eq ▸ (by decide : (6:ZMod 8)≠2)⟩
  have eq := symmetric r accept h 2
  change (S.filter fun z => sum z=2).card=(S.filter fun z => sum z= -2).card at eq
  rw [show -(2:ZMod 8)=6 by decide] at eq
  have total := filter_card_add_filter_neg_card_eq_card (s:=S) (fun z => sum z=2)
  rw [parts] at total
  change 2*(S.filter fun z => sum z=2).card=S.card ∧ 2*(S.filter fun z => sum z=6).card=S.card
  omega

/-- A nonzero observation at 1/20 has opposite-sign realizations among
actual prime products 201 and 481. The complete profiles coincide. -/
theorem control :
    (JacobiEighthParity.characterSum 201 (201/20) : ZMod 2)=1 ∧
    (3+67)%8=6 ∧ (37+13)%8=2 ∧
    ∀ d : Denominator 40, ∀ j : ℕ,
      (JacobiEighthParity.characterSum 201 (j*201/d.val) : ZMod 2)=
      (JacobiEighthParity.characterSum 481 (j*481/d.val) : ZMod 2) := by
  refine ⟨(FiniteRationalPrefixAmbiguity.raw_four_floors (p:=3) (q:=67)
    (by decide) (by decide) (by decide) 1 20).trans (by decide),by decide,by decide,?_⟩
  intro d j
  have sub := (dvd_mul_right d.val 2).trans d.property.2
  exact FiniteRationalPrefixAmbiguity.reflected_profile (p:=3) (q:=67) (a:=37) (b:=13)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) d.property.1
    ((by decide : Nat.Coprime 40 3).of_dvd_left sub)
    ((by decide : Nat.Coprime 40 67).of_dvd_left sub)
    (d.property.2.trans (by decide)) (d.property.2.trans (by decide)) j

end PrimeFactors.RationalPrefixSignBalance
