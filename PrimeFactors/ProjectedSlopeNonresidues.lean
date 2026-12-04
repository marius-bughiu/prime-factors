import PrimeFactors.LeastPrimeBoundInterface
import PrimeFactors.NonsquareJacobiWitness

/-! Projecting the stationary congruence at a common factor of its two weights
leaves a quadratic-residue condition at every prime in the remaining modulus.
The exclusions use supplied finite primes. The separate least-prime interface takes
a subgroup bound as an explicit hypothesis at the signed character's level `4|D|`.
Lamzouri, Li and Soundararajan, arXiv:1309.3595, Theorem 1.1(1), gives a general
conditional bound under Dirichlet GRH; its sharper rough-modulus clause (2) is not
applicable to this even level. A found obstruction must still divide the chosen `T`. -/
namespace PrimeFactors.ProjectedSlopeNonresidues
open Finset

/-- Cancel the shared multiplier before checking the primes of the complementary modulus. -/
theorem cancel {N r T j d e : ℤ} (rn : r≠0) :
    r*T ∣ (r*d)*j^2-(r*e)*N ↔ T ∣ d*j^2-e*N := by
  rw [show (r*d)*j^2-(r*e)*N=r*(d*j^2-e*N) by ring]
  exact mul_dvd_mul_iff_left rn

/-- If the short direction occurs, `Nde=(dj)²` modulo every divisor of `T`.
No unit or primality hypothesis is needed for this implication. -/
theorem square_of_direction {N r T j d e : ℤ} {ℓ : ℕ} (rn : r≠0) (component : (ℓ:ℤ) ∣ T)
    (row : r*T ∣ (r*d)*j^2-(r*e)*N) : IsSquare ((N*d*e:ℤ):ZMod ℓ) := by
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (component.trans ((cancel rn).mp row))
  push_cast at z ⊢
  exact ⟨(d:ZMod ℓ)*j,by linear_combination -(d:ZMod ℓ)*z⟩

/-- Each direction may have its own obstruction prime. The certificates together
rule out the whole list simultaneously across every possible factor lane. -/
theorem exclude_menu {N r T : ℤ} (rn : r≠0) (menu : Finset (ℤ × ℤ))
    (cover : ∀ v∈menu, ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ:ℤ) ∣ T ∧ ¬ IsSquare ((N*v.1*v.2:ℤ):ZMod ℓ)) :
    ∀ j : ℤ, ∀ v∈menu, ¬r*T ∣ (r*v.1)*j^2-(r*v.2)*N := by
  intro j v hv row
  obtain ⟨ℓ,_,component,obstruction⟩ := cover v hv
  exact obstruction (square_of_direction rn component row)

/-- Form the complementary modulus from distinct supplied witnesses. If each
witness is at most `B`, its size is at most `B` to the number of distinct tests. -/
theorem filter_product {N r : ℤ} (rn : r≠0) (menu : Finset (ℤ × ℤ)) (primeFor : ℤ × ℤ → ℕ)
    {B : ℕ} (cert : ∀ v∈menu, (primeFor v).Prime ∧ primeFor v≤B ∧
      ¬IsSquare ((N*v.1*v.2:ℤ):ZMod (primeFor v))) :
    let P := menu.image primeFor
    let T := ∏ ℓ ∈ P, ℓ
    T≤B^P.card ∧ ∀ j : ℤ, ∀ v∈menu, ¬r*(T:ℤ) ∣ (r*v.1)*j^2-(r*v.2)*N := by
  intro P T
  have cap : T ≤ ∏ _ℓ ∈ P, B := by
    apply prod_le_prod' (fun ℓ h => ?_)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact (cert v hv).2.1
  refine ⟨by simpa using cap,exclude_menu rn menu ?_⟩
  intro v hv
  obtain ⟨prime,_,obstruction⟩ := cert v hv
  refine ⟨primeFor v,prime,?_,obstruction⟩
  exact_mod_cast (dvd_prod_of_mem (fun ℓ : ℕ => ℓ) (mem_image_of_mem primeFor hv) : primeFor v ∣ T)

/-- The factor `p` occurs only once when `0<de<p` and `p,q` are distinct primes. -/
theorem positive_nonsquare {p q d e : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pos : 0<d*e) (small : d*e<p) : ¬IsSquare (p*q*d*e) := by
  intro sqr
  obtain ⟨z,hz⟩ := sqr.exists_sq
  have div : p ∣ z^2 := ⟨q*d*e,by linear_combination -hz⟩
  obtain ⟨k,hk⟩ := pp.dvd_of_dvd_pow div
  have cancelp : q*(d*e)=p*(k^2) := by
    apply Nat.eq_of_mul_eq_mul_left pp.pos
    rw [hk] at hz; linear_combination hz
  rcases pp.dvd_mul.mp (show p ∣ q*(d*e) from ⟨_,cancelp⟩) with divides|divides
  · exact ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp divides)
  · exact Nat.not_dvd_of_pos_of_lt pos small divides

/-- Character level; it need not be the primitive conductor. -/
def level (D : ℤ) := 4*D.natAbs

private theorem odd_of_coprime {D : ℤ} {a : ℕ} (cop : a.Coprime (level D)) : Odd a :=
  Nat.coprime_two_right.mp (cop.symm.of_dvd_left (show 2 ∣ level D from ⟨2*D.natAbs,by unfold level; ring⟩)).symm

private theorem sign_unit {D : ℤ} [NeZero (level D)] (v : (ZMod (level D))ˣ) :
    (v:ZMod (level D)).val.Coprime (level D) := (ZMod.isUnit_iff_coprime _ _).mp
      (by simpa only [ZMod.natCast_zmod_val] using v.isUnit)

/-- The denominator Jacobi symbol on units is multiplicative at level `4|D|`,
including for a negative numerator. -/
noncomputable def signHom (D : ℤ) (nz : D≠0) : (ZMod (level D))ˣ →* ℤ := by
  have dp := Int.natAbs_pos.mpr nz
  letI : Fact (1<level D) := ⟨by dsimp [level]; omega⟩
  letI : NeZero (level D) := ⟨by dsimp [level]; omega⟩
  exact {
    toFun := fun v => jacobiSym D (v:ZMod (level D)).val
    map_one' := by simp [ZMod.val_one]
    map_mul' := by
      intro x y
      have ox := odd_of_coprime (sign_unit x)
      have oy := odd_of_coprime (sign_unit y)
      change jacobiSym D ((x:ZMod (level D))*(y:ZMod (level D))).val = _
      rw [ZMod.val_mul]
      exact (jacobiSym.mod_right D (ox.mul oy)).symm.trans (jacobiSym.mul_right' D ox.pos.ne' oy.pos.ne') }

theorem sign_at {D : ℤ} (nz : D≠0) (a : ℕ) (unit : a.Coprime (level D)) :
    signHom D nz (ZMod.unitOfCoprime a unit)=jacobiSym D a := by
  change jacobiSym D ((a:ZMod (level D)).val)=_
  rw [ZMod.val_natCast]
  exact (jacobiSym.mod_right D (odd_of_coprime unit)).symm

/-- A negative numerator `−h` has negative symbol at `4h−1`: at this odd
denominator `h` has the explicit square representative `(2h)²`. -/
theorem negative_witness {h : ℕ} (hp : 0<h) :
    (4*h-1).Coprime (4*h) ∧ jacobiSym (-(h:ℤ)) (4*h-1)= -1 := by
  let a := 4*h-1
  have cop : a.Coprime (4*h) := (Nat.coprime_self_sub_left (by omega : 1≤4*h)).mpr (by simp)
  have oa : Odd a := Nat.odd_iff.mpr (by dsimp [a]; omega)
  have odd4 : a%4=3 := by dsimp [a]; omega
  have castA : (a:ℤ)=4*(h:ℤ)-1 := by dsimp [a]; omega
  have factor : 2*h ∣ 4*h := ⟨2,by ring⟩
  have cs := cop.symm.of_dvd_left factor
  have csi : ((2*(h:ℤ)):ℤ).gcd a=1 := by exact_mod_cast cs.gcd_eq_one
  have same : (h:ℤ) ≡ (2*(h:ℤ))^2 [ZMOD a] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨h,by rw [castA]; ring⟩
  refine ⟨cop,?_⟩
  change jacobiSym (-(h:ℤ)) a= -1
  rw [jacobiSym.neg _ oa,ZMod.χ₄_nat_three_mod_four odd4,jacobiSym.mod_left' same,jacobiSym.sq_one' csi]
  norm_num

/-- Nonprincipal sign on an explicit unit. For positive `D`, nonsquareness
means nonsquareness in the integers; for negative `D`, use the preceding unit. -/
theorem signed_witness {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs) :
    ∃ a : ℕ, a.Coprime (level D) ∧ jacobiSym D a= -1 := by
  rcases lt_or_gt_of_ne nz with neg|pos
  · obtain ⟨cop,sig⟩ := negative_witness (Int.natAbs_pos.mpr nz)
    exact ⟨_,cop,by rwa [Int.ofNat_natAbs_of_nonpos neg.le,neg_neg] at sig⟩
  · obtain ⟨a,_,cop,sig⟩ := NonsquareJacobiWitness.exists_coprime (Int.natAbs_pos.mpr nz)
      (ns pos) (show 0<level D by dsimp [level]; have := Int.natAbs_pos.mpr nz; omega)
    exact ⟨a,cop.symm,by rwa [Int.natAbs_of_nonneg pos.le] at sig⟩

/-- Elementary fallback: one full period already contains an odd obstruction
prime, with no analytic input. Its numerical size can be far too large to scan. -/
theorem prime_in_period {D : ℤ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2<ℓ ∧ ℓ<level D ∧ ℓ.Coprime (level D) ∧ ¬IsSquare (D:ZMod ℓ) := by
  obtain ⟨a,unit,bad⟩ := signed_witness nz ns
  have red : jacobiSym D (a % level D)= -1 := (jacobiSym.mod_right D (odd_of_coprime unit)).symm.trans bad
  have cop : (a % level D).Coprime (level D) := by
    unfold Nat.Coprime at *; rwa [←Nat.gcd_rec,Nat.gcd_comm]
  have dp : 0<level D := by dsimp [level]; have := Int.natAbs_pos.mpr nz; omega
  obtain ⟨ℓ,prime,div,negative⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one red
  have wc := cop.of_dvd_left div
  have odd := odd_of_coprime wc
  exact ⟨ℓ,prime,by have := prime.two_le; have := Nat.odd_iff.mp odd; omega,
    (Nat.le_of_dvd (odd_of_coprime cop).pos div).trans_lt (Nat.mod_lt _ dp),wc,
    ZMod.nonsquare_of_jacobiSym_eq_neg_one negative⟩

/-- Given an outside-subgroup bound at the correct signed-character level,
there is an odd obstruction prime within that bound. The conclusion makes
no claim that the prime already divides a preassigned filter modulus. -/
theorem prime_from_outside {D : ℤ} {B : ℕ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs)
    (outside : SmallPrimeOutside (level D) B) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2<ℓ ∧ ℓ≤B ∧ ℓ.Coprime (level D) ∧ ¬IsSquare (D:ZMod ℓ) := by
  obtain ⟨a,cop,negative⟩ := signed_witness nz ns
  have proper : (signHom D nz).ker≠⊤ := by
    intro eq
    have inside : ZMod.unitOfCoprime a cop ∈ (signHom D nz).ker := eq ▸ Subgroup.mem_top _
    have h := MonoidHom.mem_ker.mp inside
    rw [sign_at nz a cop,negative] at h; contradiction
  obtain ⟨ℓ,prime,bound,unit,miss⟩ := outside _ proper
  have odd := odd_of_coprime unit
  have neq : jacobiSym D ℓ ≠ 1 := fun pos => miss (MonoidHom.mem_ker.mpr ((sign_at nz ℓ unit).trans pos))
  have gcd : D.gcd ℓ=1 := by
    change D.natAbs.gcd ℓ=1
    exact (unit.symm.of_dvd_left (show D.natAbs ∣ level D from dvd_mul_left ..)).gcd_eq_one
  have neg : jacobiSym D ℓ= -1 := by
    rcases jacobiSym.trichotomy D ℓ with h|h|h
    · exact (jacobiSym.ne_zero gcd h).elim
    · exact (neq h).elim
    · exact h
  exact ⟨ℓ,prime,by have := prime.two_le; have := Nat.odd_iff.mp odd; omega,bound,unit,
    ZMod.nonsquare_of_jacobiSym_eq_neg_one neg⟩

theorem prime_from_real_bound {D : ℤ} {x : ℝ} (nz : D≠0) (ns : 0<D → ¬IsSquare D.natAbs)
    (positive : 0≤x) (outside : LeastPrimeBoundInterface.RealOutside (level D) x) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2<ℓ ∧ ℓ≤⌊x⌋₊ ∧ ℓ.Coprime (level D) ∧ ¬IsSquare (D:ZMod ℓ) :=
  prime_from_outside nz ns ((LeastPrimeBoundInterface.floor_iff positive).mp outside)

/-- Apply the outside-subgroup hypothesis to the unmodified signed radicand
of a small direction at a semiprime. The level includes every prime dividing it. -/
theorem semiprime_witness {p q d : ℕ} {e : ℤ} {B : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ne : p≠q) (pos : 0<d*e.natAbs) (small : d*e.natAbs<p)
    (outside : SmallPrimeOutside (level ((p*q*d:ℕ)*e)) B) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ 2<ℓ ∧ ℓ≤B ∧ ℓ.Coprime (level ((p*q*d:ℕ)*e)) ∧
      ¬IsSquare (((p*q*d:ℕ):ZMod ℓ)*(e:ZMod ℓ)) := by
  let D : ℤ := (p*q*d:ℕ)*e
  have value : D.natAbs=p*q*d*e.natAbs := by simp [D,Int.natAbs_mul]
  have nz : D≠0 := by
    apply Int.natAbs_ne_zero.mp
    rw [value,mul_assoc]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) pos.ne'
  have ns : ¬IsSquare D.natAbs := value ▸ positive_nonsquare pp qp ne pos small
  obtain ⟨ℓ,prime,odd,bound,unit,reject⟩ := prime_from_outside nz (fun _ => ns) outside
  exact ⟨ℓ,prime,odd,bound,unit,by simpa [D] using reject⟩

/-- The same filter prime rejects both signs on `221=13·17` at `d=1`, `e=±1`. -/
theorem control : ¬IsSquare (221:ZMod 29) ∧ ¬IsSquare (-221:ZMod 29) := by
  constructor <;> unfold IsSquare <;> decide +kernel

end PrimeFactors.ProjectedSlopeNonresidues
