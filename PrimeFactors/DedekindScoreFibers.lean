import PrimeFactors.DedekindLaneRanking
import PrimeFactors.ResidueCount
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite

/-! Fractional parts of the normalized, reciprocity-defined Dedekind score.
Girstmair's equality modulo integers gives a local spacing obstruction and an
exact count for the fiber above any unit of a product of distinct primes. -/
namespace PrimeFactors.DedekindScoreFibers

open DedekindLaneRanking

noncomputable def trace {n : ℕ} (a : (ZMod n)ˣ) : ZMod n := (a : ZMod n) + (↑a⁻¹ : ZMod n)

private theorem score_numerator {a n : ℕ} (pos : 0 < n) (cop : a.Coprime n) :
    ∃ d : ℤ, (n : ℚ) * score a n = d ∧ (d : ZMod n) = trace (ZMod.unitOfCoprime a cop) := by
  obtain ⟨d,z,hd,hz⟩ := numerator a n pos cop
  refine ⟨d,hd,?_⟩
  let u := ZMod.unitOfCoprime a cop
  apply u.isUnit.mul_left_cancel
  have eq := congrArg (fun x : ℤ => (x : ZMod n)) hz
  simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_pow,Int.cast_one,
    ZMod.natCast_self,mul_zero,add_zero] at eq
  change (a : ZMod n) * d = (u : ZMod n) * ((u : ZMod n) + ↑u⁻¹)
  rw [mul_add,u.mul_inv]
  simpa only [pow_two] using eq

/-- Two actual fractional parts agree exactly when the two modular traces agree. -/
theorem fraction_iff_trace {a b n : ℕ} (pos : 0 < n) (ca : a.Coprime n) (cb : b.Coprime n) :
    Int.fract (score a n) = Int.fract (score b n) ↔
      trace (ZMod.unitOfCoprime a ca) = trace (ZMod.unitOfCoprime b cb) := by
  obtain ⟨d,hd,rd⟩ := score_numerator pos ca
  obtain ⟨f,hf,rf⟩ := score_numerator pos cb
  rw [Int.fract_eq_fract,←rd,←rf,eq_comm (a:=(d:ZMod n)),
    ZMod.intCast_eq_intCast_iff_dvd_sub]
  have np : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,?_⟩
    exact_mod_cast (show (d : ℚ)-f=(n : ℚ)*z by rw [←hd,←hf,←hz]; ring)
  · rintro ⟨z,hz⟩
    refine ⟨z,mul_left_cancel₀ np ?_⟩
    rw [mul_sub,hd,hf]
    exact_mod_cast hz

private theorem multiplied_gap {n : ℕ} (u v : (ZMod n)ˣ) :
    ((u : ZMod n)*(v : ZMod n))*(trace v-trace u) =
      ((v : ZMod n)-(u : ZMod n))*((u : ZMod n)*(v : ZMod n)-1) := by
  unfold trace
  linear_combination (u : ZMod n)*v.mul_inv - (v : ZMod n)*u.mul_inv

/-- Equality modulo integers in a form that requires no inverse or rational arithmetic. -/
theorem fraction_iff_product {a b n : ℕ} (pos : 0 < n) (ca : a.Coprime n) (cb : b.Coprime n) :
    Int.fract (score a n) = Int.fract (score b n) ↔
      ((b : ZMod n)-a)*((a : ZMod n)*b-1) = 0 := by
  let u := ZMod.unitOfCoprime a ca
  let v := ZMod.unitOfCoprime b cb
  rw [fraction_iff_trace pos ca cb]
  change trace u = trace v ↔ ((v : ZMod n)-u)*((u : ZMod n)*v-1)=0
  rw [←multiplied_gap u v,←Units.val_mul]
  constructor
  · intro h
    rw [h,sub_self,mul_zero]
  · intro h
    exact (sub_eq_zero.mp ((u*v).isUnit.mul_left_cancel (h.trans (mul_zero _).symm))).symm

/-- A gap shorter than the least prime divisor can only lead to a global inverse. -/
theorem short_gap {a b n : ℕ} (pos : 0 < n) (ca : a.Coprime n) (cb : b.Coprime n)
    (lt : a < b) (short : b-a < n.minFac) :
    Int.fract (score a n) = Int.fract (score b n) ↔ a*b ≡ 1 [MOD n] := by
  have cop := (Nat.coprime_of_lt_minFac (Nat.sub_ne_zero_of_lt lt) short).symm
  have unit := (ZMod.isUnit_iff_coprime (b-a) n).mpr cop
  rw [Nat.cast_sub lt.le] at unit
  rw [fraction_iff_product pos ca cb,←ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_mul]
  exact ⟨fun h => sub_eq_zero.mp (unit.mul_left_cancel (h.trans (mul_zero _).symm)),
    fun h => by rw [h,sub_self,mul_zero]⟩

/-- All positive unit representatives through the smaller prime have distinct
fractional parts, even though monotone ranking has a smaller proven window. -/
theorem injective_prefix {a b p q : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p ≤ q)
    (ha : 0 < a) (lt : a < b) (cap : b ≤ p) (ca : a.Coprime (p*q)) (cb : b.Coprime (p*q)) :
    Int.fract (score a (p*q)) ≠ Int.fract (score b (p*q)) := by
  have minp : (p*q).minFac=p := by
    have prime := Nat.minFac_prime (show p*q ≠ 1 by nlinarith [hp.two_le, hq.two_le])
    rcases prime.dvd_mul.mp (Nat.minFac_dvd (p*q)) with left|right
    · exact (Nat.prime_dvd_prime_iff_eq prime hp).mp left
    · have eq := (Nat.prime_dvd_prime_iff_eq prime hq).mp right
      have le := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
      omega
  have pos := Nat.mul_pos hp.pos hq.pos
  have low : 1 < a*b := by nlinarith [Nat.mul_le_mul_right b (show 1≤a by omega)]
  have high : a*b < p*q := Nat.mul_lt_mul_of_lt_of_le (lt.trans_le cap) (cap.trans order) (by omega)
  intro same
  have eq := (short_gap pos ca cb lt (by omega)).mp same
  change (a*b)%(p*q)=1%(p*q) at eq
  rw [Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt (by omega : 1 < p*q)] at eq
  omega

/-- A product-defined interval with no fractional collisions under a two-to-one balance promise. -/
theorem balanced_prefix {a b p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (order : p ≤ q)
    (balanced : q ≤ 2*p) (room : 2*B^2 ≤ p*q) (ha : 0 < a) (lt : a < b) (cap : b ≤ B)
    (ca : a.Coprime (p*q)) (cb : b.Coprime (p*q)) :
    Int.fract (score a (p*q)) ≠ Int.fract (score b (p*q)) := by
  apply injective_prefix hp hq order ha lt (cap.trans _) ca cb
  exact Nat.mul_self_le_mul_self_iff.mp (by nlinarith only [room,Nat.mul_le_mul_left p balanced])

/-- A unit's actual fractional score, using its canonical representative. -/
noncomputable def fraction {n : ℕ} (u : (ZMod n)ˣ) : ℚ := Int.fract (score (u : ZMod n).val n)

private theorem unit_trace {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    ZMod.unitOfCoprime (u : ZMod n).val (ZMod.val_coe_unit_coprime u) = u :=
  Units.ext (ZMod.natCast_zmod_val _)

private theorem fraction_eq_iff {n : ℕ} [NeZero n] (u v : (ZMod n)ˣ) :
    fraction u = fraction v ↔ trace u = trace v := by
  unfold fraction
  rw [fraction_iff_trace (NeZero.pos n) (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime v),
    unit_trace,unit_trace]

/-- At each prime a coordinate can stay fixed or invert. -/
private theorem local_iff {p : ℕ} [Fact p.Prime] (u v : (ZMod p)ˣ) :
    trace v = trace u ↔ v = u ∨ v = u⁻¹ := by
  have multiplied := multiplied_gap u v
  constructor
  · intro same
    rw [same,sub_self,mul_zero] at multiplied
    rcases mul_eq_zero.mp multiplied.symm with left|right
    · exact Or.inl (Units.ext (sub_eq_zero.mp left))
    · right
      apply mul_left_cancel (a:=u)
      exact Units.ext ((sub_eq_zero.mp right).trans u.mul_inv.symm)
  · rintro (rfl|rfl)
    · rfl
    · change (↑u⁻¹ : ZMod p) + (↑(u⁻¹)⁻¹ : ZMod p) = (u : ZMod p) + (↑u⁻¹ : ZMod p)
      rw [inv_inv,add_comm]

noncomputable def coordinates {p q : ℕ} (cop : p.Coprime q) :
    (ZMod (p*q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder cop).toMulEquiv).trans MulEquiv.prodUnits

private theorem trace_coordinates {p q : ℕ} (cop : p.Coprime q) (u : (ZMod (p*q))ˣ) :
    ZMod.chineseRemainder cop (trace u) =
      (trace (coordinates cop u).1, trace (coordinates cop u).2) := by
  rw [trace,map_add]
  rfl

theorem fiber_coordinates {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (u v : (ZMod (p*q))ˣ) :
    fraction v = fraction u ↔
      ((coordinates cop v).1=(coordinates cop u).1 ∨ (coordinates cop v).1=(coordinates cop u).1⁻¹) ∧
      ((coordinates cop v).2=(coordinates cop u).2 ∨ (coordinates cop v).2=(coordinates cop u).2⁻¹) := by
  rw [fraction_eq_iff,←(ZMod.chineseRemainder cop).injective.eq_iff,
    trace_coordinates,trace_coordinates,Prod.mk.injEq,local_iff,local_iff]

private theorem self_inverse_iff {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    u = u⁻¹ ↔ (u : ZMod p)=1 ∨ (u : ZMod p) = -1 := by
  have eq : u=u⁻¹ ↔ (u : ZMod p)^2=1 := by
    constructor
    · intro h
      rw [pow_two]
      calc (u : ZMod p) * u = (u : ZMod p) * ↑u⁻¹ := congrArg (fun v : (ZMod p)ˣ => (u : ZMod p)*v) h
           _ = 1 := u.mul_inv
    · intro h
      apply mul_left_cancel (a:=u)
      apply Units.ext
      exact (by simpa only [pow_two] using h : (u : ZMod p)*(u : ZMod p)=1).trans u.mul_inv.symm
  rw [eq,sq_eq_one_iff]

/-- One local choice at either sign of one, otherwise two. -/
noncomputable def choices {p : ℕ} (u : (ZMod p)ˣ) : ℕ :=
  if (u : ZMod p)=1 ∨ (u : ZMod p) = -1 then 1 else 2

private theorem local_count {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    Nat.card {v : (ZMod p)ˣ // v=u ∨ v=u⁻¹} = choices u := by
  classical
  have eq : (Finset.univ.filter (fun v : (ZMod p)ˣ => v=u ∨ v=u⁻¹)) = {u,u⁻¹} := by
    ext v
    simp
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,eq]
  by_cases same : u=u⁻¹
  · rw [choices,if_pos ((self_inverse_iff u).mp same),←same]
    simp
  · rw [choices,if_neg (fun h => same ((self_inverse_iff u).mpr h)),Finset.card_pair same]

/-- Exact cardinality of an actual fractional-score fiber, including residues
which are +1 at one prime and -1 at the other. -/
theorem fiber_card {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (u : (ZMod (p*q))ˣ) :
    Nat.card {v : (ZMod (p*q))ˣ // fraction v = fraction u} =
      choices (coordinates cop u).1 * choices (coordinates cop u).2 := by
  rw [←local_count,←local_count,←Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.trans ?_ Equiv.subtypeProdEquivProd
  apply (coordinates cop).toEquiv.subtypeEquiv
  intro v
  exact fiber_coordinates cop u v

/-- The nontrivial candidates are exactly the fractional fiber after removing
the two global orientations, counted once when they coincide. -/
theorem mixed_card {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (u : (ZMod (p*q))ˣ) :
    Nat.card {v : (ZMod (p*q))ˣ // fraction v = fraction u ∧ v ≠ u ∧ v ≠ u⁻¹} =
      choices (coordinates cop u).1 * choices (coordinates cop u).2 -
        (if u = u⁻¹ then 1 else 2) := by
  classical
  let F := Finset.univ.filter fun v : (ZMod (p*q))ˣ => fraction v = fraction u
  let T : Finset (ZMod (p*q))ˣ := {u,u⁻¹}
  have inverse : fraction u⁻¹ = fraction u := by
    apply (fraction_eq_iff ..).mpr
    change (↑u⁻¹ : ZMod (p*q)) + (↑(u⁻¹)⁻¹ : ZMod (p*q)) = (u : ZMod (p*q)) + (↑u⁻¹ : ZMod (p*q))
    rw [inv_inv,add_comm]
  have sub : T ⊆ F := by
    intro v hv
    rcases Finset.mem_insert.mp hv with fixed|other
    · simp [F,fixed]
    · rw [Finset.mem_singleton.mp other]
      simp [F,inverse]
  have size : F.card = choices (coordinates cop u).1 * choices (coordinates cop u).2 := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_subtype] using fiber_card cop u
  have two : T.card = (if u=u⁻¹ then 1 else 2) := by
    by_cases same : u=u⁻¹
    · simp [T,←same]
    · simp [T,same]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←size,←two,←Finset.card_sdiff sub]
  congr 1
  ext v
  simp [F,T,not_or]

/-- At most two mixed partners can exist for one argument. This bound applies
before any test of equality of the whole rational scores. -/
theorem at_most_two_mixed {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (u : (ZMod (p*q))ˣ) :
    Nat.card {v : (ZMod (p*q))ˣ // fraction v = fraction u ∧ v ≠ u ∧ v ≠ u⁻¹} ≤ 2 := by
  rw [mixed_card cop u]
  by_cases same : u = u⁻¹
  · have eq := congrArg (coordinates cop) same
    rw [map_inv] at eq
    have ep := (self_inverse_iff _).mp (congrArg Prod.fst eq)
    have eq' := (self_inverse_iff _).mp (congrArg Prod.snd eq)
    simp only [choices,if_pos ep,if_pos eq',if_pos same]
    decide
  · have bound (v : (ZMod p)ˣ) : choices v ≤ 2 := by unfold choices; split <;> decide
    have bound' (v : (ZMod q)ˣ) : choices v ≤ 2 := by unfold choices; split <;> decide
    have := Nat.mul_le_mul (bound (coordinates cop u).1) (bound' (coordinates cop u).2)
    rw [if_neg same]
    omega

/-- Two four-element fractional fibers modulo 403. The first pair agrees
as rational numbers, while the second pair differs by 168. Both gaps are 13. -/
theorem mixed_controls :
    score 28 403 = 5742/403 ∧ score 41 403 = 5742/403 ∧
    score 121 403 = 15042/403 ∧ score 134 403 = -(52662/403) := by
  norm_num [score.eq_def 28 403, score.eq_def 403 28, score.eq_def 28 11, score.eq_def 11 6,
    score.eq_def 6 5, score.eq_def 5 1, score.eq_def 41 403, score.eq_def 403 41,
    score.eq_def 41 34, score.eq_def 34 7, score.eq_def 7 6, score.eq_def 6 1, score.eq_def 121 403, score.eq_def 403 121, score.eq_def 121 40,
    score.eq_def 40 1, score.eq_def 134 403, score.eq_def 403 134, score.eq_def 134 1, mainTerm]

end PrimeFactors.DedekindScoreFibers
