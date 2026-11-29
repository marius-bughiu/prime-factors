import PrimeFactors.GaussianSemiprimeShell
import PrimeFactors.FixedWidthSquareDecisionWheel

/-! # Isolated two-square shells at prime products

Within a unit progression a further unit progression can exclude every
prescribed nonzero offset from the sums of two squares. Each offset gets its
own inert prime divisor with exponent one. Dirichlet's theorem then realizes
different prime-factor residues at the center. The progression depends on
the prescribed window.

For the classical use of congruences to produce long gaps, see
[Dietmann, Elsholtz, Kalmynin, Konyagin and Maynard](https://doi.org/10.1093/imrn/rnac130).
-/

namespace PrimeFactors.IsolatedTwoSquareShells

open Finset DivisorPrefixModFour
open private PrimeFactors.DivisorPrefixModFour.wedge_jump from PrimeFactors.DivisorPrefixModFour
open private PrimeFactors.SingleSquareSumModSixteen.square_local
  PrimeFactors.SingleSquareSumModSixteen.localBit from PrimeFactors.SingleSquareSumModSixteen

/-- The shell includes axes and the diagonal. -/
def Represented (n : ℕ) : Prop := ∃ x y : ℕ, n = x^2 + y^2

private theorem inert_once {n p : ℕ} (hp : p.Prime) (inert : p % 4 = 3)
    (divides : p ∣ n) (simple : ¬p^2 ∣ n) : ¬Represented n := by
  have pos : n ≠ 0 := by rintro rfl; exact simple (dvd_zero _)
  have low : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization pos).mp (by simpa)
  have high : ¬2 ≤ n.factorization p := fun e => simple ((hp.pow_dvd_iff_le_factorization pos).mpr e)
  intro representation
  have even := Nat.eq_sq_add_sq_iff.mp representation hp inert
  rw [← Nat.factorization_def n hp] at even
  obtain ⟨k, hk⟩ := even
  omega

private theorem inert_obstruction {n p : ℕ} (hp : p.Prime) (inert : p % 4 = 3)
    (cls : n ≡ p [MOD p^2]) : ¬Represented n := by
  have small : p < p^2 := by nlinarith only [hp.one_lt, Nat.mul_le_mul_left p hp.two_le]
  apply inert_once hp inert ((cls.dvd_iff (dvd_pow_self p (by decide))).mpr dvd_rfl)
  exact fun hd => (Nat.not_dvd_of_pos_of_lt hp.pos small) ((cls.dvd_iff dvd_rfl).mp hd)

private theorem new_residue {p h i : ℕ} (hp : p.Prime) (ph : h < p) (pi : i < p) (ne : i ≠ h) :
    (p+h-i).Coprime (p^2) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  rintro ⟨k, mul⟩
  have near : p*k < p*2 := by omega
  have cap := (Nat.mul_lt_mul_left hp.pos).mp near
  interval_cases k <;> simp at mul <;> omega

/-- Offsets are encoded as i−h. A common anchor h permits any finite
set of positive and negative offsets without truncated subtraction. -/
theorem progression (h : ℕ) (S : Finset ℕ) (away : h ∉ S)
    {T r : ℕ} (pos : 0 < T) (unit : r.Coprime T) :
    ∃ M R : ℕ, 0 < M ∧ T ∣ M ∧ R ≡ r [MOD T] ∧ R.Coprime M ∧
      ∀ N, N ≡ R [MOD M] → ∀ i ∈ S, ∀ n, n+h = N+i → ¬Represented n := by
  induction S using Finset.induction_on with
  | empty => exact ⟨T, r, pos, dvd_rfl, .rfl, unit, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M, R, mp, factor, old, cop, excluded⟩ := ih (fun hm => away (mem_insert_of_mem hm))
    have distinct : i ≠ h := by rintro rfl; exact away (mem_insert_self _ _)
    obtain ⟨p, gt, pp, residue⟩ := Nat.forall_exists_prime_gt_and_eq_mod
      (by decide : IsUnit (3 : ZMod 4)) (M+h+i)
    have large : M < p := by omega
    have ph : h < p := by omega
    have pi : i < p := by omega
    have inert : p % 4 = 3 := (ZMod.natCast_eq_natCast_iff p 3 4).mp residue
    have other : M.Coprime (p^2) :=
      (pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt mp large)).symm.pow_right _
    let s := p+h-i
    let x := Nat.chineseRemainder other R s
    have left : x.val ≡ R [MOD M] := x.property.1
    have right : x.val ≡ s [MOD p^2] := x.property.2
    have cop1 : x.val.Coprime M := left.gcd_eq.trans cop
    have cop2 : x.val.Coprime (p^2) := right.gcd_eq.trans (new_residue pp ph pi distinct)
    have leftDiv : M ∣ M*p^2 := dvd_mul_right ..
    have rightDiv : p^2 ∣ M*p^2 := dvd_mul_left ..
    refine ⟨M*p^2, x.val, Nat.mul_pos mp (pow_pos pp.pos _), factor.trans leftDiv,
      (left.of_dvd factor).trans old, cop1.mul_right cop2, ?_⟩
    intro N hn j hj n eq
    rcases mem_insert.mp hj with rfl | former
    · apply inert_obstruction pp inert
      have shifted := ((hn.of_dvd rightDiv).trans right).add_right j
      have add : s+j = p+h := by dsimp [s]; omega
      rw [←eq, add] at shifted
      exact Nat.ModEq.add_right_cancel' h shifted
    · exact excluded N ((hn.of_dvd leftDiv).trans left) j former n eq

/-- Both center classes occur above every bound in the very same progression.
The first clause constrains all its centers, including composite centers. -/
theorem isolation (h : ℕ) (S : Finset ℕ) (away : h ∉ S) :
    ∃ M R : ℕ, 0 < M ∧ 8 ∣ M ∧ R ≡ 1 [MOD 8] ∧ R.Coprime M ∧
      (∀ N, N ≡ R [MOD M] → ∀ i ∈ S, ∀ n, n+h = N+i → ¬Represented n) ∧
      ∀ a, a = 1 ∨ a = 3 → ∀ B, ∃ p q : ℕ,
        B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ p*q ≡ R [MOD M] ∧ p%8 = a ∧ q%8 = a := by
  obtain ⟨M, R, mp, eight, residue, unit, empty⟩ :=
    progression h S away (by decide : 0 < 8) (by decide : Nat.Coprime 1 8)
  refine ⟨M, R, mp, eight, residue, unit, empty, ?_⟩
  letI : NeZero M := ⟨mp.ne'⟩
  intro a selected B
  have odd : a.Coprime 8 := by rcases selected with rfl | rfl <;> decide
  obtain ⟨p, q, above, lt, pp, qp, center, first⟩ :=
    SquareDecisionWheelObstruction.realize_factor eight unit odd B
  have product : (p*q)%8 = 1 := (center.of_dvd eight).trans residue
  have self : a%8 = a := by rcases selected with rfl | rfl <;> decide
  have p8 : p%8 = a := (show p%8 = a%8 from first).trans self
  rw [Nat.mul_mod, p8] at product
  have q8 : q%8 = a := by
    rcases selected with rfl | rfl <;> omega
  exact ⟨p, q, above, lt, pp, qp, center, p8, q8⟩

/-- Natural increase in the number of strict wedge points. -/
noncomputable def jump (n : ℕ) := (wedge n).card - (wedge (n-1)).card

theorem jump_of_empty {n : ℕ} (none : ¬Represented n) : jump n = 0 := by
  by_cases zero : n = 0
  · simp [jump, zero]
  · apply Nat.sub_eq_zero_of_le
    apply le_of_not_gt
    intro high
    obtain ⟨a, b, _, _, eq⟩ := PrimeFactors.DivisorPrefixModFour.wedge_jump (Nat.pos_of_ne_zero zero) |>.mp high
    exact none ⟨a, b, eq.symm⟩

/-- Center representability and the selected square decision agree for these
two classes, without assuming Jacobi's representation-counting formula. -/
theorem readout {a p q : ℕ} (sel : a = 1 ∨ a = 3) (pp : p.Prime) (qp : q.Prime)
    (lt : p < q) (p8 : p%8 = a) (q8 : q%8 = a) :
    (p*q)%8 = 1 ∧ (p+q)%8 = 2*a ∧
    (SingleSquareSumModSixteen.SquareAnswer (p*q) ↔ a=1) ∧
    (Represented (p*q) ↔ a=1) ∧ (0 < jump (p*q) ↔ a=1) := by
  have prod8 : (p*q)%8 = 1 := by rw [Nat.mul_mod, p8, q8]; rcases sel with rfl | rfl <;> decide
  have sum8 : (p+q)%8 = 2*a := by rw [Nat.add_mod, p8, q8]; rcases sel with rfl | rfl <;> decide
  have one : (p*q)%4 = 1 := by omega
  have po : p ≠ 2 := by rcases sel with rfl | rfl <;> omega
  have qo : q ≠ 2 := by rcases sel with rfl | rfl <;> omega
  have root := PrimeFactors.SingleSquareSumModSixteen.square_local pp qp lt.ne po qo
  have decision : SingleSquareSumModSixteen.SquareAnswer (p*q) ↔ a=1 := by
    rw [root]
    simp only [PrimeFactors.SingleSquareSumModSixteen.localBit, one, if_true, decide_eq_true_eq]
    rcases sel with rfl | rfl <;> omega
  have sq := DivisorPrefixParity.adjacent_eight pp qp lt po qo one
  have rep := adjacent_eight pp qp lt po qo one
  have inc := adjacent_wedge pp qp lt po qo one
  have rootRep : Represented (p*q) ↔ SingleSquareSumModSixteen.SquareAnswer (p*q) := by
    rw [SingleSquareSumModSixteen.SquareAnswer, SingleSquareSumModSixteen.radicand, if_pos one]
    simpa only [Int.cast_neg, Int.cast_one] using rep.symm.trans sq
  exact ⟨prod8, sum8, decision, rootRep.trans decision,
    (Nat.sub_pos_iff_lt.trans (inc.symm.trans rep)).trans (rootRep.trans decision)⟩

/-- The center has exactly two strict representations for split primes and none
for inert primes. The positive case uses Gaussian multiplication. -/
theorem center_count {a p q : ℕ} (sel : a = 1 ∨ a = 3)
    (pp : p.Prime) (qp : q.Prime) (lt : p < q) (p8 : p%8 = a) (q8 : q%8 = a) :
    jump (p*q) = if a = 1 then 2 else 0 := by
  rcases sel with rfl | rfl
  · exact GaussianSemiprimeShell.jump_two pp qp lt.ne (by omega) (by omega)
  · simp only [show (3:ℕ) ≠ 1 by decide, if_false]
    apply jump_of_empty
    exact fun rep => (by decide : (3:ℕ) ≠ 1) ((readout (Or.inr rfl) pp qp lt p8 q8).2.2.2.1.mp rep)

/-- A finitely supported weighted average on an isolated window retains
exactly its central coefficient times the jump. This also covers signed weights. -/
theorem weighted (h N : ℕ) (hN : h ≤ N) (S : Finset ℕ) (away : h ∉ S)
    (empty : ∀ i ∈ S, ∀ n, n+h = N+i → ¬Represented n) (w : ℕ → ℝ) :
    (∑ i ∈ insert h S, w i * (jump (N+i-h) : ℝ)) = w h * jump N := by
  rw [sum_insert (by assumption)]
  have zero : (∑ i ∈ S, w i * (jump (N+i-h) : ℝ)) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [jump_of_empty (empty i hi _ (by omega)), Nat.cast_zero, mul_zero]
  rw [zero, add_zero, Nat.add_sub_cancel]

/-- For positive center weight c, the two possible readings 0 and 2c
have intersecting closed error intervals exactly at error c or larger. -/
theorem shared_reading_iff {c e : ℝ} (center : 0 ≤ c) :
    (∃ y : ℝ, |y| ≤ e ∧ |y-2*c| ≤ e) ↔ c ≤ e := by
  constructor
  · rintro ⟨y, first, second⟩
    obtain ⟨_, hi⟩ := abs_le.mp first
    obtain ⟨lo, _⟩ := abs_le.mp second
    linarith
  · intro overlap
    refine ⟨c, by rwa [abs_of_nonneg center], ?_⟩
    simpa only [show c-2*c = -c by ring, abs_neg, abs_of_nonneg center] using overlap

private theorem no_three {n : ℕ} (three : n%4 = 3) : ¬Represented n := by
  rintro ⟨x, y, rfl⟩
  have modulo : ((x^2+y^2 : ℕ) : ZMod 4) = 3 :=
    (ZMod.natCast_eq_natCast_iff (x^2+y^2) 3 4).mpr three
  push_cast at modulo
  exact (by decide +kernel : ∀ a b : ZMod 4, a^2+b^2 ≠ 3) x y modulo

/-- All four neighboring shells are empty throughout this concrete progression. -/
theorem control_window {N : ℕ} (cls : N ≡ 3289 [MOD 3528]) :
    ∀ i ∈ ({0,1,3,4} : Finset ℕ), ∀ n, n+2 = N+i → ¬Represented n := by
  have four : N%4 = 1 := cls.of_dvd (by decide : 4 ∣ 3528)
  have nine : N%9 = 4 := cls.of_dvd (by decide : 9 ∣ 3528)
  have fortyNine : N%49 = 6 := cls.of_dvd (by decide : 49 ∣ 3528)
  intro i hi n eq
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · apply no_three
    omega
  · apply inert_obstruction (by decide : Nat.Prime 3) (by decide)
    change n%9 = 3
    omega
  · apply inert_obstruction (by decide : Nat.Prime 7) (by decide)
    change n%49 = 7
    omega
  · apply no_three
    omega

set_option maxRecDepth 8000 in
/-- Both selected products have 20 bits, all four primes have 10 bits.
Their two-example comparison uses the same modulus and punctured window. -/
theorem control_products :
    Nat.Prime 769 ∧ Nat.Prime 1009 ∧ Nat.Prime 643 ∧ Nat.Prime 883 ∧
    769*1009 = 775921 ∧ 643*883 = 567769 ∧
    775921 ≡ 3289 [MOD 3528] ∧ 567769 ≡ 3289 [MOD 3528] ∧
    (769+1009)%8 = 2 ∧ (643+883)%8 = 6 ∧
    39^2 + 880^2 = 775921 ∧ 520^2 + 711^2 = 775921 ∧ ¬Represented 567769 := by
  have empty := (readout (a:=3) (Or.inr rfl) (by norm_num : Nat.Prime 643)
    (by norm_num : Nat.Prime 883) (by decide) (by decide) (by decide)).2.2.2.1
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact fun rep => (by decide : (3:ℕ) ≠ 1) (empty.mp rep)

private def excluded32 : Finset ℕ := {19,22,23,24,27,28,30,31}

private theorem not_at_32 {n : ℕ} (outside : n%32 ∈ excluded32) : ¬Represented n := by
  rintro ⟨x, y, rfl⟩
  have missing : ∀ a b : Fin 32, (a.val^2+b.val^2)%32 ∉ excluded32 := by decide +kernel
  have eq := ((Nat.mod_modEq x 32).pow 2).add ((Nat.mod_modEq y 32).pow 2)
  change ((x%32)^2+(y%32)^2)%32 = (x^2+y^2)%32 at eq
  exact missing ⟨x%32, Nat.mod_lt _ (by decide)⟩ ⟨y%32, Nat.mod_lt _ (by decide)⟩ (eq ▸ outside)

private theorem not_at_nine {n : ℕ} (six : n%9 = 3 ∨ n%9 = 6) : ¬Represented n := by
  apply inert_once (by decide : Nat.Prime 3) (by decide)
  · exact Nat.dvd_of_mod_eq_zero (by omega)
  · rw [Nat.dvd_iff_mod_eq_zero]
    change n%9 ≠ 0
    omega

/-- Six neighboring shells vanish in a progression of period only 288. -/
theorem three_window {N i n : ℕ} (cls : N ≡ 185 [MOD 288]) (hi : i ≤ 6)
    (away : i ≠ 3) (shift : n+3 = N+i) : ¬Represented n := by
  have dyadic : N%32 = 25 := cls.of_dvd (by decide : 32 ∣ 288)
  have triadic : N%9 = 5 := cls.of_dvd (by decide : 9 ∣ 288)
  by_cases bad : n%32 ∈ excluded32
  · exact not_at_32 bad
  · apply not_at_nine
    simp [excluded32] at bad
    omega

/-- Twelve neighboring shells vanish in a progression of period 14,112.
The offsets −5,+1,+4 have 3-adic valuation one and the offset −4 has
7-adic valuation one. The remaining eight fail the modulus-32 test. -/
theorem six_window {N i n : ℕ} (cls : N ≡ 13241 [MOD 14112]) (hi : i ≤ 12)
    (away : i ≠ 6) (shift : n+6 = N+i) : ¬Represented n := by
  have dyadic : N%32 = 25 := cls.of_dvd (by decide : 32 ∣ 14112)
  have triadic : N%9 = 2 := cls.of_dvd (by decide : 9 ∣ 14112)
  have seven : N%49 = 11 := cls.of_dvd (by decide : 49 ∣ 14112)
  by_cases bad : n%32 ∈ excluded32
  · exact not_at_32 bad
  · by_cases three : n%9 = 3 ∨ n%9 = 6
    · exact not_at_nine three
    · apply inert_obstruction (by decide : Nat.Prime 7) (by decide)
      change n%49 = 7
      simp [excluded32] at bad
      omega

/-- At the actual 2,048-bit width, the same isolated 288-class realizes each
choice of both square answers under the explicit prime progression estimate. -/
theorem full_size_three (analytic : FixedWidthSquareDecisionWheel.ThetaInput 288 8000000000)
    (f s : Bool) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    FixedWidthSquareDecisionWheel.Windows (2^1020) p q ∧ p*q ≡ 185 [MOD 288] ∧
    DyadicSquareDecisionReadout.Answers (p*q) f s ∧
    ∀ i n : ℕ, i ≤ 6 → i ≠ 3 → n+3 = p*q+i → ¬Represented n := by
  obtain ⟨p, q, pp, qp, windows, cls, decisions⟩ :=
    FixedWidthSquareDecisionWheel.all_answers (w:=1020) analytic (by decide)
      (by decide +kernel : Nat.Coprime 185 288) (by decide +kernel) (by decide +kernel) f s
  exact ⟨p, q, pp, qp, windows, cls, decisions, fun _ _ => three_window cls⟩

end PrimeFactors.IsolatedTwoSquareShells
