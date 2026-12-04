import PrimeFactors.ProjectedSlopeMenuPopulation
import Mathlib.Data.Complex.ExponentialBounds

/-! A small prime in a specified coset of the squares produces a lane whose
squared residue equals that prime times the input. The analytic input is the
conclusion of Lamzouri, Li and Soundararajan, *Conditional bounds for the least
quadratic non-residue and related problems*, Theorem 1.4 (arXiv:1309.3595v3).
That theorem assumes Dirichlet GRH. All group, numerical and CRT steps below
are unconditional. The statements assert existence and do not enumerate lanes. -/
namespace PrimeFactors.SmallCosetSlopeWitness

/-- The two alternatives in the least-prime-in-a-coset bound. -/
noncomputable def estimate (T h : ℕ) : ℝ :=
  (((h:ℝ)-1)*Real.log T + 3*((h:ℝ)+1) + 5/2*(Real.log (Real.log T))^2)^2

/-- The explicit local analytic hypothesis. A prime belongs to the coset `ξH`
when multiplying its residue by `ξ⁻¹` gives a member of `H`. -/
def LeastCosetBound (T : ℕ) : Prop :=
  ∀ (H : Subgroup (ZMod T)ˣ) (ξ : (ZMod T)ˣ), 20000≤T → 1<H.index →
    ∃ e : ℕ, e.Prime ∧ ∃ primeUnit : e.Coprime T,
      ξ⁻¹ * ZMod.unitOfCoprime e primeUnit ∈ H ∧ (e≤10^9 ∨ (e:ℝ)≤estimate T H.index)

/-- For a finite abelian group the index of the squares is the size of the
kernel of squaring. Here the kernel is the square roots of one modulo `T`. -/
theorem square_index {T : ℕ} [NeZero T] :
    (powMonoidHom (α := (ZMod T)ˣ) 2).range.index = Nat.card (StationaryRadixLimit.Roots T) := by
  let f := powMonoidHom (α := (ZMod T)ˣ) 2
  have rangeCard := f.range.index_mul_card
  have kerCard := f.ker.card_mul_index
  rw [Subgroup.index_ker] at kerCard
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (rangeCard.trans kerCard.symm)

/-- An elementary real bound on the explicit expression over the whole window. -/
theorem estimate_lt {T h : ℕ} (lo : 2^406≤T) (hi : T<2^410) (proper : 1<h)
    (indexBound : h≤2^62) : estimate T h < 2^141 := by
  have lower := Real.log_le_log (by norm_num : (0:ℝ)<2^406) (by exact_mod_cast lo : (2:ℝ)^406≤T)
  have upper := Real.log_le_log (by exact_mod_cast (by omega : 0<T))
    (by exact_mod_cast hi.le : (T:ℝ)≤2^410)
  rw [Real.log_pow] at lower upper
  norm_num only [Nat.cast_ofNat] at lower upper
  have one : 1≤Real.log T := by linarith only [lower,Real.log_two_gt_d9]
  have logBound : Real.log T≤285 := by linarith only [upper,Real.log_two_lt_d9]
  have loglogLow := Real.log_nonneg one
  have loglogHigh := Real.log_le_sub_one_of_pos (by linarith only [one] : 0<Real.log T)
  have squareBound : (Real.log (Real.log T))^2≤285^2 := by
    exact pow_le_pow_left₀ loglogLow (by linarith only [loglogHigh,logBound]) 2
  have hLow : (1:ℝ)≤h := by exact_mod_cast proper.le
  have hHigh : (h:ℝ)≤2^62 := by exact_mod_cast indexBound
  have first := mul_le_mul_of_nonneg_left logBound (sub_nonneg.mpr hLow)
  have nonneg : 0 ≤ ((h:ℝ)-1)*Real.log T + 3*((h:ℝ)+1) + 5/2*(Real.log (Real.log T))^2 := by
    have product := mul_nonneg (sub_nonneg.mpr hLow) (show 0≤Real.log T by linarith only [one])
    linarith only [product,hLow,sq_nonneg (Real.log (Real.log T))]
  unfold estimate
  calc
    _ ≤ (320*(2:ℝ)^62)^2 := pow_le_pow_left₀ nonneg (by linarith only [first,hHigh,squareBound]) 2
    _ < _ := by norm_num

/-- A prime below `2^141` realizes the chosen square class, for any invertible
input `N`. The witness `j` is the canonical natural representative modulo `T`. -/
theorem full_width {T N : ℕ} (odd : Odd T) (lo : 2^406≤T) (hi : T<2^410)
    (unit : N.Coprime T) (least : LeastCosetBound T) :
    ∃ e j : ℕ, e.Prime ∧ e<2^141 ∧ e.Coprime T ∧ j<T ∧ j.Coprime T ∧ j^2 ≡ e*N [MOD T] := by
  have pos : 0<T := by omega
  letI : NeZero T := ⟨pos.ne'⟩
  let H := (powMonoidHom (α := (ZMod T)ˣ) 2).range
  let n := ZMod.unitOfCoprime N unit
  have indexBound : H.index≤2^62 := square_index.le.trans (ProjectedSlopeMenuPopulation.torsion_budget pos odd hi)
  have primeInCoset : ∃ e : ℕ, e.Prime ∧ e<2^141 ∧ ∃ he : e.Coprime T, n*ZMod.unitOfCoprime e he∈H := by
    by_cases all : H=⊤
    · exact ⟨2,Nat.prime_two,by decide,odd.coprime_two_left,by rw [all]; trivial⟩
    · have proper := Subgroup.one_lt_index_of_ne_top all
      obtain ⟨e,ep,he,member,size⟩ := least H n⁻¹ (by omega) proper
      refine ⟨e,ep,?_,he,by simpa only [inv_inv] using member⟩
      rcases size with small | small
      · omega
      · exact_mod_cast small.trans_lt (estimate_lt lo hi proper indexBound)
  obtain ⟨e,ep,small,he,z,hz⟩ := primeInCoset
  refine ⟨e,(z:ZMod T).val,ep,small,he,ZMod.val_lt _,ZMod.val_coe_unit_coprime z,?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa [n,ZMod.coe_unitOfCoprime,mul_comm] using congrArg (fun w : (ZMod T)ˣ => (w:ZMod T)) hz

/-- Independently prescribe one of the distinct squares `1,4` modulo seven to
avoid *any* specified target there, while retaining the supplied root modulo `T`. -/
theorem lift_seven {T j₀ C : ℕ} (pos : 0<T) (cop : Nat.Coprime 7 T) (unit : j₀.Coprime T)
    (square : j₀^2 ≡ C [MOD T]) : ∃ j : ℕ, j<7*T ∧ j.Coprime (7*T) ∧
      j^2 ≡ C [MOD T] ∧ ¬j^2 ≡ C [MOD 7] := by
  have choice : ∃ k : ℕ, k.Coprime 7 ∧ ¬k^2 ≡ C [MOD 7] := by
    by_cases same : 1^2 ≡ C [MOD 7]
    · exact ⟨2,by decide,fun h => (by decide : ¬2^2 ≡ 1^2 [MOD 7]) (h.trans same.symm)⟩
    · exact ⟨1,by decide,same⟩
  obtain ⟨k,ku,different⟩ := choice
  let j := Nat.chineseRemainder cop k j₀
  refine ⟨j,Nat.chineseRemainder_lt_mul _ _ _ (by decide) pos.ne',?_,(j.prop.2.pow 2).trans square,
    fun eq => different ((j.prop.1.pow 2).symm.trans eq)⟩
  exact Nat.coprime_mul_iff_right.mpr ⟨j.prop.1.gcd_eq.trans ku,j.prop.2.gcd_eq.trans unit⟩

/-- The lifted unit lane realizes the prime slope modulo `T` and misses that
same target modulo seven. No primality or factorization of `N` is needed. -/
theorem with_seven {T N : ℕ} (odd : Odd T) (lo : 2^406≤T) (hi : T<2^410) (unit : N.Coprime T)
    (cop : Nat.Coprime 7 T) (least : LeastCosetBound T) :
    ∃ e j : ℕ, e.Prime ∧ e<2^141 ∧ e.Coprime T ∧ j<7*T ∧ j.Coprime (7*T) ∧
      j^2 ≡ e*N [MOD T] ∧ ¬j^2 ≡ e*N [MOD 7] := by
  obtain ⟨e,j,ep,small,eu,_,ju,square⟩ := full_width odd lo hi unit least
  obtain ⟨j',small',unit',square',miss⟩ := lift_seven (by omega) cop ju square
  exact ⟨e,j',ep,small,eu,small',unit',square',miss⟩

end PrimeFactors.SmallCosetSlopeWitness
