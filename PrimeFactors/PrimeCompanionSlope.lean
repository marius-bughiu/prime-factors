import PrimeFactors.SmallCosetSlopeWitness
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! At a prime auxiliary modulus there are just two square classes of units.
Treviño's unconditional paper *The least k-th power non-residue*, Theorem 1.2
(J. Number Theory 149 (2015), doi:10.1016/j.jnt.2014.10.019), bounds the least
quadratic nonresidue. Its published numerical estimate is supplied explicitly.
The local proof checks the arithmetic and the transfer to a unit lane. -/
namespace PrimeFactors.PrimeCompanionSlope

/-- The least natural representative which is a quadratic nonresidue modulo `T`. -/
def LeastNonresidue (T e : ℕ) : Prop :=
  ¬IsSquare (e:ZMod T) ∧ ∀ n : ℕ, n<e → IsSquare (n:ZMod T)

/-- Theorem 1.2 specialized to `k=2` and a prime `T>3`. The strictness differs
in the two congruence classes. The bound uses a natural logarithm. -/
def TrevinoBound (T : ℕ) : Prop := ∃ e : ℕ, LeastNonresidue T e ∧
  if T%4=3 then (e:ℝ) ≤ 11/10 * (T:ℝ)^(1/4:ℝ) * Real.log T
  else (e:ℝ) < 9/10 * (T:ℝ)^(1/4:ℝ) * Real.log T

/-- A composite least nonresidue would be a product of two smaller squares. -/
theorem least_prime {T e : ℕ} (least : LeastNonresidue T e) : e.Prime := by
  have two : 2≤e := by
    by_contra! h
    interval_cases e <;> simp [LeastNonresidue] at least
  by_contra composite
  obtain ⟨a,⟨b,eq⟩,alo,alow⟩ := Nat.exists_dvd_of_not_prime2 two composite
  have bpos : 0<b := by by_contra! z; simp [show b=0 by omega] at eq; omega
  have blow : b<e := by nlinarith [Nat.mul_le_mul_right b alo]
  apply least.1
  rw [eq,Nat.cast_mul]
  exact (least.2 a alow).mul (least.2 b blow)

/-- For `T<2^410` the uniform larger of the two published upper bounds is
strictly below `2^111`. We bound the fourth root by `(3/2)*2^102`. -/
theorem estimate_lt {T : ℕ} (pos : 0<T) (hi : T<2^410) :
    11/10 * (T:ℝ)^(1/4:ℝ) * Real.log T < 2^111 := by
  have hiR : (T:ℝ)<2^410 := by exact_mod_cast hi
  have upper := Real.log_le_log (by exact_mod_cast pos) hiR.le
  rw [Real.log_pow] at upper
  norm_num only [Nat.cast_ofNat] at upper
  have logBound : Real.log T≤285 := by linarith only [upper,Real.log_two_lt_d9]
  have fourth : ((T:ℝ)^(1/4:ℝ))^4 = T := by
    simpa only [one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg T) (by decide : 4≠0)
  have rootBound : (T:ℝ)^(1/4:ℝ) ≤ (3/2)*2^102 := by
    by_contra! tooBig
    have big := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/2*2^102) tooBig.le 4
    rw [fourth] at big
    norm_num at big hiR
    linarith only [big,hiR]
  have prod := mul_le_mul_of_nonneg_left logBound (show 0≤11/10*(T:ℝ)^(1/4:ℝ) by positivity)
  linarith only [prod,rootBound]

/-- The least nonresidue supplies the other unit square class. -/
theorem choose_class {T N n : ℕ} [ht : Fact T.Prime] (unit : N.Coprime T)
    (least : LeastNonresidue T n) :
    ∃ e j : ℕ, (e=1 ∨ (e=n ∧ e.Prime)) ∧ e.Coprime T ∧ j<T ∧ j.Coprime T ∧
      j^2 ≡ e*N [MOD T] := by
  have solve {e : ℕ} (eu : e.Coprime T) (sq : IsSquare ((e*N:ℕ):ZMod T)) :
      ∃ j : ℕ, j<T ∧ j.Coprime T ∧ j^2 ≡ e*N [MOD T] := by
    obtain ⟨z,hz⟩ := sq
    have zu : IsUnit z := by
      apply isUnit_iff_ne_zero.mpr
      intro zero
      have nz := ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_mul_iff_left.mpr ⟨eu,unit⟩)).ne_zero
      exact nz (by simpa only [zero,mul_zero] using hz)
    refine ⟨z.val,ZMod.val_lt _,(ZMod.isUnit_iff_coprime _ _).mp (by simpa using zu),?_⟩
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [Nat.cast_pow,Nat.cast_mul,ZMod.natCast_zmod_val,pow_two] using hz.symm
  by_cases square : IsSquare (N:ZMod T)
  · have eu : Nat.Coprime 1 T := Nat.coprime_one_left _
    obtain ⟨j,hj,ju,j2⟩ := solve eu (by simpa only [one_mul] using square)
    exact ⟨1,j,Or.inl rfl,eu,hj,ju,j2⟩
  · have en : (n:ZMod T)≠0 := fun h => least.1 (h ▸ IsSquare.zero)
    have eu := (ZMod.isUnit_iff_coprime n T).mp (isUnit_iff_ne_zero.mpr en)
    have productUnit := ((ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_mul_iff_left.mpr ⟨eu,unit⟩)).ne_zero
    have squareProd : IsSquare ((n*N:ℕ):ZMod T) := by
      apply (legendreSym.eq_one_iff' T productUnit).mp
      rw [Nat.cast_mul,legendreSym.mul,(legendreSym.eq_neg_one_iff' T).mpr least.1,
        (legendreSym.eq_neg_one_iff' T).mpr square]
      decide
    obtain ⟨j,hj,ju,j2⟩ := solve eu squareProd
    exact ⟨n,j,Or.inr ⟨rfl,least_prime least⟩,eu,hj,ju,j2⟩

/-- With the published estimate, `1` or a prime below `2^111` realizes the
required square class modulo `T`. The same lane misses the target modulo seven. -/
theorem with_seven {T N : ℕ} (prime : T.Prime) (lo : 2^406≤T) (hi : T<2^410)
    (unit : N.Coprime T) (published : TrevinoBound T) :
    ∃ e j : ℕ, (e=1 ∨ e.Prime) ∧ e<2^111 ∧ e.Coprime T ∧ j<7*T ∧ j.Coprime (7*T) ∧
      j^2 ≡ e*N [MOD T] ∧ ¬j^2 ≡ e*N [MOD 7] := by
  letI : Fact T.Prime := ⟨prime⟩
  obtain ⟨n,least,analytic⟩ := published
  obtain ⟨e,j,choose,eu,_,ju,sq⟩ := choose_class unit least
  have scale : 0 ≤ (T:ℝ)^(1/4:ℝ)*Real.log T :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _) (Real.log_nonneg (by exact_mod_cast prime.one_lt.le))
  have nSmall : n<2^111 := by
    have cap := estimate_lt prime.pos hi
    split at analytic
    · exact_mod_cast analytic.trans_lt cap
    · have h : (n:ℝ)<2^111 := by linarith only [cap,analytic,scale]
      exact_mod_cast h
  have cop : Nat.Coprime 7 T := (Nat.coprime_primes (by decide) prime).mpr (by omega)
  obtain ⟨j',small,ju',sq',miss⟩ := SmallCosetSlopeWitness.lift_seven prime.pos cop ju sq
  refine ⟨e,j',choose.imp_right And.right,?_,eu,small,ju',sq',miss⟩
  rcases choose with rfl | ⟨rfl,_⟩
  · decide
  · exact nSmall

end PrimeFactors.PrimeCompanionSlope
