import PrimeFactors.CubicDiscriminantSum
import PrimeFactors.CircleMarkStoppingPrecision

/-! Exact mean-square error of the ordinary empirical estimate of the
zero-Jacobi count, at a fixed product, using independent uniform rows. -/
namespace PrimeFactors.CubicDiscriminantSampling

open Finset CubicDiscriminantSum CubicIrreducibleFamily CircleMarkStoppingPrecision
open scoped Classical BigOperators

set_option exponentiation.threshold 8192

noncomputable def flag (N : ℕ) [NeZero N] (r : Row N) : ℚ := if r∈zeros N then 1 else 0
noncomputable def scaled (N : ℕ) [NeZero N] (r : Row N) : ℚ := (N:ℚ)^2*flag N r

theorem flag_mean (N : ℕ) [NeZero N] :
    (𝔼 r,flag N r)=((zeros N).card:ℚ)/(N:ℚ)^2 := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_prod,ZMod.card]
  simp [flag,sum_boole,sq]

/-- Every sample is valued at the size of the full plane for a zero sign
and zero otherwise. Its arithmetic mean is an unbiased count estimator. -/
theorem error (N : ℕ) [NeZero N] {T : ℕ} (tp : 0<T) :
    let Z:ℚ:=(zeros N).card
    meanSquare (scaled N) Z T=Z*((N:ℚ)^2-Z)/T := by
  let Z:ℚ:=(zeros N).card
  let B:ℚ:=(N:ℚ)^2
  have bn : B≠0:=pow_ne_zero _ (by exact_mod_cast NeZero.ne N)
  have f : (𝔼 r,flag N r)=Z/B:=flag_mean N
  have avg : (𝔼 r,scaled N r)=Z:=by
    simp only [scaled,←mul_expect,f];change B*(Z/B)=Z;field_simp
  have term (r : Row N) : (scaled N r-Z)^2=(B^2-2*B*Z)*flag N r+Z^2 := by
    change (B*flag N r-Z)^2=_
    unfold flag;split <;> ring
  dsimp only
  rw [sample_variance _ avg tp]
  congr 1
  simp_rw [term]
  rw [expect_add_distrib,←mul_expect,Fintype.expect_const,f]
  change (B^2-2*B*Z)*(Z/B)+Z^2=Z*(B-Z)
  field_simp;ring

/-- Exact integer threshold for RMS error at most a half product. -/
theorem criterion (N : ℕ) [NeZero N] {T : ℕ} (tp : 0<T) :
    meanSquare (scaled N) ((zeros N).card:ℚ) T ≤ ((N:ℚ)/2)^2 ↔
      4*(zeros N).card*(N^2-(zeros N).card)≤T*N^2 := by
  have zle : (zeros N).card≤N^2:=by
    have h:=card_le_univ (zeros N)
    simpa [Fintype.card_prod,ZMod.card,sq] using h
  have tt : (0:ℚ)<T:=by exact_mod_cast tp
  rw [error N tp,div_le_iff₀ tt]
  have equival : ∀z b t : ℚ, z*(b^2-z)≤(b/2)^2*t ↔ 4*z*(b^2-z)≤t*b^2 := by
    intro z b t;constructor <;> intro h <;> linarith
  rw [equival]
  norm_cast

/-- The probability of a zero sign is below 2/p. A full-width balanced
input needs at least 2^3069 draws for this estimator's RMS guarantee. -/
theorem full_width {p q T : ℕ} [Fact p.Prime] [Fact q.Prime] (co : p.Coprime q)
    (lo : 2^1023<p) (lt : p≤q) (tp : 0<T)
    (accurate : meanSquare (scaled (p*q)) ((zeros (p*q)).card:ℚ) T≤(((p*q:ℕ):ℚ)/2)^2) :
    2^3069≤T := by
  let N:=p*q
  let Z:=(zeros (p*q)).card
  have cost : 4*Z*(N^2-Z)≤T*N^2 := (criterion _ tp).mp accurate
  have cap : p*Z<2*N^2 := (rarity co lt).1
  have two : 4≤2^1023:=by decide +kernel
  have f := Nat.mul_le_mul_right Z (show 4≤p by omega)
  have half : 2*Z≤N^2:=by omega
  have sub : Z≤N^2-Z := by omega
  have left : Z*N^2≤4*Z*(N^2-Z) := by
    have rec : N^2≤4*(N^2-Z):=by omega
    simpa only [←Nat.mul_assoc,Nat.mul_comm Z 4] using Nat.mul_le_mul_left Z rec
  have nn : 0<N^2:=pow_pos (Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : q.Prime).pos) _
  have zt : Z≤T:=Nat.le_of_mul_le_mul_right (left.trans cost) nn
  have identity:=zero_count co
  have pp:=(Fact.out : p.Prime).pos;have qq:=(Fact.out : q.Prime).pos
  have lp : p≤p^2:=by simpa only [sq] using Nat.le_mul_of_pos_right p pp
  have lq : q≤q^2:=by simpa only [sq] using Nat.le_mul_of_pos_right q qq
  have vp : p^2-p+1+(p-1)=p^2:=by omega
  have vq : q^2-q+1≤q^2:=by omega
  have bulk:=Nat.mul_le_mul_left (p^2-p+1) vq
  have prod := congrArg (·*q^2) vp
  dsimp only at prod
  rw [Nat.add_mul] at prod
  rw [mul_pow] at identity
  have lower : (p-1)*q^2≤Z:=by dsimp only [Z];omega
  have bw := Nat.mul_le_mul (show 2^1023≤p-1 by omega) (Nat.pow_le_pow_left (show 2^1023≤q by omega) 2)
  have powers : (2:ℕ)^1023*(2^1023)^2=2^3069:=by rw [←pow_mul,←pow_add]
  exact powers ▸ bw.trans (lower.trans zt)

end PrimeFactors.CubicDiscriminantSampling
