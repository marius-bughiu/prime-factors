import PrimeFactors.CubicPrimePowerIsolation

/-! # Cubic prime-power isolation at the padded progression modulus

For q=2257 the compact proof's GRH application uses M=18480q and the
auxiliary-prime class M/2−1. A fixed prime base has order three at both
factors of q and is one modulo 18480. Choosing the auxiliary prime after
the finite cutoff isolates its odd cubic powers even at this padded level.
-/
namespace PrimeFactors.LiftedCubicPrimePowerIsolation

open Finset ArithmeticFunction
open private PrimeFactors.CubicPrimePowerIsolation.other_symbol from PrimeFactors.CubicPrimePowerIsolation
open private PrimeFactors.DedekindLagAvoidance.prime_in_class from PrimeFactors.DedekindLagAvoidance
open private PrimeFactors.MaskedPrimeErrorSlope.symbol_pow from PrimeFactors.MaskedPrimeErrorSlope

def M : ℕ := 18480*2257
def base : ℕ := 164675281

theorem base_prime : base.Prime := by unfold base; norm_num1

theorem base_classes : base ≡ 1 [MOD 18480] ∧ base ≡ 47 [MOD 2257] := by decide +kernel

private theorem base_symbol [Fact base.Prime] : legendreSym base 23 = -1 := by
  unfold base
  norm_num

/-- Every finite list of prime bases other than the distinguished base
can be suppressed in the prescribed auxiliary class, above any lower bound. -/
theorem auxiliary (T L : ℕ) :
    ∃ d : ℕ, ∃ hd : Fact d.Prime, max (max T L) M<d ∧ d ≡ M/2-1 [MOD M] ∧ d%8=7 ∧
      @legendreSym d hd base = -1 ∧ ∀ s≤T, s.Prime → s≠base → @legendreSym d hd s=1 := by
  let S := (Icc 1 T).filter fun s => s.Prime ∧ s≠base ∧ s≠2
  let P := ∏ s ∈ S, s
  let W := 20854680*P
  have each (s) (h : s∈S) : s.Prime ∧ s≠base ∧ s≠2 := (mem_filter.mp h).2
  have wp : 0<W := Nat.mul_pos (by decide) (prod_pos fun s h => (each s h).1.pos)
  have oddP : Odd P := Finset.prod_induction _ (fun n : ℕ => Odd n)
    (fun _ _ h g => h.mul g) odd_one (fun s h => (each s h).1.odd_of_ne_two (each s h).2.2)
  have eight : 8∣W := dvd_mul_of_dvd_left (by decide : 8∣20854680) P
  have wodd : Odd (W-1) := by
    obtain ⟨v,hv⟩ := eight
    exact Nat.odd_iff.mpr (by omega)
  have wc : (W-1).Coprime (2*W) := wodd.coprime_two_right.mul_right
    ((Nat.coprime_self_sub_left wp).mpr (Nat.coprime_one_left W))
  have copP : base.Coprime P := Nat.Coprime.prod_right fun s hs =>
    (Nat.coprime_primes base_prime (each s hs).1).mpr (each s hs).2.1.symm
  have cop : base.Coprime (2*W) := (by decide +kernel : base.Coprime 2).mul_right
    ((by decide +kernel : base.Coprime 20854680).mul_right copP)
  obtain ⟨a,hr,hw⟩ := Nat.chineseRemainder cop 23 (W-1)
  have left : a.Coprime base := hr.gcd_eq.trans (by decide +kernel : Nat.gcd 23 base=1)
  have right : a.Coprime (2*W) := hw.gcd_eq.trans wc
  obtain ⟨d,hgt,dp,cong⟩ := PrimeFactors.DedekindLagAvoidance.prime_in_class
    (Nat.mul_pos base_prime.pos (Nat.mul_pos (by decide) wp)) (left.mul_right right) (max (max T L) M)
  letI : Fact d.Prime := ⟨dp⟩
  letI : Fact base.Prime := ⟨base_prime⟩
  have modR := ((cong.of_dvd (dvd_mul_right ..)).trans hr)
  have modW := ((cong.of_dvd (dvd_mul_left ..)).trans hw)
  have plus : W∣d+1 := by
    have h := (modW.of_dvd (dvd_mul_left W 2)).add_right 1
    rw [Nat.sub_add_cancel wp] at h
    exact (h.dvd_iff (dvd_refl W)).mpr (dvd_refl W)
  have seven : d%8=7 := by
    have := Nat.mod_eq_zero_of_dvd (eight.trans plus)
    omega
  have lifted : d ≡ M/2-1 [MOD M] := by
    have div : M∣2*W := ⟨P,by dsimp only [W,M]; ring⟩
    apply (modW.of_dvd div).trans
    obtain ⟨j,hj⟩ := oddP
    have eq : W-1=M/2-1+M*j := by dsimp only [W,M]; rw [hj]; omega
    rw [eq]
    exact Nat.modEq_of_dvd (by push_cast; exact ⟨-(j:ℤ),by ring⟩)
  have first : legendreSym d base = -1 := by
    rw [legendreSym.quadratic_reciprocity_one_mod_four (by decide +kernel : base%4=1) (by omega : d≠2)]
    have eq : (d:ZMod base)=23 := (ZMod.natCast_eq_natCast_iff ..).mpr modR
    have same : legendreSym base d = legendreSym base 23 := by
      unfold legendreSym
      simp only [Int.cast_natCast,Int.cast_ofNat,eq]
    exact same.trans base_symbol
  refine ⟨d,‹Fact d.Prime›,hgt,lifted,seven,first,?_⟩
  intro s st sp diff
  letI : Fact s.Prime := ⟨sp⟩
  apply PrimeFactors.CubicPrimePowerIsolation.other_symbol seven
  by_cases two : s=2
  · exact two ▸ ((by decide : 2∣8).trans (eight.trans plus))
  · have mem : s∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨sp.pos,st⟩,sp,diff,two⟩
    have divides : s∣P := dvd_prod_of_mem _ mem
    exact (divides.trans (dvd_mul_left P 20854680)).trans plus

theorem progression (k : ℕ) : base^k ≡ 1 [MOD M] ↔ 3∣k := by
  constructor
  · intro h
    have reduced : base^k ≡ 1 [MOD 2257] := h.of_dvd (dvd_mul_left ..)
    exact (CubicPrimePowerIsolation.progression k).mp ((base_classes.2.pow k).symm.trans reduced)
  · rintro ⟨u,rfl⟩
    rw [pow_mul]
    simpa only [one_pow] using (by decide +kernel : base^3 ≡ 1 [MOD M]).pow u

/-- The pointwise support of the actual finite reciprocal term, including
the class condition at M. The strict endpoint excludes its zero weight. -/
theorem isolate (T L : ℕ) :
    ∃ d : ℕ, ∃ hd : Fact d.Prime, max (max T L) M<d ∧ d ≡ M/2-1 [MOD M] ∧ d%8=7 ∧
      ∀ n : ℕ, 0<n → n<T →
        (n ≡ 1 [MOD M] ∧ @MaskedPrimeErrorSlope.term d hd T n≠0 ↔
          ∃ j : ℕ, n=base^(3*(2*j+1))) := by
  classical
  obtain ⟨d,hd,large,lifted,seven,negative,others⟩ := auxiliary T L
  letI : Fact d.Prime := hd
  refine ⟨d,hd,large,lifted,seven,?_⟩
  intro n np short
  constructor
  · rintro ⟨cls,term⟩
    have nz : vonMangoldt n ≠ 0 := by
      intro z
      simp [MaskedPrimeErrorSlope.term,z] at term
    obtain ⟨s,k,sp,kp,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp nz)
    have st : s≤T := (Nat.le_self_pow kp.ne' s).trans short.le
    unfold MaskedPrimeErrorSlope.term at term
    rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow] at term
    by_cases same : s=base
    · subst s
      obtain ⟨b,hb⟩ := (progression k).mp cls
      have odd : Odd b := by
        by_contra no
        obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp no
        have even : Even k := ⟨3*j,by omega⟩
        simp [negative,even.neg_one_pow] at term
      obtain ⟨j,hj⟩ := odd
      exact ⟨j,by rw [hb,hj]⟩
    · simp [others s st sp same] at term
  · rintro ⟨j,rfl⟩
    refine ⟨(progression _).mpr (dvd_mul_right ..),?_⟩
    have kp : 0<3*(2*j+1) := by omega
    have odd : Odd (3*(2*j+1)) := ⟨3*j+1,by omega⟩
    unfold MaskedPrimeErrorSlope.term
    rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow,negative,odd.neg_one_pow,
      vonMangoldt_apply_pow kp.ne',vonMangoldt_apply_prime base_prime]
    exact mul_ne_zero (mul_ne_zero (Real.log_pos (by exact_mod_cast base_prime.one_lt)).ne' (by norm_num))
      (sub_ne_zero.mpr (one_div_lt_one_div_of_lt (by exact_mod_cast np) (by exact_mod_cast short)).ne')

/-- Signed power tests from the isolated base still give only trivial
divisors of the original product q. -/
theorem signed_gcd (k : ℕ) :
    (base^k-1).gcd 2257 = (if 3∣k then 2257 else 1) ∧ (base^k+1).gcd 2257=1 := by
  have both := base_classes.2.pow k
  have first : 1≤base^k := Nat.one_le_pow _ _ base_prime.pos
  have second : 1≤(47:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have minus : base^k-1 ≡ 47^k-1 [MOD 2257] := Nat.ModEq.add_right_cancel' 1 (by
    simpa only [Nat.sub_add_cancel first,Nat.sub_add_cancel second] using both)
  rw [minus.gcd_eq,(both.add_right 1).gcd_eq]
  exact CubicPrimePowerIsolation.signed_gcd k

end PrimeFactors.LiftedCubicPrimePowerIsolation
