import PrimeFactors.PrimeRemainderCharacterSlope
import PrimeFactors.DedekindLagAvoidance

/-! # Finite isolation of a base of common local order three

We use the class-one reciprocal summand at progression modulus 2257. The
auxiliary prime is chosen after the finite cutoff. The analytic application
in the compact RH proof uses a different, padded progression modulus.
-/
namespace PrimeFactors.CubicPrimePowerIsolation

open Finset ArithmeticFunction
open private PrimeFactors.DedekindLagAvoidance.prime_in_class from PrimeFactors.DedekindLagAvoidance
open private PrimeFactors.MaskedPrimeErrorSlope.symbol_pow from PrimeFactors.MaskedPrimeErrorSlope

private theorem other_symbol {s d : ℕ} [hs : Fact s.Prime] [hd : Fact d.Prime]
    (seven : d%8=7) (comp : s∣d+1) : legendreSym d s=1 := by
  have d2 : d≠2 := by omega
  by_cases two : s=2
  · subst s
    rw [Nat.cast_ofNat,legendreSym.at_two d2,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [seven,show d%2≠0 by omega]
  have so := Nat.odd_iff.mp (hs.out.odd_of_ne_two two)
  have z : ((d:ℕ):ZMod s)+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr comp
  have atD : legendreSym s d=legendreSym s (-1) := by
    unfold legendreSym
    simp only [Int.cast_natCast,Int.cast_neg,Int.cast_one]
    rw [eq_neg_of_add_eq_zero_left z]
  have d4 : d%4=3 := by omega
  by_cases four : s%4=1
  · rw [legendreSym.quadratic_reciprocity_one_mod_four four d2,atD,legendreSym.at_neg_one two,
      ZMod.χ₄_nat_eq_if_mod_four]
    simp [so,four]
  · have s4 : s%4=3 := by omega
    rw [legendreSym.quadratic_reciprocity_three_mod_four s4 d4,atD,legendreSym.at_neg_one two,
      ZMod.χ₄_nat_eq_if_mod_four]
    simp [so,four]

/-- Choose an arbitrarily large prime, seven modulo eight, whose symbol
is negative on 47 and positive on every other prime through T. -/
theorem auxiliary (T L : ℕ) :
    ∃ d : ℕ, ∃ hd : Fact d.Prime, max (max T L) 2257<d ∧ d%8=7 ∧
      @legendreSym d hd 47 = -1 ∧ ∀ s≤T, s.Prime → s≠47 → @legendreSym d hd s=1 := by
  let S := (Icc 1 T).filter fun s => s.Prime ∧ s≠47
  let M := 8*∏ s ∈ S, s
  have each (s) (h : s∈S) : s.Prime ∧ s≠47 := (mem_filter.mp h).2
  have mp : 0<M := Nat.mul_pos (by decide) (prod_pos fun s h => (each s h).1.pos)
  have eight : 8∣M := dvd_mul_right ..
  have pr : Nat.Prime 47 := by decide
  letI : Fact (Nat.Prime 47) := ⟨pr⟩
  have cop : Nat.Coprime 47 M := (by decide : Nat.Coprime 47 8).mul_right
    (Nat.Coprime.prod_right fun s hs => (Nat.coprime_primes pr (each s hs).1).mpr (each s hs).2.symm)
  obtain ⟨a,ha,hm⟩ := Nat.chineseRemainder cop 1 (M-1)
  have left : a.Coprime 47 := ha.gcd_eq.trans (Nat.gcd_one_left _)
  have right : a.Coprime M := hm.gcd_eq.trans
    ((Nat.coprime_self_sub_left mp).mpr (Nat.coprime_one_left M))
  obtain ⟨d,hgt,dp,cong⟩ := PrimeFactors.DedekindLagAvoidance.prime_in_class
    (Nat.mul_pos pr.pos mp) (left.mul_right right) (max (max T L) 2257)
  letI : Fact d.Prime := ⟨dp⟩
  have mod47 := ((cong.of_dvd (dvd_mul_right ..)).trans ha)
  have modM := ((cong.of_dvd (dvd_mul_left ..)).trans hm)
  have plus : M∣d+1 := by
    have h := modM.add_right 1
    rw [Nat.sub_add_cancel mp] at h
    exact (h.dvd_iff (dvd_refl M)).mpr (dvd_refl M)
  have seven : d%8=7 := by
    have := Nat.mod_eq_zero_of_dvd (eight.trans plus)
    omega
  have first : legendreSym d 47 = -1 := by
    have one : (d:ZMod 47)=1 := by simpa using (ZMod.natCast_eq_natCast_iff ..).mpr mod47
    have rev : legendreSym 47 d=1 := by
      unfold legendreSym
      simp [one]
    rw [show (47:ℤ)=((47:ℕ):ℤ) by rfl,legendreSym.quadratic_reciprocity_three_mod_four
      (by decide : 47%4=3) (by omega : d%4=3),rev]
  refine ⟨d,‹Fact d.Prime›,hgt,seven,first,?_⟩
  intro s st sp diff
  have mem : s∈S := mem_filter.mpr ⟨mem_Icc.mpr ⟨sp.pos,st⟩,sp,diff⟩
  have divides : s ∣ ∏ t ∈ S, t := dvd_prod_of_mem _ mem
  letI : Fact s.Prime := ⟨sp⟩
  exact other_symbol seven ((divides.trans (dvd_mul_left ..)).trans plus)

private theorem period (k : ℕ) : 47^k ≡ 47^(k%3) [MOD 2257] := by
  have cube : 47^3 ≡ 1 [MOD 2257] := by decide
  calc
    47^k = 47^(k%3+3*(k/3)) := by rw [Nat.mod_add_div]
    _ ≡ 47^(k%3) [MOD 2257] := by
      rw [pow_add,pow_mul]
      simpa only [one_pow,Nat.mul_one] using (Nat.ModEq.refl (47^(k%3))).mul (cube.pow (k/3))

theorem progression (k : ℕ) : 47^k ≡ 1 [MOD 2257] ↔ 3∣k := by
  change 47^k%2257=1%2257 ↔ _
  rw [show 47^k%2257=47^(k%3)%2257 from period k]
  have small := Nat.mod_lt k (by decide : 0<3)
  rw [Nat.dvd_iff_mod_eq_zero]
  interval_cases h : k%3 <;> decide

/-- At any finite cutoff there is an admissible auxiliary prime for the
finite weight whose surviving terms in class one are exactly the indicated
odd cubic powers. The reciprocal kernel vanishes at the endpoint itself. -/
theorem isolate (T L : ℕ) :
    ∃ d : ℕ, ∃ hd : Fact d.Prime, max (max T L) 2257<d ∧ d%8=7 ∧
      ∀ n : ℕ, 0<n → n<T →
        (n ≡ 1 [MOD 2257] ∧ @MaskedPrimeErrorSlope.term d hd T n ≠ 0 ↔
          ∃ j : ℕ, n=47^(3*(2*j+1))) := by
  classical
  obtain ⟨d,hd,large,seven,negative,others⟩ := auxiliary T L
  letI : Fact d.Prime := hd
  refine ⟨d,hd,large,seven,?_⟩
  intro n np short
  have weight : (1/(n:ℝ)-1/(T:ℝ))≠0 := sub_ne_zero.mpr
    (one_div_lt_one_div_of_lt (by exact_mod_cast np) (by exact_mod_cast short)).ne'
  constructor
  · rintro ⟨cls,term⟩
    have nz : vonMangoldt n ≠ 0 := by
      intro z
      simp only [MaskedPrimeErrorSlope.term,z,zero_mul,ne_eq,not_true_eq_false] at term
    obtain ⟨s,k,sp,kp,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp nz)
    have st : s≤T := (Nat.le_self_pow kp.ne' s).trans short.le
    have same : s=47 := by
      by_contra diff
      unfold MaskedPrimeErrorSlope.term at term
      rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow,others s st sp diff] at term
      simp at term
    subst s
    obtain ⟨b,hb⟩ := (progression k).mp cls
    have odd : Odd b := by
      by_contra notOdd
      obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp notOdd
      have even : Even k := ⟨3*j,by omega⟩
      unfold MaskedPrimeErrorSlope.term at term
      rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow,show legendreSym d (47:ℕ) = -1 from negative,
        even.neg_one_pow] at term
      simp at term
    obtain ⟨j,hj⟩ := odd
    exact ⟨j,by rw [hb,hj]⟩
  · rintro ⟨j,rfl⟩
    refine ⟨(progression _).mpr (dvd_mul_right ..),?_⟩
    have kp : 0<3*(2*j+1) := by omega
    have odd : Odd (3*(2*j+1)) := ⟨3*j+1,by omega⟩
    unfold MaskedPrimeErrorSlope.term
    rw [PrimeFactors.MaskedPrimeErrorSlope.symbol_pow,show legendreSym d (47:ℕ) = -1 from negative,
      odd.neg_one_pow,vonMangoldt_apply_pow kp.ne',vonMangoldt_apply_prime (by decide : Nat.Prime 47)]
    exact mul_ne_zero (mul_ne_zero (Real.log_pos (by norm_num)).ne' (by norm_num)) weight

theorem signed_gcd (k : ℕ) :
    (47^k-1).gcd 2257 = (if 3∣k then 2257 else 1) ∧ (47^k+1).gcd 2257=1 := by
  have low : 1≤(47:ℕ)^k := Nat.one_le_pow _ _ (by decide)
  have high : 1≤(47:ℕ)^(k%3) := Nat.one_le_pow _ _ (by decide)
  have minus : 47^k-1 ≡ 47^(k%3)-1 [MOD 2257] := Nat.ModEq.add_right_cancel' 1 (by
    simpa only [Nat.sub_add_cancel low,Nat.sub_add_cancel high] using period k)
  rw [minus.gcd_eq,((period k).add_right 1).gcd_eq]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have short := Nat.mod_lt k (by decide : 0<3)
  interval_cases h : k%3 <;> decide

/-- The GRH application's padded modulus includes 4, so these isolated
odd powers cannot be terms in that particular progression. -/
theorem misses_padded (q k : ℕ) (odd : Odd k) : ¬47^k ≡ 1 [MOD 18480*q] := by
  intro cls
  have four := cls.of_dvd (dvd_mul_of_dvd_left (by decide : 4∣18480) q)
  have base : (47 : ZMod 4) = -1 := by decide
  have lifted := (ZMod.natCast_eq_natCast_iff ..).mpr four
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,base,odd.neg_one_pow] at lifted
  exact (by decide : (-1:ZMod 4)≠1) lifted

end PrimeFactors.CubicPrimePowerIsolation
