import PrimeFactors.CubicHasseTrinomial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Exact information in the observation H!·x modulo (pq)^e at
H = (pq−1)/2. Integer lifts of the unknown x are unrestricted. -/
namespace PrimeFactors.CubicHasseTrinomialPrecision
open private product_half from PrimeFactors.TranslatedHasse

private theorem local_factorial {p s t : ℕ} [hp : Fact p.Prime] (hs : s<p) (ht : t<p) :
    padicValNat p (p*t+s).factorial = t := by
  rw [padicValNat_factorial_mul_add t hs,padicValNat_factorial_mul,
    ← Nat.factorization_def _ hp.out,Nat.factorization_factorial_eq_zero_of_lt ht,zero_add]

/-- At the two primes the factorial valuations are the opposite half indices. -/
theorem factorial_valuations {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (balanced : q<2*p) :
    padicValNat p ((p*q-1)/2).factorial = (q-1)/2 ∧
    padicValNat q ((p*q-1)/2).factorial = (p-1)/2 := by
  obtain ⟨s,hs⟩ := po
  obtain ⟨t,ht⟩ := qo
  have hp : p=2*s+1 := by omega
  have hq : q=2*t+1 := by omega
  have small : (p-1)/2=s ∧ (q-1)/2=t := by omega
  rw [small.1,small.2]
  constructor
  · rw [product_half hp hq,add_comm]
    exact local_factorial (by omega) (by omega)
  · rw [Nat.mul_comm p q,product_half hq hp,add_comm]
    exact local_factorial (by omega) (by omega)

private theorem local_precision {r : ℕ} [Fact r.Prime] {F : ℕ} (pos : F≠0)
    (e : ℕ) (x y : ℤ) :
    (F:ℤ)*x ≡ F*y [ZMOD (r:ℤ)^e] ↔ x ≡ y [ZMOD (r:ℤ)^(e-padicValNat r F)] := by
  simp only [Int.modEq_iff_dvd, ←mul_sub]
  by_cases zero : y-x=0
  · simp [zero]
  have Fz : (F:ℤ)≠0 := by exact_mod_cast pos
  rw [padicValInt_dvd_iff,padicValInt_dvd_iff,padicValInt.mul Fz zero,padicValInt.of_nat]
  simp only [mul_ne_zero Fz zero,zero,false_or]
  omega

/-- Two arbitrary integers give identical scaled observations precisely when
their difference is divisible by the displayed modulus. -/
theorem precision {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (balanced : q<2*p)
    (e : ℕ) (x y : ℤ) :
    (((p*q-1)/2).factorial:ℤ)*x ≡ ((p*q-1)/2).factorial*y [ZMOD ((p:ℤ)*q)^e] ↔
      x ≡ y [ZMOD (p:ℤ)^(e-(q-1)/2)*(q:ℤ)^(e-(p-1)/2)] := by
  have cop := (Nat.coprime_primes hp.out hq.out).mpr order.ne
  have split (i j : ℕ) (a b : ℤ) :
      a ≡ b [ZMOD (p:ℤ)^i*(q:ℤ)^j] ↔
      a ≡ b [ZMOD (p:ℤ)^i] ∧ a ≡ b [ZMOD (q:ℤ)^j] := by
    symm
    apply Int.modEq_and_modEq_iff_modEq_mul
    simpa only [←Nat.cast_pow,Int.natAbs_natCast] using (cop.pow_left i).pow_right j
  obtain ⟨left,right⟩ := factorial_valuations po qo order balanced
  rw [mul_pow,split,split,local_precision (Nat.factorial_ne_zero _) e,
    local_precision (Nat.factorial_ne_zero _) e,left,right]

/-- The two CRT coordinates of an integer that produces a given observation. -/
noncomputable def candidates (p q e : ℕ) [Fact p.Prime] [Fact q.Prime] (x : ℤ) :
    Finset (ZMod p × ZMod q) := by
  classical
  exact Finset.univ.filter fun z => ∃ y : ℤ, (y:ZMod p)=z.1 ∧ (y:ZMod q)=z.2 ∧
    (((p*q-1)/2).factorial:ℤ)*x ≡ ((p*q-1)/2).factorial*y [ZMOD ((p:ℤ)*q)^e]

private theorem lift_pair {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (cop : p.Coprime q)
    (a : ZMod p) (b : ZMod q) : ∃ k : ℤ, (k:ZMod p)=a ∧ (k:ZMod q)=b := by
  obtain ⟨k,hp,hq⟩ := Nat.chineseRemainder cop a.val b.val
  refine ⟨(k:ℤ),?_,?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff k a.val p).mpr hp
  · simpa using (ZMod.natCast_eq_natCast_iff k b.val q).mpr hq

private theorem lift_coordinate {r : ℕ} [Fact r.Prime] (m x z : ZMod r)
    (valid : m=0 → z=x) : ∃ k : ZMod r, x+m*k=z := by
  by_cases zero : m=0
  · exact ⟨0,by simp [valid zero]⟩
  · exact ⟨(z-x)/m, by field_simp⟩

theorem mem_candidates {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (balanced : q<2*p)
    (e : ℕ) (x : ℤ) (z : ZMod p × ZMod q) :
    z ∈ candidates p q e x ↔
      ((q-1)/2<e → z.1=(x:ZMod p)) ∧ ((p-1)/2<e → z.2=(x:ZMod q)) := by
  classical
  let M : ℤ := (p:ℤ)^(e-(q-1)/2)*(q:ℤ)^(e-(p-1)/2)
  have cop := (Nat.coprime_primes hp.out hq.out).mpr order.ne
  have qp : (q:ZMod p)≠0 := (ZMod.natCast_zmod_eq_zero_iff_dvd q p).not.mpr
    (hp.out.coprime_iff_not_dvd.mp cop)
  have pq : (p:ZMod q)≠0 := (ZMod.natCast_zmod_eq_zero_iff_dvd p q).not.mpr
    (hq.out.coprime_iff_not_dvd.mp cop.symm)
  have mp : (M:ZMod p)=0 ↔ (q-1)/2<e := by
    simp [M,qp,Nat.sub_eq_zero_iff_le]
  have mq : (M:ZMod q)=0 ↔ (p-1)/2<e := by
    simp [M,pq,Nat.sub_eq_zero_iff_le]
  simp only [candidates,Finset.mem_filter,Finset.mem_univ,true_and,
    precision po qo order balanced,Int.modEq_iff_dvd]
  change (∃ y : ℤ, _ ∧ _ ∧ M ∣ y-x) ↔ _
  constructor
  · rintro ⟨y,hp',hq',k,hk⟩
    have eq : y=x+M*k := by linarith
    constructor
    · intro h
      rw [←hp',eq,Int.cast_add,Int.cast_mul,mp.mpr h,zero_mul,add_zero]
    · intro h
      rw [←hq',eq,Int.cast_add,Int.cast_mul,mq.mpr h,zero_mul,add_zero]
  · rintro ⟨lp,lq⟩
    obtain ⟨a,ha⟩ := lift_coordinate (M:ZMod p) x z.1 fun h => lp (mp.mp h)
    obtain ⟨b,hb⟩ := lift_coordinate (M:ZMod q) x z.2 fun h => lq (mq.mp h)
    obtain ⟨k,kp,kq⟩ := lift_pair cop a b
    exact ⟨x+M*k,by simpa [kp] using ha,by simpa [kq] using hb,⟨k,by ring⟩⟩

/-- The number of compatible residues modulo pq is pq, p, or 1. This
holds for every actual input value x, including x = T H and x = 0. -/
theorem candidate_count {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (balanced : q<2*p) (e : ℕ) (x : ℤ) :
    (candidates p q e x).card =
      (if (q-1)/2<e then 1 else p)*(if (p-1)/2<e then 1 else q) := by
  classical
  have support : candidates p q e x =
      (if (q-1)/2<e then {(x:ZMod p)} else Finset.univ) ×ˢ
      (if (p-1)/2<e then {(x:ZMod q)} else Finset.univ) := by
    ext z
    rw [mem_candidates po qo order balanced,Finset.mem_product]
    by_cases h : (q-1)/2<e <;> by_cases k : (p-1)/2<e <;> simp [h,k]
  rw [support,Finset.card_product]
  split_ifs <;> simp

/-- The bare factorial first becomes nonzero modulo (pq)^e at
e=(p+1)/2. A zero of the unscaled target may postpone this transition. -/
theorem factorial_zero {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (po : Odd p) (qo : Odd q) (order : p<q) (balanced : q<2*p) (e : ℕ) :
    (((p*q-1)/2).factorial:ℤ) ≡ 0 [ZMOD ((p:ℤ)*q)^e] ↔ e ≤ (p-1)/2 := by
  have cmp := precision po qo order balanced e 1 0
  simp only [mul_one,mul_zero] at cmp
  rw [cmp,Int.modEq_iff_dvd]
  have pos : 0 < (p:ℤ)^(e-(q-1)/2)*(q:ℤ)^(e-(p-1)/2) := by
    have := hp.out.pos
    have := hq.out.pos
    positivity
  by_cases small : e≤(p-1)/2
  · have other : e≤(q-1)/2 := by omega
    simp [Nat.sub_eq_zero_of_le small,Nat.sub_eq_zero_of_le other,small]
  · have ne : e-(p-1)/2 ≠ 0 := by omega
    have qpos : 1<(q:ℤ) := by exact_mod_cast hq.out.one_lt
    have gt : 1<(q:ℤ)^(e-(p-1)/2) := one_lt_pow₀ qpos ne
    have ppos : 1≤(p:ℤ)^(e-(q-1)/2) := one_le_pow₀ (by exact_mod_cast hp.out.one_le)
    have big : 1<(p:ℤ)^(e-(q-1)/2)*(q:ℤ)^(e-(p-1)/2) := by nlinarith
    simp only [small,iff_false,zero_sub,Int.dvd_neg,←isUnit_iff_dvd_one]
    intro unit
    rcases Int.isUnit_iff.mp unit with u|u <;> omega

/-- Literal binary size at the first surviving digit. Every nonzero multiple
of N^((p−1)/2) has at least 2047·2^1022+1 bits at this width. -/
theorem literal_lower {p N m : ℕ} (po : Odd p) (width : 2^1023≤p)
    (full : 2^2047≤N) (nonzero : 0<m) (multiple : N^((p-1)/2) ∣ m) :
    2^(2047*2^1022)≤m := by
  have half : 2^1022≤(p-1)/2 := by obtain ⟨k,h⟩ := po; omega
  calc 2^(2047*2^1022) = (2^2047)^((2:ℕ)^1022) := pow_mul ..
       _ ≤ N^((2:ℕ)^1022) := Nat.pow_le_pow_left full _
       _ ≤ N^((p-1)/2) := Nat.pow_le_pow_right (by omega) half
       _ ≤ m := Nat.le_of_dvd nonzero multiple

/-- The nonzero literal residue of the actual scaled coefficient meets the
binary-size bound at every precision where any factorial digit can survive. -/
theorem reading_lower {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (order : p<q) (balanced : q<2*p) (width : 2^1023≤p) (full : 2^2047≤p*q)
    {e : ℕ} (depth : (p-1)/2≤e) (x : ℕ)
    (nonzero : 0<(((p*q-1)/2).factorial*x) % (p*q)^e) :
    2^(2047*2^1022)≤(((p*q-1)/2).factorial*x) % (p*q)^e := by
  apply literal_lower po width full nonzero
  apply (Nat.dvd_mod_iff (pow_dvd_pow (p*q) depth)).mpr
  apply dvd_mul_of_dvd_left
  have div := Int.modEq_iff_dvd.mp ((factorial_zero po qo order balanced ((p-1)/2)).mpr le_rfl)
  simp only [zero_sub,Int.dvd_neg] at div
  exact_mod_cast div

end PrimeFactors.CubicHasseTrinomialPrecision
