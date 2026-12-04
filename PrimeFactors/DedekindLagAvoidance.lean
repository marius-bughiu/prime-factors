import PrimeFactors.DedekindLagCounts
import PrimeFactors.AffineNonsquareSign
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Simultaneous quadratic nonresidues for the discriminants of all the
p-multiple lags in a prescribed interval. -/
namespace PrimeFactors.DedekindLagAvoidance

open Finset

private theorem prime_in_class {m a : ℕ} (hm : 0 < m) (cop : a.Coprime m) (L : ℕ) :
    ∃ p > L, p.Prime ∧ p ≡ a [MOD m] := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨p, bound, pp, eq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod ((ZMod.isUnit_iff_coprime ..).mpr cop) L
  exact ⟨p, bound, pp, (ZMod.natCast_eq_natCast_iff ..).mp eq⟩

private def base (K : ℕ) := (2*K+2).factorial

private def tag (K i : ℕ) := (i * base K)^2 + 1

private theorem tag_odd (K i : ℕ) : Odd (tag K i) := by
  have two : 2 ∣ base K := Nat.dvd_factorial (by decide) (by omega)
  obtain ⟨v,hv⟩ := two
  exact ⟨2*(i*v)^2, by unfold tag; rw [hv]; ring⟩

private theorem tag_nonsquare {K i : ℕ} (hi : 0 < i) : ¬IsSquare (tag K i) := by
  have bpos := Nat.mul_pos hi (Nat.factorial_pos (2*K+2))
  change 0 < i * base K at bpos
  rintro ⟨c, hc⟩
  change (i * base K)^2+1=c*c at hc
  by_cases le : c ≤ i * base K
  · nlinarith only [hc, Nat.mul_self_le_mul_self le]
  · have step : i*base K+1≤c := by omega
    nlinarith only [hc, Nat.mul_self_le_mul_self step, bpos]

private theorem tag_coprime_lt {K i j : ℕ} (ij : i < j) (jK : j ≤ K) :
    (tag K i).Coprime (tag K j) := by
  apply Nat.coprime_of_dvd
  intro l prime li lj
  letI : Fact l.Prime := ⟨prime⟩
  have zero {v : ℕ} (h : l ∣ tag K v) : ((v:ZMod l)*base K)^2+1=0 := by
    simpa only [tag, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr h
  have split : ((j:ZMod l)-i)*(j+i)=0 := by
    linear_combination (j:ZMod l)^2 * zero li - (i:ZMod l)^2 * zero lj
  have small : l ≤ 2*K+2 := by
    rcases mul_eq_zero.mp split with left|right
    · have h : ((j-i:ℕ):ZMod l)=0 := by rwa [Nat.cast_sub ij.le]
      have := Nat.le_of_dvd (by omega : 0<j-i) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
      omega
    · have h : ((j+i:ℕ):ZMod l)=0 := by rwa [Nat.cast_add]
      have := Nat.le_of_dvd (by omega : 0<j+i) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
      omega
  have bz : (base K : ZMod l)=0 :=
    (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr (Nat.dvd_factorial prime.pos small)
  simpa [bz] using zero li

private theorem tag_coprime_base (K i : ℕ) : (2*base K).Coprime (tag K i) := by
  refine Nat.coprime_mul_iff_left.mpr ⟨(tag_odd K i).coprime_two_left, ?_⟩
  apply Nat.coprime_of_dvd
  intro l prime lb li
  letI : Fact l.Prime := ⟨prime⟩
  have zero := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr li
  have bz := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr lb
  simp [tag,bz] at zero

/-- Above any bound there is a prime p for which each discriminant factors
into its own odd nonsquare and a cofactor coprime to every one of those nonsquares. -/
theorem prescribe_first (K L : ℕ) :
    ∃ p > L, p.Prime ∧ ∃ m r : ℕ → ℕ,
      (∀ i ∈ Icc 1 K, Odd (m i) ∧ ¬ IsSquare (m i) ∧ 0 < r i ∧
        (i*p)^2+4 = m i * r i) ∧
      (∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, i ≠ j → (m i).Coprime (m j)) ∧
      (∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, (m i).Coprime (r j)) := by
  classical
  let S := Icc 1 K
  let M := ∏ i ∈ S, tag K i
  have Mpos : 0<M := prod_pos fun i _ => (tag_odd K i).pos
  have cop : (2*base K).Coprime M := Nat.Coprime.prod_right fun i _ => tag_coprime_base K i
  obtain ⟨p, bound, pp, cong⟩ := prime_in_class (pow_pos Mpos 2) (cop.pow_right 2) (max L (2*base K))
  have large := lt_of_le_of_lt (le_max_right ..) bound
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' large.le).mp cong.symm
  have shape : p = 2*base K + M^2*t := by omega
  let u := fun i => M / tag K i * t * i^2 * (4*base K+M^2*t)
  let r := fun i => 4 + M*u i
  refine ⟨p, lt_of_le_of_lt (le_max_left ..) bound, pp, tag K, r, ?_, ?_, ?_⟩
  · intro i hi
    have div : tag K i ∣ M := dvd_prod_of_mem _ hi
    have cancel := Nat.div_mul_cancel div
    refine ⟨tag_odd K i, tag_nonsquare (mem_Icc.mp hi).1, by dsimp [r]; omega, ?_⟩
    calc
      (i*p)^2+4 = 4*tag K i + M^2*t*i^2*(4*base K+M^2*t) := by rw [shape]; unfold tag; ring
      _ = tag K i * r i := by
        dsimp only [r,u]
        rw [show tag K i * (4 + M * (M / tag K i * t * i^2 * (4*base K+M^2*t))) =
          4*tag K i + (M / tag K i * tag K i)*M*t*i^2*(4*base K+M^2*t) by ring, cancel]
        ring
  · intro i hi j hj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact tag_coprime_lt lt (mem_Icc.mp hj).2
    · exact (tag_coprime_lt gt (mem_Icc.mp hi).2).symm
  · intro i hi j _
    apply Nat.Coprime.coprime_dvd_left (dvd_prod_of_mem (tag K) hi)
    apply (Nat.coprime_add_mul_left_right M 4 (u j)).mpr
    have two : M.Coprime 2 := Nat.Coprime.prod_left fun i _ => (tag_odd K i).coprime_two_right
    exact two.pow_right 2

/-- Simultaneously prescribe negative characters using the private odd
nonsquare factors and give the complementary factors positive characters. -/
theorem prescribe_second (K L : ℕ) {m r : ℕ → ℕ}
    (data : ∀ i ∈ Icc 1 K, Odd (m i) ∧ ¬ IsSquare (m i) ∧ 0 < r i)
    (pair : ∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, i ≠ j → (m i).Coprime (m j))
    (cross : ∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, (m i).Coprime (r j)) :
    ∃ q > L, q.Prime ∧ q % 4 = 1 ∧
      ∀ i ∈ Icc 1 K, jacobiSym ((m i * r i : ℕ) : ℤ) q = -1 := by
  classical
  let S := Icc 1 K
  let R := ∏ i ∈ S, r i
  let M := ∏ i ∈ S, m i
  have rp : 0 < R := prod_pos fun i hi => (data i hi).2.2
  have mp : 0 < M := prod_pos fun i hi => (data i hi).1.pos
  have chooseNeg (i) (hi : i ∈ S) :=
    AffineNonsquareSign.nonprincipal (data i hi).1 (data i hi).2.1
  let y (i : ℕ) := if h : i ∈ S then (chooseNeg i h).choose else 1
  have neg (i) (hi : i ∈ S) : jacobiSym (y i : ℤ) (m i) = -1 := by
    simpa [y,hi] using (chooseNeg i hi).choose_spec
  let x := Nat.chineseRemainderOfFinset y m S (fun i hi => (data i hi).1.pos.ne')
    (fun _ hi _ hj neq => pair _ hi _ hj neq)
  have xc : x.val.Coprime M := Nat.Coprime.prod_right fun i hi => by
    have ch := jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr (x.property i hi))
    have value := ch.trans (neg i hi)
    by_contra fail
    have z := jacobiSym.eq_zero_iff.mpr ⟨(data i hi).1.pos.ne',
      (by simpa only [Int.gcd_natCast_natCast] using fail : (x.val:ℤ).gcd (m i) ≠ 1)⟩
    omega
  have cop : M.Coprime (4*R) := Nat.Coprime.prod_left fun i hi =>
    (((data i hi).1.coprime_two_right.pow_right 2).mul_right
      (Nat.Coprime.prod_right fun j hj => cross i hi j hj))
  let a := Nat.chineseRemainder cop x.val 1
  have ac : a.val.Coprime (M*(4*R)) := Nat.Coprime.mul_right
    (a.property.1.gcd_eq.trans xc) (by simpa using a.property.2.gcd_eq)
  obtain ⟨q,bound,qp,cong⟩ := prime_in_class (mul_pos mp (by positivity)) ac (max L 2)
  have qM := (cong.of_dvd (dvd_mul_right M (4*R))).trans a.property.1
  have qR := (cong.of_dvd (dvd_mul_left (4*R) M)).trans a.property.2
  have four : q % 4 = 1 := qR.of_dvd (dvd_mul_right 4 R)
  have odd := qp.odd_of_ne_two (by have := le_max_right L 2; omega)
  refine ⟨q, lt_of_le_of_lt (le_max_left ..) bound, qp, four, ?_⟩
  intro i hi
  have qm := (qM.of_dvd (dvd_prod_of_mem m hi)).trans (x.property i hi)
  have negative : jacobiSym (m i : ℤ) q = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (data i hi).1 four]
    exact (jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr qm)).trans (neg i hi)
  have qr := qR.of_dvd (Nat.mul_dvd_mul_left 4 (dvd_prod_of_mem r hi))
  have positive : jacobiSym (r i : ℤ) q = 1 := by
    rw [jacobiSym.mod_right' _ odd, qr, Nat.mod_eq_of_lt (by nlinarith only [(data i hi).2.2] : 1 < 4*r i)]
    exact jacobiSym.one_right _
  rw [Nat.cast_mul,jacobiSym.mul_left,negative,positive,Int.neg_mul,one_mul]

/-- Every finite list of positive lag multiples of p can simultaneously have
a nonsquare discriminant at q, with both primes arbitrarily large. -/
theorem nonsquares (K L : ℕ) :
    ∃ p > L, p.Prime ∧ ∃ q > max p (K*p), q.Prime ∧
      ∀ i ∈ Icc 1 K, ¬IsSquare (((i*p:ℕ):ZMod q)^2+4) := by
  obtain ⟨p,large,pp,m,r,data,pair,cross⟩ := prescribe_first K L
  obtain ⟨q,huge,qp,_,sign⟩ := prescribe_second K (max p (K*p))
    (fun i hi => ⟨(data i hi).1,(data i hi).2.1,(data i hi).2.2.1⟩) pair cross
  letI : Fact q.Prime := ⟨qp⟩
  refine ⟨p,large,pp,q,huge,qp,?_⟩
  intro i hi
  have value := sign i hi
  rw [←(data i hi).2.2.2] at value
  simpa only [Int.cast_natCast,Int.cast_add,Int.cast_pow,Int.cast_ofNat,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
    (ZMod.nonsquare_of_jacobiSym_eq_neg_one value)

/-- For every fixed multiple K and every lower bound on the smaller prime,
some semiprime has no mixed fractional collision anywhere at any positive
lag through K*p. The construction imposes no upper bound on the factor ratio. -/
theorem no_short_mixed (K L : ℕ) :
    ∃ p > max 4 L, p.Prime ∧ ∃ q > max p (K*p), q.Prime ∧
      ∀ h ∈ Icc 1 (K*p), ∀ a : ZMod (p*q), ¬DedekindLagCounts.mixed (h:ZMod (p*q)) a := by
  obtain ⟨p,large,pp,q,huge,qp,non⟩ := nonsquares K (max 4 L)
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have pq := lt_of_le_of_lt (le_max_left ..) huge
  have cop := (Nat.coprime_primes pp qp).mpr pq.ne
  refine ⟨p,large,pp,q,huge,qp,?_⟩
  intro h hh a
  obtain ⟨hp,cap⟩ := mem_Icc.mp hh
  have qh := Nat.not_dvd_of_pos_of_lt hp (cap.trans_lt ((le_max_right ..).trans_lt huge))
  by_cases ph : p ∣ h
  · obtain ⟨i,hi⟩ := ph
    have eq : h=i*p := hi.trans (Nat.mul_comm ..)
    have ip : 0 < i := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      simp_all
    have ik : i≤K := Nat.le_of_mul_le_mul_right (eq ▸ cap) pp.pos
    intro hit
    exact non i (mem_Icc.mpr ⟨ip,ik⟩) (eq ▸ DedekindLagCounts.square_of_mixed cop ⟨i,hi⟩ qh hit)
  · have unit := (ZMod.isUnit_iff_coprime h (p*q)).mpr
      ((pp.coprime_iff_not_dvd.mpr ph).symm.mul_right (qp.coprime_iff_not_dvd.mpr qh).symm)
    exact DedekindLagCounts.unit_lag _ a unit

end PrimeFactors.DedekindLagAvoidance
