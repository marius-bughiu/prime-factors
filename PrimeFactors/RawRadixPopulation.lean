import PrimeFactors.RawRadixAcceptance
import PrimeFactors.ClippedRadixPopulation

/-! # The unguarded radix reader across all binary widths

On a product of odd primes of equal bit length, the raw reader succeeds at
a width exactly when the square guard succeeds or the negative-discriminant
candidate is divisible by one prime. The two events can occur at different
widths for the same product. -/
namespace PrimeFactors.RawRadixPopulation

open Finset MixedPrefixSample CarryFreeRadixProduct ClippedRadixCarry
open GuardedRadixPopulation (guardedRead Guard)

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

private theorem gcd_of_multiple {p q t : ℕ} (hq : q.Prime) (pos : 0<t)
    (small : t<p*q) (dvd : p∣t) : (p*q).gcd t=p := by
  obtain ⟨j,rfl⟩ := dvd
  have jp : 0<j := Nat.pos_of_mul_pos_left pos
  have jq : j<q := Nat.lt_of_mul_lt_mul_left small
  have cop := hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt jp jq)
  rw [Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]

private theorem clipped_recovers {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (big : 1<B)
    (ap : 0<high B (p*q)) (neg : negative B (p*q))
    (dv : p∣candidate B (p*q) ∨ q∣candidate B (p*q)) :
    readout B (p*q)=p ∨ readout B (p*q)=q := by
  have bp : 0<B := by omega
  let t := candidate B (p*q)
  have pos : 0<t := (Nat.mul_pos ap bp).trans_le (Nat.le_add_right ..)
  have le : t*B≤p*q := by
    change candidate B _ * B ≤ _
    rw [candidate_eq neg]
    exact (sandwich bp).1
  have small : t<p*q := (lt_mul_of_one_lt_right pos big).trans_le le
  change (p*q).gcd t=p ∨ (p*q).gcd t=q
  rcases dv with pd|qd
  · exact Or.inl (gcd_of_multiple hq pos small pd)
  · rw [Nat.mul_comm p q] at small ⊢
    exact Or.inr (gcd_of_multiple hp pos small qd)

/-- This equivalence holds at each positive width, including widths for
which the radix exceeds both primes. -/
theorem at_width {p q w k : ℕ} (hp : p.Prime) (hq : q.Prime) (odd : Odd (p*q))
    (pl : 2^w≤p) (pu : p<2^(w+1)) (ql : 2^w≤q) (qu : q<2^(w+1)) (kp : 0<k) :
    (readout (2^k) (p*q)=p ∨ readout (2^k) (p*q)=q) ↔
      (guardedRead (2^k) (p*q)=some p ∨ guardedRead (2^k) (p*q)=some q) ∨
      (0<high (2^k) (p*q) ∧ negative (2^k) (p*q) ∧
        (p∣candidate (2^k) (p*q) ∨ q∣candidate (2^k) (p*q))) := by
  have bp := Nat.two_pow_pos k
  have big : 1<(2:ℕ)^k := Nat.one_lt_pow kp.ne' (by decide)
  constructor
  · intro hit
    by_cases narrow : k≤w
    · have le : 2^k≤2^w := Nat.pow_le_pow_right (by decide) narrow
      have pb := le.trans pl
      have qb := le.trans ql
      have ap : 0<high (2^k) (p*q) := Nat.div_pos
        (by rw [pow_two]; exact Nat.mul_le_mul pb qb) (pow_pos bp _)
      by_cases neg : negative (2^k) (p*q)
      · have d : readout (2^k) (p*q) ∣ candidate (2^k) (p*q) := Nat.gcd_dvd_right ..
        refine Or.inr ⟨ap,neg,?_⟩
        rcases hit with eq|eq
        · rw [eq] at d
          exact Or.inl d
        · rw [eq] at d
          exact Or.inr d
      · exact Or.inl ((RawRadixAcceptance.nonnegative_iff bp pb qb ap
          (RawRadixAcceptance.low_positive odd kp) (le_of_not_gt neg)).mp hit)
    · have le : 2^(w+1)≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have no := RawRadixAcceptance.wide hp.one_lt hq.one_lt (pu.trans_le le) (qu.trans_le le)
      exact False.elim (hit.elim no.1 no.2)
  · rintro (guarded | ⟨ap,neg,dv⟩)
    · by_cases pass : Guard (2^k) (p*q)
      · simpa only [guardedRead,if_pos pass,Option.some.injEq] using guarded
      · simp [guardedRead,pass] at guarded
    · exact clipped_recovers hp hq big ap neg dv

/-- Every eligible pair for which some positive dyadic width gives a prime. -/
noncomputable def hits : Finset (ℕ×ℕ) := by
  classical exact eligible.filter fun z => ∃ k : ℕ, 0<k ∧
    (readout (2^k) (z.1*z.2)=z.1 ∨ readout (2^k) (z.1*z.2)=z.2)

attribute [local irreducible] hits GuardedRadixPopulation.hits
  ClippedRadixPopulation.clippedHits eligible sample ordered primes

theorem hits_eq : hits = GuardedRadixPopulation.hits ∪ ClippedRadixPopulation.clippedHits := by
  classical
  ext ⟨p,q⟩
  simp only [hits,GuardedRadixPopulation.hits,ClippedRadixPopulation.clippedHits,mem_filter,mem_union]
  have at_k (h : (p,q)∈eligible) {k : ℕ} (kp : 0<k) := by
    rw [eligible,sample,mem_filter] at h
    obtain ⟨P,Q,_,_,_⟩ := (mem_ordered (z:=(p,q)) (E:=fun _ => True)).mp h.1
    simp only [primes,mem_filter,mem_Ico] at P Q
    have top : 2*X=(2:ℕ)^(1023+1) := by decide +kernel
    have xl : 2<X := by decide +kernel
    have po := P.2.odd_of_ne_two ((xl.trans_le P.1.1).ne')
    have qo := Q.2.odd_of_ne_two ((xl.trans_le Q.1.1).ne')
    exact at_width P.2 Q.2 (po.mul qo) P.1.1 (P.1.2.trans_eq top) Q.1.1 (Q.1.2.trans_eq top) kp
  constructor
  · rintro ⟨h,k,kp,hit⟩
    rcases (at_k h kp).mp hit with pass|clip
    · exact Or.inl ⟨h,k,kp,pass⟩
    · exact Or.inr ⟨h,k,kp,clip⟩
  · rintro (⟨h,k,kp,pass⟩ | ⟨h,k,kp,clip⟩)
    · exact ⟨h,k,kp,(at_k h kp).mpr (Or.inl pass)⟩
    · exact ⟨h,k,kp,(at_k h kp).mpr (Or.inr clip)⟩

theorem capacity : hits.card ≤ 2^1386 + 2^1537 := by
  rw [hits_eq]
  refine (card_union_le ..).trans (Nat.add_le_add ?_ ClippedRadixPopulation.capacity)
  rw [GuardedRadixPopulation.hits_eq]
  exact CarryFreeRadixPopulation.capacity

/-- Under uniform sampling of distinct 1024-bit primes conditioned on
a 2048-bit product, the fraction returning a prime at any binary width
is strictly below 2⁻⁴⁸⁴. -/
theorem fraction : 2^484*hits.card < eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^484) capacity)).trans_lt
    ((by decide +kernel : 21000000*(2^484*(2^1386+2^1537))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.RawRadixPopulation
