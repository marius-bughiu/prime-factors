import PrimeFactors.QuotientStripAllocationRange

/-! # Common square content comes only from the multiplier

When the two positive coordinates sum to less than a product of distinct
primes, neither coordinate can contain the entire product. Its two primes
must occur on opposite sides. Neither prime can divide the trace.
-/

namespace PrimeFactors.QuotientStripAllocationContent

open QuotientStripGlobalSquare

private theorem prime_not_dvd_sum {p q A B : ℕ} (hp : p.Prime) (hq : q.Prime)
    (distinct : p≠q) (ap : 0<A) (bp : 0<B) (la : A<p*q) (lb : B<p*q)
    (pd : p∣A*B) (qd : q∣A*B) : ¬p∣A+B := by
  intro sum
  have cp := (Nat.coprime_primes hp hq).mpr distinct
  obtain ⟨pa,pb⟩ : p∣A ∧ p∣B := by
    rcases hp.dvd_mul.mp pd with h|h
    · exact ⟨h,(Nat.dvd_add_iff_right h).mpr sum⟩
    · exact ⟨(Nat.dvd_add_iff_left h).mpr sum,h⟩
  rcases hq.dvd_mul.mp qd with qa|qb
  · exact (Nat.not_dvd_of_pos_of_lt ap la) (cp.mul_dvd_of_dvd_of_dvd pa qa)
  · exact (Nat.not_dvd_of_pos_of_lt bp lb) (cp.mul_dvd_of_dvd_of_dvd pb qb)

/-- Any true trace strictly below N is a unit modulo N, even when the
multiplier shares one of N's prime factors. -/
theorem trace_coprime {p q k z d : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (kp : 0<k) (small : z<p*q) (row : Row (p*q) k z d) : z.Coprime (p*q) := by
  obtain ⟨A,B,ap,bp,sum,prod⟩ := positive_pair (Nat.mul_pos hp.pos hq.pos) kp row
  have la : A<p*q := by omega
  have lb : B<p*q := by omega
  have divides : p*q∣A*B := prod ▸ dvd_mul_left _ _
  have pd := (Nat.dvd_mul_right p q).trans divides
  have qd := (Nat.dvd_mul_left q p).trans divides
  rw [←sum]
  apply Nat.Coprime.mul_right
  · exact (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_sum hp hq distinct ap bp la lb pd qd)).symm
  · apply (hq.coprime_iff_not_dvd.mpr _).symm
    exact prime_not_dvd_sum hq hp distinct.symm ap bp (by simpa [Nat.mul_comm] using la)
      (by simpa [Nat.mul_comm] using lb) qd pd

private theorem content_eq_of_coprime {N k z : ℕ} (good : z.Coprime N) :
    (z^2).gcd (k*N)=(z^2).gcd k := by
  calc
    _ = (k*N).gcd (z^2) := Nat.gcd_comm ..
    _ = k.gcd (z^2) := (good.pow_left 2).symm.gcd_mul_right_cancel k
    _ = _ := Nat.gcd_comm ..

/-- The full content can be computed against k alone on any true row;
a separate assumption that k is coprime to N is unnecessary. -/
theorem content_eq {p q k z d : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (kp : 0<k) (small : z<p*q) (row : Row (p*q) k z d) :
    (z^2).gcd (k*(p*q))=(z^2).gcd k :=
  content_eq_of_coprime (trace_coprime hp hq distinct kp small row)

theorem content_dvd {p q k z d : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (kp : 0<k) (small : z<p*q) (row : Row (p*q) k z d) : (z^2).gcd (k*(p*q))∣k := by
  rw [content_eq hp hq distinct kp small row]
  exact Nat.gcd_dvd_right ..

/-- For an arbitrary product, a failed content test at 0<z<N already gives
a proper divisor via gcd(z,N). This consequence does not need a square. -/
theorem proper_gcd_of_content_failure {N k z : ℕ} (zp : 0<z) (small : z<N)
    (bad : ¬(z^2).gcd (k*N)∣k) : 1<z.gcd N ∧ z.gcd N<N ∧ z.gcd N∣N := by
  have gp := Nat.gcd_pos_of_pos_left N zp
  have ne : z.gcd N≠1 := by
    intro eq
    exact bad ((content_eq_of_coprime (k:=k) (show z.Coprime N from eq)).symm ▸ Nat.gcd_dvd_right ..)
  exact ⟨by omega,(Nat.le_of_dvd zp (Nat.gcd_dvd_left z N)).trans_lt small,Nat.gcd_dvd_right ..⟩

/-- A label passing the experiment's fixed residue screens and square-content
check. Its full gcd fails divisibility and the trace gcd yields 29. -/
theorem rejected_example : (1363^2).gcd (58*(29*53))=841 ∧ ¬841∣58 ∧
    Nat.gcd 1363 (29*53)=29 ∧ ∀ d, ¬Row (29*53) 58 1363 d := by
  refine ⟨by decide,by decide,by decide,fun d row => ?_⟩
  have divides := content_dvd (by decide : Nat.Prime 29) (by decide : Nat.Prime 53)
    (by decide) (by decide : 0<58) (by decide : 1363<29*53) row
  exact (by decide : ¬(1363^2).gcd (58*(29*53))∣58) divides

end PrimeFactors.QuotientStripAllocationContent
