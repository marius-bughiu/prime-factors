import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Data.Int.ModEq

/-! At a prime divisor of a product the characteristic polynomial of any
integer matrix powered at that product agrees with its characteristic
polynomial powered at the partner. This holds for every matrix size and
every positive or zero multiplier of the public index. -/
namespace PrimeFactors.MatrixPartnerTrace

open Matrix Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def reading (A : Matrix ι ι ℤ) (n : ℕ) := (A^n).trace

private theorem cast_reading (A : Matrix ι ι ℤ) (n p : ℕ) :
    (reading A n:ZMod p)=(((Int.castRingHom (ZMod p)).mapMatrix A)^n).trace := by
  let f:=Int.castRingHom (ZMod p)
  have eq:=AddMonoidHom.map_trace f (A^n)
  change f ((A^n).trace)=(((f.mapMatrix A)^n).trace)
  calc _ = (f.mapMatrix (A^n)).trace := eq
       _ = _ := by rw [map_pow]

theorem partner_charpoly {p : ℕ} (A : Matrix ι ι (ZMod p)) [Fact p.Prime] (q k : ℕ) :
    (A^(p*q*k)).charpoly=(A^(q*k)).charpoly := by
  rw [show p*q*k=q*k*p by ring, pow_mul,ZMod.charpoly_pow_card]

theorem partner (A : Matrix ι ι ℤ) {p : ℕ} (pp : p.Prime) (q k : ℕ) :
    reading A (p*q*k) ≡ reading A (q*k) [ZMOD p] := by
  letI : Fact p.Prime:=⟨pp⟩
  apply (ZMod.intCast_eq_intCast_iff' ..).mp
  rw [cast_reading,cast_reading,show p*q*k=q*k*p by ring,pow_mul,ZMod.trace_pow_card,ZMod.pow_card]

theorem local_dvd (A : Matrix ι ι ℤ) {p : ℕ} (pp : p.Prime) (q k : ℕ) (target : ℤ) :
    (p:ℤ)∣reading A (p*q*k)-target ↔ (p:ℤ)∣reading A (q*k)-target := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub,(ZMod.intCast_eq_intCast_iff' ..).mpr (partner A pp q k)]

/-- For two distinct primes, both divisibilities at the shorter partner
indices are necessary and sufficient for the observed product divisibility. -/
theorem whole_iff (A : Matrix ι ι ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (k : ℕ) (target : ℤ) :
    p*q∣(reading A (p*q*k)-target).natAbs ↔ (p:ℤ)∣reading A (q*k)-target ∧ (q:ℤ)∣reading A (p*k)-target := by
  let v:=reading A (p*q*k)-target
  have conv (m : ℕ) : m∣v.natAbs ↔ (m:ℤ)∣v := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  have right : (q:ℤ)∣v ↔ (q:ℤ)∣reading A (p*k)-target := by
    change (q:ℤ)∣reading A (p*q*k)-target ↔ _
    rw [Nat.mul_comm p q]
    exact local_dvd A qp p k target
  have left : (p:ℤ)∣v ↔ (p:ℤ)∣reading A (q*k)-target := local_dvd A pp q k target
  rw [←left,←right,←conv,←conv]
  exact ⟨fun h=>⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
    fun ⟨a,b⟩=>((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd a b⟩

end PrimeFactors.MatrixPartnerTrace
