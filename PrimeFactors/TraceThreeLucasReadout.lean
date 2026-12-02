import PrimeFactors.TraceThreeLucasMatrix

/-! A passing Lucas index and one failed divisor index certify a signed sum
or gap congruence. Which of the two is read is determined by the public
Jacobi symbol. -/
namespace PrimeFactors.TraceThreeLucasReadout

open TraceThreeLucasRank
open private symbol_cases index_cast from PrimeFactors.TraceThreeLucasRank

private theorem saturated {m E r k : ℕ} (prime : r.Prime) (power : r^k∣E) (div : m∣E)
    (miss : ¬m∣E/r) : r^k∣m := by
  obtain ⟨h,hh⟩ := div
  have cop : r.Coprime h := by
    apply prime.coprime_iff_not_dvd.mpr
    rintro ⟨t,ht⟩
    apply miss
    rw [hh,ht,show m*(r*t)=r*(m*t) by ring,Nat.mul_div_cancel_left _ prime.pos]
    exact dvd_mul_right ..
  exact (cop.pow_left k).dvd_of_dvd_mul_right (hh ▸ power)

/-- A miss after division by r certifies the whole known r-power in the
public index as a common signed predecessor divisor. -/
theorem power_common {p q r k : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pb : 5<p) (qb : 5<q) (prime : r.Prime) (power : r^k∣TraceThreeLucasRank.index (p*q))
    (pass : p*q∣term (TraceThreeLucasRank.index (p*q)))
    (miss : ¬p*q∣term (TraceThreeLucasRank.index (p*q)/r)) :
    r^k∣(TraceThreeLucasRank.index p).gcd (TraceThreeLucasRank.index q) := by
  obtain ⟨u,_,cr⟩ := local_rank pp pb
  obtain ⟨v,_,cs⟩ := local_rank qp qb
  have tag (j : ℕ) : p*q∣term j ↔ u.lcm v∣j := by
    rw [Nat.lcm_dvd_iff]
    exact ⟨fun h => ⟨(cr j).mp ((dvd_mul_right ..).trans h),(cs j).mp ((dvd_mul_left ..).trans h)⟩,
      fun h => ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd ((cr j).mpr h.1) ((cs j).mpr h.2)⟩
  have found := saturated prime power ((tag _).mp pass) (fun d => miss ((tag _).mpr d))
  exact found.trans ((tag _).mp (common_term pp qp ne pb qb pass))

/-- The factor-aware signed linear form underlying both public alternatives. -/
theorem signed {p q D : ℕ} (pp : p.Prime) (qp : q.Prime) (pb : 5<p) (qb : 5<q)
    (known : D∣(TraceThreeLucasRank.index p).gcd (TraceThreeLucasRank.index q)) :
    (jacobiSym 5 q)*(p:ℤ) + (jacobiSym 5 p)*(q:ℤ) ≡ (p:ℤ)*q + jacobiSym 5 (p*q) [ZMOD (D:ℤ)^2] := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have a : D∣TraceThreeLucasRank.index p := known.trans (Nat.gcd_dvd_left ..)
  have b : D∣TraceThreeLucasRank.index q := known.trans (Nat.gcd_dvd_right ..)
  rw [←Int.natCast_dvd_natCast,index_cast pp.pos (symbol_cases pb)] at a
  rw [←Int.natCast_dvd_natCast,index_cast qp.pos (symbol_cases qb)] at b
  rw [Int.modEq_iff_dvd,jacobiSym.mul_right' 5 pp.ne_zero qp.ne_zero,sq]
  convert mul_dvd_mul a b using 1
  ring

/-- Only the public symbol determines whether the two congruence classes
describe the sum or the gap. The common orientation remains unknown. -/
theorem readout {p q r k : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (pb : 5<p) (qb : 5<q) (prime : r.Prime) (power : r^k∣TraceThreeLucasRank.index (p*q))
    (pass : p*q∣term (TraceThreeLucasRank.index (p*q)))
    (miss : ¬p*q∣term (TraceThreeLucasRank.index (p*q)/r)) :
    let M := ((r^k:ℕ):ℤ)^2
    (jacobiSym 5 (p*q)=1 → (p:ℤ)+q ≡ (p:ℤ)*q+1 [ZMOD M] ∨
      -((p:ℤ)+q) ≡ (p:ℤ)*q+1 [ZMOD M]) ∧
    (jacobiSym 5 (p*q)= -1 → (q:ℤ)-p ≡ (p:ℤ)*q-1 [ZMOD M] ∨
      -((q:ℤ)-p) ≡ (p:ℤ)*q-1 [ZMOD M]) := by
  letI : Fact p.Prime := ⟨pp⟩
  letI : Fact q.Prime := ⟨qp⟩
  have h := signed pp qp pb qb (power_common pp qp ne pb qb prime power pass miss)
  have prod := jacobiSym.mul_right' 5 pp.ne_zero qp.ne_zero
  rw [prod] at h ⊢
  rcases symbol_cases pb with a|a <;> rcases symbol_cases qb with b|b <;>
    simp only [a,b,one_mul,mul_one,neg_one_mul,mul_neg,neg_neg,neg_add_rev,sub_eq_add_neg] at h ⊢ <;>
    simp_all [add_comm,add_left_comm,add_assoc]

open TraceThreeLucasMatrix Matrix
open scoped Matrix

/-- At the selected mixed-sign product the failed power has a unit off-diagonal
entry, so its gcd does not return a proper divisor. -/
theorem probes_377 :
    jacobiSym 5 377= -1 ∧ TraceThreeLucasRank.index 377=378 ∧ 7∣378 ∧ 377∣term 378 ∧ ¬377∣term 54 ∧
    ((A (ZMod 377))^54) 0 1=374 ∧ Nat.gcd 374 377=1 := by
  let M := A (ZMod 377)
  have seven : M^7=!![233,0;0,233] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have period : M^14=1 := by
    rw [show 14=7+7 by decide,pow_add,seven]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hit : M^378=1 := by rw [show 378=14*27 by decide,pow_mul,period,one_pow]
  have check : (M^54) 0 1=374 := by
    rw [show 54=14*3+12 by decide,pow_add,pow_mul,period,one_pow,one_mul]
    decide +kernel
  have j : jacobiSym 5 377= -1 := by norm_num
  exact ⟨j,by rw [TraceThreeLucasRank.index,if_neg (by omega)],by decide,scalar_of_identity hit,
    fun h => (by decide : (374:ZMod 377)≠0) (check.symm.trans ((scalar_iff ..).mpr h)),check,by decide⟩

/-- At the selected same-sign product, base prime 3 certifies the full power 9
from E=1,818 using the single divisor-index 606. -/
theorem probes_1819 :
    jacobiSym 5 1819=1 ∧ TraceThreeLucasRank.index 1819=1818 ∧ 3^2∣1818 ∧
    1819∣term 1818 ∧ ¬1819∣term 606 ∧ ((A (ZMod 1819))^606) 0 1=1675 ∧ Nat.gcd 1675 1819=1 := by
  let M := A (ZMod 1819)
  have nine : M^9=!![543,765;765,1597] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have eighteen : M^18=!![1497,0;0,1497] := by
    rw [show 18=9+9 by decide,pow_add,nine]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have period : M^36=1 := by
    rw [show 36=18+18 by decide,pow_add,eighteen]
    ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  have hit : (M^1818) 0 1=0 := by
    rw [show 1818=36*50+18 by decide,pow_add,pow_mul,period,one_pow,one_mul,eighteen]
    decide +kernel
  have check : (M^606) 0 1=1675 := by
    rw [show 606=36*16+(18+12) by decide,pow_add,pow_mul,period,one_pow,one_mul,pow_add,eighteen]
    decide +kernel
  have j : jacobiSym 5 1819=1 := by norm_num
  exact ⟨j,by rw [TraceThreeLucasRank.index,if_pos j],by decide,(scalar_iff ..).mp hit,
    fun h => (by decide : (1675:ZMod 1819)≠0) (check.symm.trans ((scalar_iff ..).mpr h)),check,by decide⟩

/-- The selected control factors are certified only to check the reported
signed alternatives. -/
theorem control_sums :
    Nat.Prime 13 ∧ Nat.Prime 29 ∧ 13*29=377 ∧ -((29:ℤ)-13) ≡ 33 [ZMOD 49] ∧
    Nat.Prime 17 ∧ Nat.Prime 107 ∧ 17*107=1819 ∧ -((17:ℤ)+107) ≡ 38 [ZMOD 81] := by
  exact ⟨by norm_num,by norm_num,by decide,by decide,by norm_num,by norm_num,by decide,by decide⟩

end PrimeFactors.TraceThreeLucasReadout
