import PrimeFactors.TiltedTraceBand
import PrimeFactors.WideScale

/-! Concrete public parameters for a pair of 1,024-bit primes whose
product has 2,048 bits. Only table lengths are bounded here. -/
namespace PrimeFactors.TiltedTraceBand

set_option maxRecDepth 2000
set_option exponentiation.threshold 8192
set_option maxHeartbeats 600000

private abbrev core : ℕ :=
  340629959667525747042898005148800676038098531445425540144893560082548384259683389545025659485931892392386788139659904535

abbrev modulus : ℕ := 1705*core
abbrev height : ℕ := 11*2^402
abbrev cutoff : ℕ := 21*2^203
private abbrev cap : ℕ := 2^1024
private abbrev lower : ℕ := 707*cap/1000
private abbrev slack : ℕ := cap*(12*modulus)/(cutoff+1)

private theorem rescale {k x : ℕ} (kp : 0 < k) (div : k ∣ x) :
    (k*x).totient=x.totient*k := by
  have mul := Nat.totient_gcd_mul_totient_mul k x
  rw [Nat.gcd_eq_left div] at mul
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr kp)
  rw [←mul_assoc]
  exact mul

private theorem count {x k t y : ℕ} (co : Nat.Coprime 6 x) (eq : y=6*x)
    (val : y.totient=t) (kp : 0 < k) (div : k ∣ x) :
    2*(k*x).totient=t*k := by
  rw [eq,Nat.totient_mul co,show Nat.totient 6=2 by decide] at val
  rw [rescale kp div,←mul_assoc,val]

private theorem table {x : ℕ} (rows : 2*x =
    199183810352246363281298161307406241615727304265109178959521185026814655750567809261101820844588400640000000000000000000 * 1705) :
    x+height < 2^407 ∧ 2^811 < x*height ∧ x*height < 2^812 := by
  have num : x =
      169804198325290024697306682514563820977407526886005575062991810235359494027359057395089302270011611545600000000000000000000 := by omega
  rw [num]
  decide +kernel

private theorem combine_size {m x : ℕ} (em : m=1705*x) (eq : primorial 293=6*x)
    (co : Nat.Coprime 6 x) (div : 1705 ∣ x) :
    6*m=1705*primorial 293 ∧ m.totient+height < 2^407 ∧
      2^811 < m.totient*height ∧ m.totient*height < 2^812 := by
  rw [em]
  constructor
  · rw [eq]; ring
  · exact table (x:=(1705*x).totient)
      (count co eq wideScale_exact_rows.2 (by decide : 0 < 1705) div)

set_option maxRecDepth 10000 in
private theorem primorial_factor : primorial 293 = 6*core := by decide +kernel

/-- The row count uses every invertible residue. -/
theorem sizes : 6*modulus=1705*primorial 293 ∧
    modulus.totient+height < 2^407 ∧
    2^811 < modulus.totient*height ∧ modulus.totient*height < 2^812 :=
  combine_size (m:=modulus) (x:=core) rfl primorial_factor (by decide +kernel) (by decide +kernel)

/-- A fixed comparison budget for the unshifted rectangle. It uses
208/1000 of P on the p side and 293/1000 on the q side. -/
private abbrev oldCap : ℕ := 8*2^203
private abbrev oldWidth : ℕ :=
  (oldCap*((208*cap+999)/1000)+(12*modulus/(oldCap+1))*(cap-lower))/(24*modulus^2)

/-- Compare the two specified sufficient table sizes, without asserting
that either one is minimal. -/
theorem shorter : 4*height < (oldWidth+1)/2+1 := by decide +kernel

private theorem price : ((cutoff:ℤ)*(↑cap-↑lower)+↑slack)^2 <
    4*(cutoff:ℤ)*cap*(24*(modulus:ℤ)^2)*(2*height-1) := by decide +kernel

/-- The square-root and congruence conditions used in the integer proof
follow from the product and the public endpoint. -/
private theorem specialize {m N S P K D E H : ℕ}
    (pp : 0 < P) (mp : 0 < m) (kp : 0 < K) (cop : m.Coprime 24)
    (unit : N.Coprime (12*m)) (root : S=N.sqrt)
    (gap : (P:ℤ)-S ≤ D) (err : P*(12*m) < (K+1)*(E+1))
    (price : ((K:ℤ)*D+E)^2 < 4*K*P*(24*(m:ℤ)^2)*(2*H-1))
    (j : ℕ) (uj : j.Coprime m) :
    ∃ a t C : ℤ, 0 < a ∧ a ≤ K ∧
      ∀ p q : ℕ, N=p*q → 0 < p → p ≤ q → q ≤ P → p ≡ j [MOD m] →
        ∃ i : ℤ, |i| < H ∧ a*p+t*q = C+24*(m:ℤ)^2*i := by
  have co : IsCoprime (m:ℤ) 24 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr cop)
  have un : IsCoprime (N:ℤ) (12*m) := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr unit)
  obtain ⟨a,t,C,ap,ac,h⟩ := row (↑j) (Int.ofNat_pos.mpr pp) (Int.ofNat_pos.mpr mp) kp
    co un (Nat.isCoprime_iff_coprime.mpr uj.symm) gap (by exact_mod_cast err) price
  refine ⟨a,t,C,ap,ac,?_⟩
  intro p q prod pos ord cap lane
  obtain ⟨u₁,u₂⟩ := Nat.coprime_mul_iff_right.mp
    (unit.of_dvd_left (show p ∣ N from ⟨q,prod⟩))
  obtain ⟨x,hx⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr lane.symm)
  obtain ⟨k,hk⟩ := (u₁.of_dvd_right (by decide : 2 ∣ 12)).odd_of_right
  have sq := square_mod_twentyfour (u₁.of_dvd_right (by decide : 6 ∣ 12))
  have sp : p ≤ S := by rw [root,Nat.le_sqrt,prod]; gcongr
  have ss : S*S ≤ p*q := by rw [←prod,root]; exact Nat.sqrt_le N
  have sq' : S ≤ q := Nat.mul_self_le_mul_self_iff.mp
    (ss.trans (Nat.mul_le_mul_right q ord))
  have mean : 2*(S:ℤ) ≤ p+q := by
    have ss' : (S:ℤ)*S ≤ (p:ℤ)*q := by exact_mod_cast ss
    nlinarith only [ss',sq_nonneg ((q:ℤ)-p),Int.natCast_nonneg p,Int.natCast_nonneg q]
  refine h p q x (by exact_mod_cast prod) (Int.ofNat_pos.mpr pos)
    (Nat.isCoprime_iff_coprime.mpr u₂) (by omega) ⟨↑k,by omega⟩ ?_
    (by exact_mod_cast sp) (by exact_mod_cast sq') (by exact_mod_cast cap) mean
  have hsq := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr sq.symm)
  push_cast at hsq
  exact hsq

/-- After the initial coprimality check, every possible factorization in
range has a row and a signed index within the stated tables. -/
theorem at2048 {n : ℕ} (size : 2^2047 ≤ n) (unit : n.Coprime (12*modulus)) :
    modulus.totient+height < 2^407 ∧
    ∀ j : ℕ, j.Coprime modulus →
      ∃ a t C : ℤ, 0 < a ∧ a ≤ cutoff ∧
        ∀ p q : ℕ, n=p*q → 0 < p → p ≤ q → q ≤ 2^1024 → p ≡ j [MOD modulus] →
          ∃ i : ℤ, |i| < height ∧ a*p+t*q = C+24*(modulus:ℤ)^2*i := by
  have low : lower ≤ n.sqrt := Nat.le_sqrt.mpr
    (le_trans (by decide +kernel : lower*lower ≤ 2^2047) size)
  have width : (cap:ℤ)-n.sqrt ≤ ↑(cap-lower) := by
    rw [Int.ofNat_sub (by decide +kernel : lower ≤ cap)]
    exact sub_le_sub_left (by exact_mod_cast low) _
  have cost : ((cutoff:ℤ)*↑(cap-lower)+↑slack)^2 <
      4*(cutoff:ℤ)*cap*(24*(modulus:ℤ)^2)*(2*height-1) := by
    rw [Int.ofNat_sub (by decide +kernel : lower ≤ cap)]
    exact price
  exact ⟨sizes.2.1, specialize (K:=cutoff) (E:=slack) (H:=height) (by decide +kernel : 0 < cap) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) unit rfl width (by decide +kernel) cost⟩

end PrimeFactors.TiltedTraceBand
