import PrimeFactors.TracePrimeCertificate

/-! # A mixed-order trace primality certificate

The half-order and odd-prime checks concern powers of the same lifted
unit at each prime divisor. Its whole multiplicative order therefore
divides one of the two neighboring integers. -/
namespace PrimeFactors.MixedTracePrimeCertificate

open Function ChebyshevOrbitShapeRealization TraceFoldedRight
open private PrimeFactors.TracePrimeCertificate.map_iterates from PrimeFactors.TracePrimeCertificate

/-- The two neighboring traces at the binary index j. The low bit
selects the second or first of the neighboring doubled positions. -/
def pair (n x : ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0, _ => (2%n,x%n)
  | b+1, j =>
    let uv := pair n x b (j/2)
    let middle := (uv.1*uv.2+n-x%n)%n
    if j%2=0 then ((uv.1*uv.1+(n-2))%n,middle)
    else (middle,(uv.2*uv.2+(n-2))%n)

/-- A logarithmic number of modular trace recurrences at arbitrary degree. -/
def tracePower (n x j : ℕ) := (pair n x (j.log2+1) j).1

private theorem cast_mod {F : Type*} [Field F] {n : ℕ} (zero : (n:F)=0) (t : ℕ) :
    ((t%n:ℕ):F)=(t:F) := by
  have h := congrArg (fun y : ℕ => (y:F)) (Nat.mod_add_div t n)
  simpa only [Nat.cast_add,Nat.cast_mul,zero,zero_mul,add_zero] using h

private theorem twice {F : Type*} [Field F] (u : Fˣ) : trace 1 u * trace 1 u - 2=trace 1 (u*u) := by
  simp only [trace,Units.val_one,one_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_inv_rev]
  field_simp
  ring

private theorem middle {F : Type*} [Field F] (u z : Fˣ) :
    trace 1 u * trace 1 (u*z) - trace 1 z=trace 1 ((u*u)*z) := by
  simp only [trace,Units.val_one,one_mul,Units.val_mul,Units.val_inv_eq_inv_val,mul_inv_rev]
  field_simp
  ring

private theorem pair_trace {F : Type*} [Field F] {n x : ℕ} (size : 1<n) (zero : (n:F)=0)
    (z : Fˣ) (seed : (x:F)=trace 1 z) (b j : ℕ) (fits : j<2^b) :
    (((pair n x b j).1:F),((pair n x b j).2:F)) = (trace 1 (z^j),trace 1 (z^(j+1))) := by
  induction b generalizing j with
  | zero =>
    obtain rfl : j=0 := by simpa using fits
    simp only [pair,cast_mod zero,seed,pow_zero,pow_one]
    simp [trace]; ring
  | succ b ih =>
    have room : j/2<2^b := by rw [pow_succ] at fits; omega
    obtain ⟨lhs,rhs⟩ := Prod.mk.inj (ih _ room)
    have base := Nat.mod_lt x (by omega : 0<n)
    have cMid : ((((pair n x b (j/2)).1*(pair n x b (j/2)).2+n-x%n)%n:ℕ):F) =
        trace 1 ((z^(j/2)*z^(j/2))*z) := by
      rw [cast_mod zero,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,zero,add_zero,cast_mod zero,seed,
        lhs,rhs,pow_succ,middle]
    have square (u : ℕ) (v : Fˣ) (h : (u:F)=trace 1 v) :
        (((u*u+(n-2))%n:ℕ):F)=trace 1 (v*v) := by
      rw [cast_mod zero,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),zero,Nat.cast_ofNat,h]
      simpa only [zero_sub,sub_eq_add_neg,zero_add] using twice v
    by_cases even : j%2=0
    · rw [pair,if_pos even]
      rw [square _ _ lhs,cMid,←pow_add,←pow_succ,show j/2+j/2=j by omega]
    · rw [pair,if_neg even]
      rw [cMid,square _ _ rhs,←pow_add,←pow_succ,←pow_add]
      rw [show j/2+j/2+1=j by omega,show j/2+1+(j/2+1)=j+1 by omega]

private theorem width (j : ℕ) : j<2^(j.log2+1) := by
  by_cases positive : j=0
  · simp [positive]
  · apply (Nat.log2_lt positive).mp; omega

/-- The order criterion uses the two exclusions on one group element.
Both certified prime powers then belong to the same local neighbor. -/
theorem exact_order {G : Type*} [Group G] {z : G} {r k : ℕ} (rp : r.Prime)
    (full : z^(r*2^(k+1))=1) (half : z^(r*2^k)≠1) (miss : z^(2^(k+1))≠1) :
    orderOf z=r*2^(k+1) := by
  apply orderOf_eq_of_pow_and_pow_div_prime (Nat.mul_pos rp.pos (Nat.two_pow_pos _)) full
  intro p prime divisor
  rcases prime.dvd_mul.mp divisor with left|right
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime rp).mp left
    rwa [Nat.mul_div_cancel_left _ prime.pos]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow right)
    rwa [pow_succ 2,←Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0<2)]

/-- The gcd of this integer with n is the gcd of the doubled trace minus
two with n. Adding two copies of n keeps the arithmetic natural. -/
def difference (n t : ℕ) := t*t+(n-2)+(n-2)

def check (n r k x : ℕ) : Bool :=
  let t := TracePrimeCertificate.residue n k x
  decide (1<n ∧ n%2=1 ∧ n<(r*2^(k+1)-1)^2 ∧ tracePower n t r=n-2 ∧ n.Coprime (difference n t))

/-- At every odd prime divisor the entire product r*2^(k+1) divides
one local neighbor. The two measured traces use a single original seed. -/
theorem local_order_at {l n r k x b : ℕ} [Fact l.Prime] (large : 2<l) (divisor : l∣n) (size : 1<n)
    (rp : r.Prime) (fits : r<2^b) (hit : (pair n (TracePrimeCertificate.residue n k x) b r).1=n-2)
    (cop : n.Coprime (difference n (TracePrimeCertificate.residue n k x))) :
    r*2^(k+1)∣l-1 ∨ r*2^(k+1)∣l+1 := by
  let K := AlgebraicClosure (ZMod l)
  let f := algebraMap (ZMod l) K
  let proj := f.comp (ZMod.castHom divisor (ZMod l))
  letI : Fact (2<l) := ⟨large⟩
  let t := TracePrimeCertificate.residue n k x
  have zero : (n:K)=0 := by
    rw [←map_natCast f,(ZMod.natCast_zmod_eq_zero_iff_dvd ..).mpr divisor,map_zero]
  obtain ⟨z,lift,order⟩ := ChebyshevTailBound.lift_order (x:ZMod l)
  have tr : (x:K)=trace 1 z := by simpa only [map_natCast] using lift
  have tTrace : (t:K)=trace 1 (z^(2^k)) := calc
    (t:K) = proj (t:ZMod n) := (map_natCast proj t).symm
    _ = step^[k] (proj (x:ZMod n)) := by rw [show t=TracePrimeCertificate.residue n k x from rfl,
      TracePrimeCertificate.residue_cast size,PrimeFactors.TracePrimeCertificate.map_iterates]
    _ = _ := by rw [map_natCast,tr,iterate_trace]
  have halfTrace := (Prod.mk.inj (pair_trace size zero (z^(2^k)) tTrace b r fits)).1
  rw [←pow_mul,Nat.mul_comm (2^k) r] at halfTrace
  have minus : trace 1 (z^(r*2^k))=(-2:K) := by
    rw [←halfTrace,show (pair n t b r).1=n-2 from hit,Nat.cast_sub (by omega),zero,Nat.cast_ofNat,zero_sub]
  have negTr : trace (1:(AlgebraicClosure (ZMod l))ˣ) (-1) = -2 := by simp [trace]; ring
  have neg : z^(r*2^k)= -1 := by
    rcases (field_match ..).mp (minus.trans negTr.symm) with eq|other
    · exact eq
    · simpa using eq_inv_of_mul_eq_one_left other
  have notOne : (-1:Kˣ)≠1 := by
    intro same
    have e := congrArg (fun u:Kˣ => (u:K)) same
    exact CharP.neg_one_ne_one K l (by simpa using e)
  have nonzero : ((difference n t:ℕ):K)≠0 := by
    intro bad
    apply ((Fact.out : l.Prime).coprime_iff_not_dvd.mp (cop.coprime_dvd_left divisor))
    apply (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp
    apply f.injective
    simpa only [map_natCast,map_zero] using bad
  have miss : z^(2^(k+1))≠1 := by
    intro pass
    have next := twice (z^(2^k))
    rw [←pow_add,←Nat.mul_two,←pow_succ,pass,←tTrace] at next
    apply nonzero
    simp only [difference,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat,zero] at *
    simp [trace] at next
    linear_combination next
  have full : z^(r*2^(k+1))=1 := by rw [pow_succ 2,←Nat.mul_assoc,pow_mul,neg]; simp
  rwa [exact_order rp full (neg ▸ notOne) miss] at order

theorem local_order {l n r k x : ℕ} [Fact l.Prime] (large : 2<l) (divisor : l∣n) (size : 1<n)
    (rp : r.Prime) (hit : tracePower n (TracePrimeCertificate.residue n k x) r=n-2)
    (cop : n.Coprime (difference n (TracePrimeCertificate.residue n k x))) :
    r*2^(k+1)∣l-1 ∨ r*2^(k+1)∣l+1 := local_order_at large divisor size rp (width r) hit cop

private theorem prime_at {n r k x b : ℕ} (size : 1<n) (odd : n%2=1) (bound : n<(r*2^(k+1)-1)^2)
    (rp : r.Prime) (fits : r<2^b) (hit : (pair n (TracePrimeCertificate.residue n k x) b r).1=n-2)
    (cop : n.Coprime (difference n (TracePrimeCertificate.residue n k x))) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨size,?_⟩
  intro m mm small dvd
  obtain ⟨l,lp,lm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  letI : Fact l.Prime := ⟨lp⟩
  have ln := lm.trans dvd
  have large : 2<l := by
    have := lp.two_le
    by_contra! h
    obtain rfl : l=2 := by omega
    have := Nat.mod_eq_zero_of_dvd ln
    omega
  have low : r*2^(k+1)-1≤l := by
    rcases local_order_at large ln size rp fits hit cop with lower|upper
    · have := Nat.le_of_dvd (show 0<l-1 by omega) lower; omega
    · have := Nat.le_of_dvd (show 0<l+1 by omega) upper; omega
  have sq := Nat.pow_le_pow_left (low.trans (Nat.le_of_dvd (by omega) lm)) 2
  exact (not_le_of_gt bound) (sq.trans (by simpa only [pow_two] using Nat.le_sqrt.mp small))

/-- Verify a mixed-order witness by ordinary modular arithmetic. -/
theorem prime_of_check {n r k x : ℕ} (rp : r.Prime) (ok : check n r k x=true) : n.Prime := by
  obtain ⟨size,odd,bound,hit,cop⟩ := of_decide_eq_true ok
  exact prime_at size odd bound rp (width r) hit cop

/-- One checkable binary digit and its resulting pair of consecutive traces. -/
abbrev Row := Bool × (ℕ×ℕ)

private def previous (n x : ℕ) : List Row → ℕ×ℕ
  | [] => (2%n,x%n)
  | row::_ => row.2

private def advance (n x : ℕ) (uv : ℕ×ℕ) (bit : Bool) : ℕ×ℕ :=
  let middle := (uv.1*uv.2+n-x%n)%n
  if bit then (middle,(uv.2*uv.2+(n-2))%n) else ((uv.1*uv.1+(n-2))%n,middle)

/-- Internally verify least-significant digits first, using the supplied
previous values as numerical checkpoints in each modular equality. -/
private def valid (n x : ℕ) (j : ℕ) : List Row → Bool
  | [] => decide (j=0)
  | row::rest => decide (row.1=decide (j%2≠0) ∧ row.2=advance n x (previous n x rest) row.1) &&
      valid n x (j/2) rest

private theorem represents (n x j : ℕ) (rows : List Row) (ok : valid n x j rows=true) :
    j<2^rows.length ∧ pair n x rows.length j=previous n x rows := by
  induction rows generalizing j with
  | nil => simp_all [valid,pair,previous]
  | cons row rest ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨fits,computed⟩ := ih _ ok.2
    rw [List.length_cons,pow_succ]
    refine ⟨by omega,?_⟩
    rw [pair,computed,previous,ok.1.2,ok.1.1]
    by_cases even : j%2=0 <;> simp [advance,even]

/-- The caller supplies the rows in most-significant-bit first order.
Each modular arithmetic check then starts with already written numerals. -/
def checkLadder (n r k t : ℕ) (rows : List Row) : Bool :=
  let rev := rows.reverse
  decide (1<n ∧ n%2=1 ∧ n<(r*2^(k+1)-1)^2 ∧ valid n t r rev=true ∧
    (previous n t rev).1=n-2 ∧ n.Coprime (difference n t))

theorem prime_of_ladder {n r k x t : ℕ} {rows : List Row} (rp : r.Prime)
    (source : TracePrimeCertificate.residue n k x=t) (ok : checkLadder n r k t rows=true) : n.Prime := by
  obtain ⟨size,odd,bound,correct,hit,cop⟩ := of_decide_eq_true ok
  obtain ⟨fits,calculated⟩ := represents n t r rows.reverse correct
  apply prime_at (x:=x) size odd bound rp fits
  · rw [source,calculated]; exact hit
  · rwa [source]

/-- The same seed at degree five certifies 19 and rejects 57=3·19.
The latter passes the half-order trace equation but its gcd is three. -/
theorem control : check 19 5 1 6=true ∧ check 57 5 1 6=false ∧
    tracePower 57 (TracePrimeCertificate.residue 57 1 6) 5=55 ∧
    Nat.gcd 57 (difference 57 (TracePrimeCertificate.residue 57 1 6))=3 := by
  have log : (5:ℕ).log2=2 := by
    apply le_antisymm
    · have h := (Nat.log2_lt (by decide : 5≠0)).mpr (by decide : 5<2^3); omega
    · exact (Nat.le_log2 (by decide : 5≠0)).mpr (by decide)
  simp only [check,tracePower,log]
  decide +kernel

end PrimeFactors.MixedTracePrimeCertificate
