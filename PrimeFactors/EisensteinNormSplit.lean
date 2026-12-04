import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! # Two representations by the Eisenstein norm

This classical norm-composition argument splits a common norm using two
supplied representations in the chamber `x ≥ y > 0`. -/

namespace PrimeFactors.EisensteinNormSplit

def norm (x y : ℤ) := x^2+x*y+y^2
def direct (x y u v : ℤ) := u*y-x*v
def conjugate (x y u v : ℤ) := u*y+x*v+y*v

def readouts (N : ℕ) (x y u v : ℤ) : ℕ × ℕ :=
  (N.gcd (direct x y u v).natAbs,N.gcd (conjugate x y u v).natAbs)

/-- Subtracting the two scaled norm equations gives a multiple of the product. -/
theorem determinant_product {N x y u v : ℤ} (first : norm x y=N) (second : norm u v=N) :
    direct x y u v * conjugate x y u v = N*(y^2-v^2) := by
  unfold norm at first second
  unfold direct conjugate
  linear_combination y^2*second-v^2*first

/-- The product of two Eisenstein integers has coordinates `xu-yv` and `uy+xv+yv`. -/
theorem composition (x y u v : ℤ) :
    norm (x*u-y*v) (conjugate x y u v) = norm x y * norm u v := by
  unfold norm conjugate
  ring

def trace (x y : ℤ) := 2*x+y

theorem trace_gap {N x y u v : ℤ} (first : norm x y=N) (second : norm u v=N) :
    3*(v^2-y^2) = (trace x y-trace u v)*(trace x y+trace u v) := by
  unfold trace
  unfold norm at first second
  linear_combination 4*(second-first)

theorem chamber_trace {N x y : ℤ} (positive : 0<y) (ordered : y≤x) (row : norm x y=N) :
    3*N ≤ (trace x y)^2 := by
  unfold trace
  unfold norm at row
  have extra := mul_nonneg (sub_nonneg.mpr ordered) (show 0≤x+2*y by omega)
  nlinarith only [row,extra]

/-- In an increasing scan of second coordinates, the later row must exceed
the fourth-root scale. This follows from the integer gap between the traces. -/
theorem later_coordinate {N x y u v : ℤ} (positive : 0<y) (firstOrder : y≤x)
    (later : y<v) (secondOrder : v≤u) (first : norm x y=N) (second : norm u v=N) :
    4*N < 3*(v^2-y^2)^2 ∧ 4*N < 3*v^4 := by
  have gap := trace_gap first second
  have xt : 0<trace x y := by unfold trace; omega
  have ut : 0<trace u v := by unfold trace; omega
  have increase := mul_self_lt_mul_self positive.le later
  have order : trace u v<trace x y := by
    by_contra! le
    have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le)
      (show 0≤trace x y+trace u v by omega)
    nlinarith only [neg,gap,increase]
  have step := mul_le_mul_of_nonneg_right (show 1≤trace x y-trace u v by omega)
    (show 0≤trace x y+trace u v by omega)
  have lower : 2*trace u v < 3*(v^2-y^2) := by linarith only [order,gap,step]
  have usq := chamber_trace (positive.trans later) secondOrder second
  have lowerSq := mul_self_lt_mul_self (show 0≤2*trace u v by omega) lower
  have firstBound : 4*N < 3*(v^2-y^2)^2 := by nlinarith only [usq,lowerSq]
  have upperSq := mul_self_le_mul_self (show 0≤v^2-y^2 by nlinarith only [increase])
    (show v^2-y^2≤v^2 by nlinarith only [sq_nonneg y])
  exact ⟨firstBound,by nlinarith only [firstBound,upperSq]⟩

/-- A scan that tests every positive second coordinate in order must pass
`2^511` before reaching its second chamber row for a 2048-bit norm. -/
theorem full_width_scan {N x y u v : ℤ} (width : 2^2047≤N) (positive : 0<y)
    (firstOrder : y≤x) (later : y<v) (secondOrder : v≤u)
    (first : norm x y=N) (second : norm u v=N) : 2^511<v := by
  by_contra! small
  have upper := pow_le_pow_left₀ (show 0≤v by omega) small 4
  have lower := (later_coordinate positive firstOrder later secondOrder first second).2
  have scale : 3*((2:ℤ)^511)^4 < 4*2^2047 := by decide +kernel
  linarith only [lower,upper,scale,width]

private theorem direct_ne_zero {N x y u v : ℤ} (yp : 0<y) (yx : y≤x)
    (vp : 0<v) (first : norm x y=N) (second : norm u v=N)
    (different : (x,y)≠(u,v)) : direct x y u v≠0 := by
  intro zero
  have xp : 0<x := by omega
  have npos : 0<N := first ▸ (by unfold norm; positivity)
  have eq := determinant_product first second
  rw [zero,zero_mul,eq_comm,mul_eq_zero] at eq
  have yz : (y-v)*(y+v)=0 := by nlinarith only [eq.resolve_left npos.ne']
  have yv := sub_eq_zero.mp ((mul_eq_zero.mp yz).resolve_right (by omega))
  subst v
  unfold direct at zero
  have xz : (u-x)*y=0 := by linear_combination zero
  have ux := sub_eq_zero.mp ((mul_eq_zero.mp xz).resolve_right yp.ne')
  exact different (by simp [ux])

/-- Both absolute determinant values lie strictly between zero and the norm,
including the boundary where one chamber row has equal coordinates. -/
theorem chamber_bounds {N : ℕ} {x y u v : ℤ} (yp : 0<y) (yx : y≤x)
    (vp : 0<v) (vu : v≤u) (first : norm x y=N) (second : norm u v=N)
    (different : (x,y)≠(u,v)) :
    0<(direct x y u v).natAbs ∧ (direct x y u v).natAbs<N ∧
    0<(conjugate x y u v).natAbs ∧ (conjugate x y u v).natAbs<N := by
  have xp : 0<x := by omega
  have up : 0<u := by omega
  have nz := direct_ne_zero yp yx vp first second different
  have sp : 0<conjugate x y u v := by unfold conjugate; positivity
  have prod := composition x y u v
  rw [first,second] at prod
  unfold norm at first second prod
  have uy_nonneg : 0≤u*y := by positivity
  have xv_nonneg : 0≤x*v := by positivity
  have uy : u*y<N := by
    nlinarith only [first,second,sq_nonneg (u-y),mul_pos xp yp,mul_pos up vp,sq_nonneg x,sq_nonneg v]
  have xv : x*v<N := by
    nlinarith only [first,second,sq_nonneg (x-v),mul_pos xp yp,mul_pos up vp,sq_nonneg y,sq_nonneg u]
  have a_nonneg : 0≤x*u-y*v := sub_nonneg.mpr (mul_le_mul yx vu (by omega) (by omega))
  have a_pos : 0<x*u-y*v := by
    by_contra! h
    have same : x*u=y*v := by omega
    have equalX : x=y := by
      by_contra! ne
      have := mul_lt_mul_of_pos_right (show y<x by omega) vp
      have := mul_le_mul_of_nonneg_left vu xp.le
      omega
    have equalU : u=v := by
      rw [equalX] at same
      exact mul_left_cancel₀ yp.ne' same
    have : direct x y u v=0 := by simp [direct,equalX,equalU,mul_comm]
    exact nz this
  have large : conjugate x y u v<N := by
    by_contra! h
    have sq := mul_self_le_mul_self (show (0:ℤ)≤N by positivity) h
    nlinarith only [prod,sq,mul_pos a_pos sp,sq_nonneg (x*u-y*v)]
  have dlo : -(N:ℤ)<direct x y u v := by unfold direct; omega
  have dhi : direct x y u v<N := by unfold direct; omega
  exact ⟨Int.natAbs_pos.mpr nz,by omega,Int.natAbs_pos.mpr sp.ne',by omega⟩

private theorem nat_divides {N : ℕ} {x y u v : ℤ} (first : norm x y=N) (second : norm u v=N) :
    N ∣ (direct x y u v).natAbs*(conjugate x y u v).natAbs := by
  have divides : (N:ℤ) ∣ direct x y u v * conjugate x y u v :=
    ⟨_,determinant_product first second⟩
  simpa only [Int.natAbs_natCast,Int.natAbs_mul] using (Int.natAbs_dvd_natAbs.mpr divides)

private theorem proper_of_short {N a b : ℕ} (a0 : 0<a) (aN : a<N) (b0 : 0<b) (bN : b<N)
    (divides : N∣a*b) : 1<N.gcd a ∧ N.gcd a<N := by
  refine ⟨?_,(Nat.le_of_dvd a0 (Nat.gcd_dvd_right ..)).trans_lt aN⟩
  by_contra! h
  have pos := Nat.gcd_pos_of_pos_right N a0
  have cop : N.Coprime a := by change N.gcd a=1; omega
  exact Nat.not_dvd_of_pos_of_lt b0 bN (cop.dvd_of_dvd_mul_left divides)

/-- Two different positive chamber rows always split their common norm,
including norms with repeated or more than two prime factors. -/
theorem chamber_split {N : ℕ} {x y u v : ℤ} (yp : 0<y) (yx : y≤x)
    (vp : 0<v) (vu : v≤u) (first : norm x y=N) (second : norm u v=N)
    (different : (x,y)≠(u,v)) :
    1<(readouts N x y u v).1 ∧ (readouts N x y u v).1<N ∧
    1<(readouts N x y u v).2 ∧ (readouts N x y u v).2<N := by
  obtain ⟨a0,aN,b0,bN⟩ := chamber_bounds yp yx vp vu first second different
  have divides := nat_divides first second
  have left := proper_of_short a0 aN b0 bN divides
  exact ⟨left.1,left.2,proper_of_short b0 bN a0 aN (Nat.mul_comm .. ▸ divides)⟩

private theorem divisor_choice {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dvd : d∣p*q) (lo : 1<d) (hi : d<p*q) : d=p ∨ d=q := by
  by_cases divides : p∣d
  · obtain ⟨k,rfl⟩ := divides
    rcases hq.eq_one_or_self_of_dvd k (Nat.dvd_of_mul_dvd_mul_left hp.pos dvd) with rfl | rfl
    · simp
    · omega
  · have cop := (hp.coprime_iff_not_dvd.mpr divides).symm
    rcases hq.eq_one_or_self_of_dvd d (cop.dvd_mul_left.mp dvd) with rfl | rfl <;> omega

/-- At a squarefree semiprime the two readouts give its complementary primes. -/
theorem semiprime_split {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (apart : p≠q)
    {x y u v : ℤ} (yp : 0<y) (yx : y≤x) (vp : 0<v) (vu : v≤u)
    (first : norm x y=(p*q:ℕ)) (second : norm u v=(p*q:ℕ)) (different : (x,y)≠(u,v)) :
    readouts (p*q) x y u v=(p,q) ∨ readouts (p*q) x y u v=(q,p) := by
  obtain ⟨a0,aN,b0,bN⟩ := chamber_split yp yx vp vu first second different
  unfold readouts at *
  dsimp only at a0 aN b0 bN
  have occurs (r : ℕ) (prime : r.Prime) (divides : r ∣ p*q) :
      r ∣ (p*q).gcd (direct x y u v).natAbs ∨ r ∣ (p*q).gcd (conjugate x y u v).natAbs :=
    (prime.dvd_mul.mp (divides.trans (nat_divides first second))).imp
      (Nat.dvd_gcd divides) (Nat.dvd_gcd divides)
  have pOccurs := occurs p hp (dvd_mul_right ..)
  have qOccurs := occurs q hq (dvd_mul_left ..)
  have pnq : ¬p∣q := (hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hq).mpr apart))
  have qnp : ¬q∣p := (hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr apart.symm))
  rcases divisor_choice hp hq (Nat.gcd_dvd_left ..) a0 aN with a|a <;>
    rcases divisor_choice hp hq (Nat.gcd_dvd_left ..) b0 bN with b|b <;> simp_all

/-- Swapping the second row exchanges the prime readouts. Swapping the first
row to manufacture the second gives the whole input at one readout. -/
theorem control : norm 47 1=2257 ∧ norm 43 8=2257 ∧ norm 1 47=2257 ∧
    readouts 2257 47 1 43 8=(37,61) ∧ readouts 2257 47 1 8 43=(61,37) ∧
    readouts 2257 47 1 1 47=(1,2257) := by
  decide +kernel

/-- A boundary row is allowed. At this nonsquarefree norm both proper gcds coincide. -/
theorem boundary_control : norm 7 7=147 ∧ norm 11 2=147 ∧
    readouts 147 7 7 11 2=(21,21) ∧ readouts 147 11 2 7 7=(21,21) := by
  decide +kernel

end PrimeFactors.EisensteinNormSplit
