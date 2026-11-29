import PrimeFactors.GroupedDivisorPrefix

/-! Exact quotient runs immediately below the square root, using unit slope.
A single quadratic threshold locates the possible change throughout a fourth-root-sized band. -/

namespace PrimeFactors.ReciprocalTerminalRows

/-- Offset of the true row quotient from the line H+j at x=H-j. -/
def offset (H r j : ℕ) := (r+j^2)/(H-j)

theorem quotient {H r j : ℕ} (valid : j<H) :
    (H^2+r)/(H-j) = H+j+offset H r j := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le valid.le
  have xp : 0<x := by omega
  have diff : H-j=x := by omega
  have id : H^2+r = (r+j^2)+x*(H+j) := by rw [hx]; ring
  rw [id,offset,diff,Nat.add_mul_div_left _ _ xp,Nat.add_comm]

/-- The offset can only increase as the row moves away from the square root. -/
theorem monotone {H r a b : ℕ} (ab : a≤b) (cap : b<H) :
    offset H r a ≤ offset H r b := by
  apply (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_left ab 2) r)).trans
  exact Nat.div_le_div_left (Nat.sub_le_sub_left ab H) (by omega)

/-- The comparison with k uses only the row offset and the square remainder. -/
theorem threshold {H r j : ℕ} (valid : j<H) (k : ℕ) :
    offset H r j < k ↔ j^2+k*j+r < k*H := by
  rw [offset,Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt valid)]
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le valid.le
  have diff : H-j=x := by omega
  rw [diff,hx,Nat.mul_add]
  omega

/-- When the public curvature allowance holds, every offset is 0, 1 or 2. -/
theorem three {H r j : ℕ} (remain : r≤2*H) (allow : j^2+3*j<H) :
    offset H r j ≤ 2 := by
  have fit : j<H := by omega
  have t := (threshold fit 3).mpr (show j^2+3*j+r<3*H by omega)
  omega

/-- Inverting one strict threshold needs one integer square root. The first
comparison covers the case where there is no admissible offset at all. -/
theorem inverse_threshold {H r j : ℕ} (valid : j<H) (k : ℕ) :
    offset H r j < k ↔ r < k*H ∧ 2*j+k ≤ (k^2+4*(k*H-r-1)).sqrt := by
  rw [threshold valid,Nat.le_sqrt']
  by_cases room : r<k*H
  · have h : k*H-r-1+(r+1)=k*H := by omega
    constructor
    · intro m
      refine ⟨room,?_⟩
      nlinarith only [h,m]
    · rintro ⟨_,m⟩
      nlinarith only [h,m]
  · simp only [room,false_and,iff_false]
    omega

/-- On this band the offset changes by at most one from its initial value. -/
theorem two {H r j : ℕ} (remain : r≤2*H) (allow : j^2+3*j<H) :
    r/H ≤ offset H r j ∧ offset H r j ≤ r/H+1 := by
  have fit : j<H := by omega
  have hp : 0<H := Nat.zero_lt_of_lt fit
  have low := monotone (r:=r) (Nat.zero_le j) fit
  refine ⟨by simpa [offset] using low,?_⟩
  by_cases b : r/H ≤ 1
  · have limit : r < (r/H+1)*H := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    have factor := Nat.mul_le_mul_right j (show r/H+2≤3 by omega)
    have inside : j^2+(r/H+2)*j+r < (r/H+2)*H := by
      simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul] at limit factor ⊢
      omega
    have ans := (threshold fit (r/H+2)).mpr inside
    omega
  · exact (three remain allow).trans (by omega)

/-- Number of offsets in [0,J) below the chosen threshold. -/
def before (H r J k : ℕ) :=
  let s := (k^2+4*(k*H-r-1)).sqrt
  if r<k*H ∧ k≤s then min J ((s-k)/2+1) else 0

theorem before_le (H r J k : ℕ) : before H r J k ≤ J := by
  unfold before; dsimp only; split
  · exact min_le_left ..
  · omega

theorem crossing {H r j J : ℕ} (inband : j<J) (fit : j<H) (k : ℕ) :
    offset H r j < k ↔ j<before H r J k := by
  rw [inverse_threshold fit]
  unfold before; dsimp only
  split
  · rename_i ok
    have h (s : ℕ) (ks : k≤s) : (2*j+k≤s) ↔ j<(s-k)/2+1 := by omega
    rw [h _ ok.2,lt_min_iff]
    exact ⟨fun h => ⟨inband,h.2⟩,fun h => ⟨ok.1,h.2⟩⟩
  · omega

open Finset ReciprocalFloorMoments

/-- The entire terminal mass uses two polynomial sums and one threshold.
Both row orientations are counted, so the returned mass is doubled. -/
def terminalMass (H r J : ℕ) : ℤ :=
  let b : ℤ := r/H
  let m := before H r J (r/H+1)
  J*(2*(H:ℤ)+4*H*b+b^2+b)+8*H*linearSum J-4*squareSum J+
    ((J-m:ℕ):ℤ)*(4*H+2*b+2)

private theorem expanded (H j b : ℤ) :
    twiceRow (H-j) (H+j+b) = 2*H+4*H*b+b^2+b+8*H*j-4*j^2 := by
  unfold twiceRow; ring

private theorem indicator (J m : ℕ) (c : ℤ) :
    (∑ j ∈ range J, if j<m then 0 else c) = ((J-m : ℕ):ℤ)*c := by
  have rangeEq : (range J).filter (fun j => ¬j<m) = Ico m J := by
    ext j; simp; omega
  simp_rw [show ∀ j : ℕ, (if j<m then 0 else c)=(if ¬j<m then c else 0) by intro j; split <;> simp_all]
  rw [←sum_filter,rangeEq,sum_const,Nat.card_Ico,nsmul_eq_mul]

/-- A single threshold determines how many rows get the higher correction.
The equality includes all endpoint and remainder cases. -/
theorem mass {H r J : ℕ} (remain : r≤2*H) (allow : ∀ j<J, j^2+3*j<H) :
    (∑ j ∈ range J, twiceRow ((H:ℤ)-j) (((H^2+r)/(H-j) : ℕ):ℤ)) = terminalMass H r J := by
  let b := r/H
  let m := before H r J (b+1)
  let c : ℤ := 4*H+2*b+2
  let C : ℤ := 2*H+4*H*b+(b:ℤ)^2+b
  have each (j : ℕ) (hj : j∈range J) : twiceRow ((H:ℤ)-j) (((H^2+r)/(H-j) : ℕ):ℤ) =
      C+8*(H:ℤ)*j-4*(j:ℤ)^2+(if j<m then 0 else c) := by
    have bound := allow j (mem_range.mp hj)
    have fit : j<H := by omega
    have limits := two remain bound
    have hit := crossing (H:=H) (r:=r) (mem_range.mp hj) fit (b+1)
    change offset H r j<b+1 ↔ j<m at hit
    change b≤_ ∧ _≤b+1 at limits
    rw [quotient fit]
    push_cast
    rw [expanded]
    by_cases low : j<m
    · have same : offset H r j=b := by omega
      rw [if_pos low,same]; dsimp [C]; ring
    · have extra : offset H r j=b+1 := by omega
      rw [if_neg low,extra]; push_cast; dsimp [C,c]; ring
  rw [sum_congr rfl each]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [indicator]
  rw [linear_eq,square_eq]
  rfl

set_option exponentiation.threshold 8192 in
/-- All 2^511 rows ending at floor(sqrt D) on every 2048-bit input lie on
three parallel lines. The thresholds locate the pieces without visiting the rows. -/
theorem full_size {D j : ℕ} (size : 2^2047≤D) (band : j<2^511) :
    let H := D.sqrt
    let r := D-H^2
    j<H ∧ D/(H-j)=H+j+offset H r j ∧ offset H r j≤2 := by
  let H := D.sqrt
  let r := D-H^2
  have hsq : H^2≤D := Nat.sqrt_le' D
  have high : D<(H+1)^2 := Nat.lt_succ_sqrt' D
  have eq : H^2+r=D := Nat.add_sub_of_le hsq
  have small : r≤2*H := by nlinarith only [eq,high]
  have hl : 2^1023 ≤ H := Nat.le_sqrt'.mpr
    ((by decide +kernel : ((2^1023)^2 : ℕ) ≤ 2^2047).trans size)
  have c := Nat.add_le_add (Nat.pow_le_pow_left band.le 2) (Nat.mul_le_mul_left 3 band.le)
  have enough : j^2+3*j < H := c.trans_lt ((by decide +kernel :
    ((2^511)^2 + 3*(2^511) : ℕ) < 2^1023).trans_le hl)
  have jh : j<H := by omega
  refine ⟨jh,?_,three small enough⟩
  change D/(H-j)=H+j+offset H r j
  conv_lhs => rw [←eq]
  exact quotient jh

set_option exponentiation.threshold 8192 in
/-- The actual last 2^511 doubled row weights at every 2048-bit cutoff,
from the public square root, its remainder and one threshold square root. -/
theorem full_size_mass {D : ℕ} (size : 2^2047≤D) :
    let H := D.sqrt
    (∑ j ∈ range (2^511), twiceRow (((H-j:ℕ):ℤ)) ((D/(H-j):ℕ):ℤ)) =
      terminalMass H (D-H^2) (2^511) := by
  let H := D.sqrt
  let r := D-H^2
  have sq : H^2≤D := Nat.sqrt_le' D
  have eq : H^2+r=D := Nat.add_sub_of_le sq
  have high : D<(H+1)^2 := Nat.lt_succ_sqrt' D
  have small : r≤2*H := by nlinarith only [eq,high]
  have hl : 2^1023 ≤ H := Nat.le_sqrt'.mpr
    ((by decide +kernel : ((2^1023)^2 : ℕ) ≤ 2^2047).trans size)
  have allow (j : ℕ) (band : j<2^511) : j^2+3*j<H :=
    (Nat.add_le_add (Nat.pow_le_pow_left band.le 2) (Nat.mul_le_mul_left 3 band.le)).trans_lt
      ((by decide +kernel : ((2^511)^2 + 3*(2^511) : ℕ) < 2^1023).trans_le hl)
  change _=terminalMass H r (2^511)
  rw [←mass small allow]
  apply sum_congr rfl
  intro j hj
  have h := allow j (mem_range.mp hj)
  have fit : j≤H := by omega
  rw [eq,Nat.cast_sub fit]

/-- At D=10,070 the endpoint equality occurs at j=5. The five low rows
and three high rows contribute 12,323 units of ordinary divisor mass. -/
theorem small_control : before 100 70 8 1=5 ∧ terminalMass 100 70 8=24646 := by
  decide +kernel

set_option exponentiation.threshold 8192 in
/-- A synthetic 2048-bit cutoff where the lower level lasts exactly half
the band. No prime factorization is used to choose this cutoff. -/
theorem half_band_example :
    let H := 3*2^1022
    let t := 2^510
    let r := H-t*(t+1)
    let D := H^2+r
    2^2047 ≤ D ∧ D < 2^2048 ∧ D.sqrt=H ∧ r/H=0 ∧ before H r (2^511) 1=t := by
  dsimp only
  constructor
  · decide +kernel
  constructor
  · decide +kernel
  constructor
  · symm; apply Nat.eq_sqrt'.mpr; decide +kernel
  constructor
  · decide +kernel
  · unfold before
    dsimp only
    have rt : Nat.sqrt (1^2+4*(1*(3*2^1022)-(3*2^1022-2^510*(2^510+1))-1))=2*2^510 := by
      symm; apply Nat.eq_sqrt'.mpr; decide +kernel
    rw [rt]
    decide +kernel


end PrimeFactors.ReciprocalTerminalRows
