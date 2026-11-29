import PrimeFactors.DivisorPrimeGridLimit
import PrimeFactors.PrimeBinRichComposite
import PrimeFactors.WheelCoreCollision

/-! A finite list of public periods can be replaced by their common multiple.
One small prime outside that multiple supplies a progression of composite
residual cores with exactly the target column on every selected grid. -/
namespace PrimeFactors.SimultaneousWheelCoreCollision
open Finset WheelCoreCollision
set_option exponentiation.threshold 8192

/-- Each successive CRT block of length `a*L` supplies a distinct composite.
The strict upper bound makes the target itself impossible even when `a ∣ N`. -/
theorem progression {N L a K : ℕ} (lp : 0 < L) (prime : a.Prime) (unit : L.Coprime a)
    (lower : a ≤ 4*N/5) (room : 4*N/5 + K*(a*L) < N) :
    ∃ f : Fin K → ℕ, Function.Injective f ∧ ∀ i,
      4*N < 5*f i ∧ f i < N ∧ 1 < f i ∧ ¬(f i).Prime ∧ Nat.ModEq L (f i) N := by
  let B := 4*N/5
  let step := a*L
  have sp : 0 < step := Nat.mul_pos prime.pos lp
  have room' : B+K*step < N := room
  obtain ⟨x,lo,hi,res,div⟩ := DivisorPrimeGridLimit.in_block lp
    (show B < N by omega) prime unit
  change x ≤ B+step at hi
  let f (i : Fin K) := x+i.val*step
  refine ⟨f, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right sp (Nat.add_left_cancel h))
  · intro i
    have next := Nat.mul_le_mul_right step (show i.val+1 ≤ K from i.isLt)
    rw [Nat.add_mul, one_mul] at next
    have above : B < f i := lo.trans_le (Nat.le_add_right x _)
    have below : f i < N := by dsimp [f]; omega
    have proper := lt_of_le_of_lt lower above
    have ad : a ∣ f i := dvd_add div
      (dvd_mul_of_dvd_right (dvd_mul_right a L) i.val)
    have ld : L ∣ i.val*step := dvd_mul_of_dvd_right (dvd_mul_left L a) i.val
    have same := (Nat.modEq_zero_iff_dvd.mpr ld).add_left x
    change 4*N/5 < f i at above
    exact ⟨by omega, below, prime.one_lt.trans proper,
      fun p => proper.ne' ((p.dvd_iff_eq prime.ne_one).mp ad),
      same.trans (by simpa using res)⟩

/-- On every 2,048-bit input coprime to six, all fifty chosen grids share
at least 2^31 distinct composite residual columns with the target. Each grid
may use its own arbitrary bin weights. No assumption about hidden factors or
how the positive periods were chosen is required. -/
theorem fifty_periods {R : Type*} [Semiring R] {N : ℕ} (periods : Finset ℕ)
    (bits : 2^2047 ≤ N) (cop : N.Coprime 6) (count : periods.card ≤ 50)
    (sizes : ∀ m ∈ periods, 0 < m ∧ m ≤ 2^40) :
    ∃ f : Fin (2^31) → ℕ, Function.Injective f ∧ ∀ i,
      4*N < 5*f i ∧ f i < N ∧ 1 < f i ∧ ¬(f i).Prime ∧ (f i).Coprime 6 ∧
      ∀ m ∈ periods, Nat.ModEq m (f i) N ∧
        ∀ w : ℕ → R, column N m (f i) w = column N m N w := by
  let L := (insert 6 periods).lcm id
  have pp : 0 < periods.prod id := prod_pos (fun m hm => (sizes m hm).1)
  have large : L ∣ 6*periods.prod id := by
    apply Finset.lcm_dvd
    intro m hm
    rcases mem_insert.mp hm with rfl | h
    · exact dvd_mul_right ..
    · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id h) _
  have lp : 0 < L := Nat.pos_of_dvd_of_pos large (by positivity)
  have prod_cap : periods.prod id ≤ (2^40)^periods.card :=
    prod_le_pow_card _ _ _ (fun m hm => (sizes m hm).2)
  have cap : L ≤ 6*2^2000 := calc
    L ≤ 6*periods.prod id := Nat.le_of_dvd (by positivity) large
    _ ≤ 6*((2^40)^50) := Nat.mul_le_mul_left 6
      (prod_cap.trans (Nat.pow_le_pow_right (by decide) count))
    _ = _ := by decide +kernel
  obtain ⟨S,card,good,_,_⟩ := PrimeBinRichComposite.select (B := 1481) lp 1 (by
    intro j hj
    have h : j = 0 := by omega
    rw [h, pow_zero, mul_one]
    exact (Nat.mul_le_mul_left 6 cap).trans_lt
      ((by decide +kernel : 6*(6*2^2000) < 2^2048).trans Primorial1481.bound))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,acap,prime,nd⟩ := good a ha
  have size : 5*(2^31*(a*L)) < N := calc
    _ ≤ 5*(2^31*(1481*(6*2^2000))) := by gcongr
    _ < 2^2047 := by decide +kernel
    _ ≤ _ := bits
  have lower : a ≤ 4*N/5 := by
    have small : 5*1481 ≤ (2:ℕ)^2047 := by decide +kernel
    omega
  obtain ⟨f,inj,geom⟩ := progression lp prime (prime.coprime_iff_not_dvd.mpr nd).symm
    lower (show 4*N/5+2^31*(a*L) < N by omega)
  refine ⟨f,inj,?_⟩
  intro i
  obtain ⟨lo,hi,nontrivial,composite,same⟩ := geom i
  have six : 6 ∣ L := dvd_lcm (f := id) (mem_insert_self ..)
  have wheel : (f i).Coprime 6 := (same.of_dvd six).gcd_eq.trans cop
  refine ⟨lo,hi,nontrivial,composite,wheel,?_⟩
  intro m hm
  have d : m ∣ L := dvd_lcm (f := id) (mem_insert_of_mem hm)
  exact ⟨same.of_dvd d, equal_columns lo hi.le (same.of_dvd d)⟩

end PrimeFactors.SimultaneousWheelCoreCollision
