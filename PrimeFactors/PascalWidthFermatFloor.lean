import PrimeFactors.Fermat
import PrimeFactors.PascalIntervalMinimum

/-! A failed Fermat prefix gives a lower bound on the width of the true
larger-factor interval, even when clipped by the known upper bit width. -/
namespace PrimeFactors.PascalWidthFermatFloor
open PascalFiveClassChooser PascalIntervalMinimum

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- The factor-pair midpoint must lie beyond all the unsuccessful trials. -/
private theorem after_window {N j A b : ℕ} (hit : A^2=N+b^2)
    (miss : fermatWindowMiss N j=true) : ceilSqrt N+j≤A := by
  have start : ceilSqrt N≤A := ceilSqrt_le_iff.mpr (by omega)
  by_contra! short
  let i := A-ceilSqrt N
  have mem : i∈List.range j := List.mem_range.mpr (by dsimp [i]; omega)
  have checked := List.all_eq_true.mp miss i mem
  change decide (((ceilSqrt N+i)^2-N).sqrt^2≠(ceilSqrt N+i)^2-N)=true at checked
  have mid : ceilSqrt N+i=A := by dsimp [i]; omega
  simp [mid,hit,Nat.sqrt_eq'] at checked

private theorem floor_before {N j A b : ℕ} (bp : 0<b) (hit : A^2=N+b^2)
    (miss : fermatWindowMiss N j=true) : N.sqrt+j+1≤A := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · have below : N<A^2 := by have := Nat.pow_pos bp (n:=2); omega
    exact Nat.sqrt_lt'.mpr below
  · have actual := after_window hit miss
    by_cases start : N.sqrt<ceilSqrt N
    · omega
    · have low : (ceilSqrt N)^2≤N := (Nat.pow_le_pow_left (by omega : ceilSqrt N≤N.sqrt) 2).trans
          (Nat.sqrt_le' N)
      have high := ceilSqrt_le_iff.mp (le_refl (ceilSqrt N))
      have square : (ceilSqrt N)^2=N+0^2 := by omega
      have impossible := after_window square miss
      omega

/-- With j missed midpoints, the squared half-gap exceeds the exact displayed
threshold. This uses only the difference-of-squares identity. -/
theorem midpoint_gap {N j A b : ℕ} (bp : 0<b) (hit : A^2=N+b^2)
    (miss : fermatWindowMiss N j=true) :
    N.sqrt+j+1≤A ∧ j*(2*N.sqrt+j+2)<b^2 := by
  have floor := floor_before bp hit miss
  have low := Nat.pow_le_pow_left floor 2
  have high := Nat.lt_succ_sqrt' N
  exact ⟨floor,by nlinarith only [low,high,hit]⟩

/-- The true factor q is at least j+2+floor(sqrt(j(2s+j+2))) integers
above the public floor root s. No primality assumption is needed. -/
theorem after_misses {p q j : ℕ} (op : Odd p) (oq : Odd q) (less : p<q)
    (miss : fermatWindowMiss (p*q) j=true) :
    j*(2*(p*q).sqrt+j+2)<((q-p)/2)^2 ∧
    (p*q).sqrt+j+2+(j*(2*(p*q).sqrt+j+2)).sqrt≤q := by
  let b := (q-p)/2
  let A := (p+q)/2
  obtain ⟨x,hx⟩ := op
  obtain ⟨y,hy⟩ := oq
  have sum : q=A+b := by dsimp [A,b]; omega
  have diff : A=p+b := by dsimp [A,b]; omega
  have positive : 0<b := by dsimp [b]; omega
  have hit : A^2=p*q+b^2 := by rw [sum,diff]; ring
  obtain ⟨floor,gap⟩:=midpoint_gap positive hit miss
  have root := Nat.sqrt_lt'.mpr gap
  exact ⟨gap,by omega⟩

/-- Intersection of the larger-factor ratio interval with its known bit width. -/
def upper (N : ℕ) := min (2*N-1).sqrt (2^1024-1)

private theorem clipped {p q j h : ℕ} (op : Odd p) (oq : Odd q) (less : p<q)
    (balance : q<2*p) (qh : q<2^1024) (size : 2^2047≤p*q)
    (trials : 2^(2*h)≤j) (miss : fermatWindowMiss (p*q) j=true) :
    (p*q).sqrt+2^(512+h)≤q ∧ q≤upper (p*q) := by
  have bound := (after_misses op oq less miss).2
  have floor : 2^1023≤(p*q).sqrt := Nat.le_sqrt'.mpr
    ((by decide +kernel : ((2:ℕ)^1023)^2≤2^2047).trans size)
  have wide : 2^(512+h) ≤ (j*(2*(p*q).sqrt+j+2)).sqrt := by
    apply Nat.le_sqrt'.mpr
    have side : (2^h)^2≤j := by simpa only [←pow_mul,Nat.mul_comm h 2] using trials
    have base : (2^512)^2≤2*(p*q).sqrt := by
      rw [show ((2:ℕ)^512)^2=2*2^1023 by decide +kernel]; omega
    rw [add_comm 512 h,pow_add,mul_pow]
    exact Nat.mul_le_mul side (base.trans (by omega))
  have high := Nat.mul_lt_mul_of_pos_right balance (by omega : 0<q)
  have inside : q≤(2*(p*q)-1).sqrt := by
    apply Nat.le_sqrt'.mpr
    rw [pow_two]
    rw [Nat.mul_assoc] at high
    omega
  exact ⟨by omega,le_min inside (by omega)⟩

/-- Each fourfold increase in the tested prefix gives one additional bit in
the lower bound for the surviving class population. -/
theorem prefix_floors {p q j h : ℕ} (pp : p.Prime) (qp : q.Prime) (less : p<q)
    (pl : 2^1023≤p) (qh : q<2^1024) (size : 2^2047≤p*q)
    (trials : 2^(2*h)≤j) (miss : fermatWindowMiss (p*q) j=true) :
    ((p*q).sqrt+2^(512+h)≤q ∧ q≤upper (p*q)) ∧
    (∀ (i : Fin 5) (accept : ℕ→Prop),
      (∀ z : ℕ, (z : ZMod (prime i))=(q : ZMod (prime i)) → accept z) →
      2^(505+h)≤(candidates (p*q).sqrt (upper (p*q)) accept).card) ∧
    (∀ (accept : ℕ→Prop), (∀ z : ℕ, (z : ZMod M)=(q : ZMod M) → accept z) →
      2^(488+h)≤(candidates (p*q).sqrt (upper (p*q)) accept).card) := by
  have bound : 2^1024=2*(2:ℕ)^1023 := by decide +kernel
  have op := pp.odd_of_ne_two (by omega)
  have oq := qp.odd_of_ne_two (by omega)
  have span := clipped op oq less (by omega) qh size trials miss
  have width : (2^(488+h)+1)*(2*M)≤(2:ℕ)^(512+h) := by
    have base : (2^488+1)*(2*M)≤(2:ℕ)^512 := by decide +kernel
    have scale := Nat.mul_le_mul_right (2^h) base
    have positive : 0<(2:ℕ)^h := pow_pos (by decide) _
    rw [pow_add,pow_add]
    calc
      _ ≤ ((2^488+1)*2^h)*(2*M) := Nat.mul_le_mul_right _ (by rw [Nat.add_mul,one_mul]; omega)
      _ = ((2^488+1)*(2*M))*2^h := by ring
      _ ≤ _ := scale
  have room : (p*q).sqrt+(2^(488+h)+1)*(2*M)≤upper (p*q) :=
    (Nat.add_le_add_left width _).trans
      (span.1.trans span.2)
  have unit : q.Coprime M :=
    qp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<M) (by dsimp [M]; omega))
  let v := crt (ZMod.unitOfCoprime q unit)
  refine ⟨span,?_,?_⟩
  · intro i accept kept
    have result := single_class_span room i (v i) accept
      (fun z hz => kept z (hz.trans (crt_nat unit i)))
    have least : ∀ i : Fin 5, 2^17≤5322240/(prime i-1) := by decide +kernel
    rw [show 505+h=(488+h)+17 by omega,pow_add]
    exact (Nat.mul_le_mul_left _ (least i)).trans result
  · intro accept kept
    apply full_class_span room v accept
    intro z hz
    exact kept z (by simpa [v] using hz)

/-- Following one failed midpoint, the width-trimmed interval contains at
least the displayed population for the actual residue of q. The retained
integers are odd and coprime to the wheel. The predicate may represent
any local reading containing the entire actual one- or five-prime class. -/
theorem full_width {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (less : p<q)
    (pl : 2^1023≤p) (qh : q<2^1024) (size : 2^2047≤p*q)
    (miss : fermatWindowMiss (p*q) 1=true) :
    ((p*q).sqrt+2^512≤q ∧ q≤upper (p*q)) ∧
    (∀ (i : Fin 5) (accept : ℕ→Prop),
      (∀ z : ℕ, (z : ZMod (prime i))=(q : ZMod (prime i)) → accept z) →
      2^505≤(candidates (p*q).sqrt (upper (p*q)) accept).card) ∧
    (∀ (accept : ℕ→Prop), (∀ z : ℕ, (z : ZMod M)=(q : ZMod M) → accept z) →
      2^488≤(candidates (p*q).sqrt (upper (p*q)) accept).card) := by
  simpa only [Nat.mul_zero,pow_zero,add_zero] using
    (prefix_floors (j:=1) (h:=0) pp qp less pl qh size (by decide) miss)

/-- The first two public midpoints for this 16-bit example fail and the third
succeeds. The resulting integer square-root lower bound is 32. -/
theorem sample :
    fermatWindowMiss 43139 2=true ∧ fermatWindowMiss 43139 3=false ∧
    43139=179*241 ∧ (43139).sqrt=207 ∧
    2*(2*207+2+2)=836 ∧ 2+2+Nat.sqrt 836=32 ∧ 241-207=34 := by
  have top : ceilSqrt 43139=208 := by
    have low : ¬ ceilSqrt 43139≤207 := fun h =>
      (by decide : ¬ (43139:ℕ)≤207^2) (ceilSqrt_le_iff.mp h)
    have high : ceilSqrt 43139≤208 := ceilSqrt_le_iff.mpr (by decide)
    omega
  rw [fermatWindowMiss,fermatWindowMiss,top,show List.range 2=[0,1] from rfl,
    show List.range 3=[0,1,2] from rfl]
  norm_num

end PrimeFactors.PascalWidthFermatFloor
