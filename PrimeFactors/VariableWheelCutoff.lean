import PrimeFactors.WheelCoreCollision
import PrimeFactors.DivisorFourierBlocks

namespace PrimeFactors.VariableWheelCutoff
open Finset DivisorAliasInterval
open ArithmeticFunction (sigma)
set_option exponentiation.threshold 8192

/-- With x in the target's top fifth and D ≤ 4N, all multipliers h ≤ D/x
are supported on the wheel {2,3}. -/
noncomputable def col (D M x : ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ h ∈ Icc 1 (D/x), w ((h*x)%M)*(sigma 1 h : ℕ)

private theorem gain_strict : StrictMono gain := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [gain,gain,Finset.sum_Icc_succ_top (show 1≤k+1 by omega)]
  have h : 1 ≤ sigma 1 (k+1) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
      (by simp : 1 ∈ (k+1).divisors)
  omega

/-- Equality of every raw bin is equivalent to the two multiplier counts
agreeing. A constant positive weighting detects a strict count difference. -/
theorem same_iff {D M x N : ℕ} (same : Nat.ModEq M x N) :
    (∀ w : ℕ → ℤ, col D M x w = col D M N w) ↔ D/x = D/N := by
  constructor
  · intro every
    have one := every (fun _ => 1)
    simp only [col,one_mul,←Nat.cast_sum] at one
    exact gain_strict.injective (by exact_mod_cast one)
  · intro eq w
    simp only [col,eq]
    apply sum_congr rfl
    intro h _
    rw [show (h*x)%M = (h*N)%M from same.mul_left h]

/-- Exact product-only size of the gap resolved by a cutoff:
a multiplier h separates x from N iff the downward gap reaches that threshold. -/
theorem threshold {x N h D : ℕ} (hp : 0 < h) (hi : x ≤ N) :
    (h*x ≤ D ∧ D < h*N) ↔ (D/h < N ∧ N-D/h ≤ N-x) := by
  have a : h*x ≤ D ↔ x ≤ D/h := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).symm
  have b : h*N ≤ D ↔ N ≤ D/h := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).symm
  omega

/-- An inventory of cutoffs ≤ 4N distinguishes x precisely when at least
one cutoff lies in the half-open interval [h*x,h*N) for h = 1,2,3 or 4. -/
theorem distinguish_iff {D M x N : ℕ} (low : 4*N < 5*x) (hi : x ≤ N)
    (cap : D ≤ 4*N) (same : Nat.ModEq M x N) :
    (∃ w : ℕ → ℤ, col D M x w ≠ col D M N w) ↔
    ∃ h ∈ Icc 1 4, h*x ≤ D ∧ D < h*N := by
  have xp : 0 < x := by omega
  have np : 0 < N := xp.trans_le hi
  have dx : D/x < 5 := (Nat.div_lt_iff_lt_mul xp).mpr (cap.trans_lt low)
  have ord : D/N ≤ D/x := Nat.div_le_div_left hi xp
  rw [←not_forall, same_iff same]
  constructor
  · intro ne
    have ht : D/N+1 ≤ D/x := by omega
    refine ⟨D/N+1,mem_Icc.mpr ⟨Nat.succ_pos _,ht.trans (Nat.le_of_lt_succ dx)⟩,(Nat.le_div_iff_mul_le xp).mp ht,?_⟩
    exact (Nat.div_lt_iff_lt_mul np).mp (by omega)
  · rintro ⟨h,_,a,b⟩
    have h1 := (Nat.le_div_iff_mul_le xp).mpr a
    have h2 := (Nat.div_lt_iff_lt_mul np).mpr b
    omega

/-- The nearest member below N of the public progression c+s*k is computable
from N and its gap is in [1,s]. Every further member is at least as far away. -/
theorem nearest {N c s : ℕ} (lo : c < N) (sp : 0 < s) :
    let x := c+s*((N-1-c)/s)
    x < N ∧ N-x = 1+(N-1-c)%s ∧ N-x ≤ s ∧
      ∀ k, c+s*k < N → c+s*k ≤ x := by
  dsimp only
  have id := Nat.div_add_mod (N-1-c) s
  have rem := Nat.mod_lt (N-1-c) sp
  refine ⟨by omega,by omega,by omega,?_⟩
  intro k hk
  have bound : k ≤ (N-1-c)/s := (Nat.le_div_iff_mul_le sp).mpr
    (by rw [Nat.mul_comm]; omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left s bound) c

/-- Two exact unit-root prefixes differing by one degree recover the desired
coefficient. This identity assumes both high-degree prefix evaluations. -/
theorem adjacent (N : ℕ) (lo : 2 ≤ N) :
    gridPolynomial N 1 1 - gridPolynomial (N-1) 1 1 = (coeff N : ℂ) := by
  simp only [gridPolynomial,one_mul,one_pow,mul_one]
  have endpoint : N-1+1=N := by omega
  have eq := Finset.sum_Icc_succ_top (a:=2) (b:=N-1) (by omega)
    (fun n => (coeff n : ℂ))
  rw [endpoint] at eq
  rw [eq]
  ring

private theorem prefix_numeric :
    let k := 2^2046-1
    2^4091 < k*(k-1)/2 + k * 2 := by decide +kernel

/-- Even one family of ordered pairs (a,2) makes the unit-root prefix large.
A relative error of order 2^-4092 is needed to guarantee an absolute error
below one half by independently approximating a prefix at this scale. -/
theorem prefix_magnitude {N : ℕ} (low : 2^2047 ≤ N) :
    (2:ℝ)^4091 < (gridPolynomial N 1 1).re := by
  let k := 2^2046-1
  let U := (range k).image (fun i => (i+2,2))
  have sub : U ⊆ DivisorFourierSupport.support N := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have ih : i < 2^2046-1 := mem_range.mp hi
    exact DivisorFourierSupport.mem_support.mpr ⟨by simp,by simp,by omega⟩
  have partialSum := sum_le_sum_of_subset_of_nonneg (f:=Prod.fst) sub
    (fun _ _ _ => Nat.zero_le _)
  rw [show U=(range k).image (fun i => (i+2,2)) from rfl,
    sum_image (by intro i _ j _ h; simpa using congrArg Prod.fst h)] at partialSum
  change ∑ i ∈ range k, (i+2) ≤ _ at partialSum
  rw [sum_add_distrib,sum_range_id,sum_const,card_range,nsmul_eq_mul] at partialSum
  have num : 2^4091 < k*(k-1)/2 + k * 2 := prefix_numeric
  have upper := num.trans_le partialSum
  rw [DivisorFourierSupport.grid_support]
  simp only [one_mul,one_pow,mul_one,Complex.re_sum,Complex.natCast_re]
  exact_mod_cast upper

/-- Subtracting adjacent floor quotients in the same row performs exactly a
divisibility test, even when the two prefix evaluations share their work. -/
theorem quotient_jump {N a : ℕ} (pos : 0 < N) :
    N/a ≠ (N-1)/a ↔ a ∣ N := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
  rw [Nat.succ_div]
  by_cases dv : a ∣ k+1 <;> simp [dv]

/-- Among the folded rows for a distinct-prime input, precisely the smaller
prime changes its upper quotient endpoint in the adjacent-prefix difference. -/
theorem changed_row {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (row : a ∈ Icc 2 (p*q).sqrt) :
    (p*q)/a ≠ (p*q-1)/a ↔ a=p := by
  rw [quotient_jump (Nat.mul_pos hp.pos hq.pos)]
  obtain ⟨lo,hi⟩ := mem_Icc.mp row
  have ltq : a<q := hi.trans_lt (Nat.sqrt_lt'.mpr
    (by simpa [pow_two] using Nat.mul_lt_mul_of_pos_right ord hq.pos))
  constructor
  · intro dv
    obtain ⟨b,c,bp,cq,bc⟩ := Nat.dvd_mul.mp dv
    rcases (Nat.dvd_prime hq).mp cq with h|h
    · rw [h,mul_one] at bc
      rcases (Nat.dvd_prime hp).mp bp with h|h <;> omega
    · rw [h] at bc
      have bp' : 0<b := Nat.pos_of_dvd_of_pos bp hp.pos
      have qb : q≤b*q := Nat.le_mul_of_pos_left _ bp'
      omega
  · rintro rfl; exact dvd_mul_right ..

/-- The existing folded prefix evaluator visits at least 2^1023−1 rows
at the larger cutoff, including the smaller prime for distinct-prime input. -/
theorem prefix_rows {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (lo : 2^2046 ≤ p*q) :
    2^1023-1 ≤ (Icc 2 (p*q).sqrt).card ∧ p ∈ Icc 2 (p*q).sqrt := by
  have sq : 2^1023 ≤ (p*q).sqrt := Nat.le_sqrt.mpr
    ((by decide +kernel : 2^1023*2^1023 ≤ 2^2046).trans lo)
  refine ⟨by rw [Nat.card_Icc]; omega,?_⟩
  simpa using (DivisorFourierBlocks.full_grid_visits_factor hp hq ord (by decide : 0<1)).1

end PrimeFactors.VariableWheelCutoff
