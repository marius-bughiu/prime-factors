import PrimeFactors.SmoothedCharacterWindow
import PrimeFactors.SplitPrimeInterval

/-! Mixed high and low bits of a candidate divisor. The external input is
the normalized Chebotarev estimate and the prime-power remainder at the
two endpoints of the particular interval, for the chosen suffix and signs. -/
namespace PrimeFactors.PrimeSignLanes
open Finset SmoothedCharacterWindow

set_option exponentiation.threshold 4096

/-- Prime survivors of the original 256 tests in the specified odd lane.
The number of low bits is t+1, counting the forced oddness bit. -/
noncomputable def lane (D : Fin 256 → ℕ) (lo hi t a : ℕ) : Finset ℕ := by
  classical
  exact (candidates D lo hi).filter fun r => r.Prime ∧ r % 2^(t+1) = a

/-- The two endpoint estimates are stated after division by the group
order. The explicit Chebotarev theorem and field construction are external. -/
def EndpointBudget (D : Fin 256 → ℕ) (lo hi t a : ℕ) (ψ : ℕ → ℝ) : Prop :=
  let m : ℕ := 2^(256+t)
  let err : ℝ := (116*(256*355+228)+21007)*2^512
  let θ := ∑ p ∈ lane D lo hi t a, Real.log (p : ℝ)
  |ψ (lo-1) - ((lo-1 : ℕ) : ℝ)/m| ≤ err ∧
    |ψ hi - (hi : ℝ)/m| ≤ err ∧
    0 ≤ ψ hi - ψ (lo-1) - θ ∧ ψ hi - ψ (lo-1) - θ ≤ 710*2^512

/-- Numerical specialization of both coefficients in the external estimate. -/
theorem coefficients {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 710) :
    x / (2 * Real.pi) + 2 ≤ 116 ∧ x^2 / (8 * Real.pi) + 2 ≤ 21007 := by
  constructor
  · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_d2,le]
  · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [Real.pi_gt_three,pow_le_pow_left₀ pos le 2]

private theorem room (t : ℕ) :
    2^(256+t)*710*2^526 + 2^(256+t)*(21179780*2^512) < (2:ℕ)^(793+t) := by
  rw [pow_add,pow_add]
  calc
    _ = (2^256*710*2^526 + 2^256*(21179780*2^512))*2^t := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)

/-- Every interval at this width contains at least 2^526 passing primes
even after deleting an arbitrary single position. -/
theorem wrong_primes {D : Fin 256 → ℕ} {lo hi t a : ℕ} {ψ : ℕ → ℝ}
    (low : 2^1023 ≤ lo) (high : hi < 2^1024)
    (wide : 2^(793+t) ≤ hi-lo+1) (analytic : EndpointBudget D lo hi t a ψ)
    (target : ℕ) : 2^526 ≤ ((lane D lo hi t a).erase target).card := by
  have two : (2:ℕ) ≤ 2^(793+t) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ 793+t)
  have ord : lo ≤ hi := by omega
  have pos : 1 ≤ lo := by omega
  have logs (p : ℕ) (hp : p ∈ lane D lo hi t a) :
      708 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 710 := by
    obtain ⟨l,h⟩ := Finset.mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1
    exact SplitPrimeInterval.log_1024 (low.trans l) (h.trans high.le)
  have bounds := SplitPrimeInterval.log_bounds (lane D lo hi t a)
    (fun p hp => (logs p hp).1) (fun p hp => (logs p hp).2)
  obtain ⟨left,right,nonneg,rem⟩ := analytic
  have budget : 2*((116*(256*355+228)+21007)*2^512 : ℝ)+710*2^512 ≤
      21179780*2^512 := by norm_num1
  rw [two_mul] at budget
  have h := (SplitPrimeInterval.weighted_interval (m:=2^(256+t)) (by positivity)
    left right nonneg rem budget bounds.1 bounds.2).2
  have width : ((hi-lo+1 : ℕ) : ℝ) = (hi : ℝ) - ((lo-1 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub ord, Nat.cast_sub pos]
    ring
  rw [←width] at h
  have count : hi-lo+1 ≤ 2^(256+t)*710*(lane D lo hi t a).card +
      2^(256+t)*(21179780*2^512) := by exact_mod_cast h
  have many : 2^526 < (lane D lo hi t a).card := by
    by_contra! hsmall
    exact (not_le_of_gt (room t)) (wide.trans (count.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsmall) _)))
  by_cases present : target ∈ lane D lo hi t a
  · have := card_erase_add_one present
    omega
  · rw [erase_eq_of_not_mem present]
    exact many.le

/-- All the survivors after deleting the smaller prime are spurious.
This step uses no analytic estimate. -/
theorem not_divisors {D : Fin 256 → ℕ} {lo hi t a p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ord : p < q) (cap : hi ≤ (p*q).sqrt) :
    ∀ r ∈ (lane D lo hi t a).erase p, ¬ r ∣ p*q := by
  intro r hr dv
  obtain ⟨ne,mem⟩ := mem_erase.mp hr
  obtain ⟨cand,pr,_⟩ := mem_filter.mp mem
  have top := (mem_Icc.mp (mem_filter.mp cand).1).2.trans cap
  rcases pr.dvd_mul.mp dv with a|b
  · exact ne ((Nat.prime_dvd_prime_iff_eq pr hp).mp a)
  · rw [(Nat.prime_dvd_prime_iff_eq pr hq).mp b] at top
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right ord hq.pos)) (Nat.le_sqrt.mp top)

/-- Uniform local input on all the complete blocks inside the physical window.
The odd residue 2*u+1 selects t bits in addition to the forced parity. -/
def LocalEstimates (D : Fin 256 → ℕ) (lo hi t : ℕ) : Prop :=
  ∀ l h u : ℕ, lo ≤ l → h ≤ hi → h-l+1 = 2^(793+t) → u < 2^t →
    ∃ ψ, EndpointBudget D l h t (2*u+1) ψ

/-- Prefix and suffix pairs that remain possible after primality testing,
all signs, and excluding one arbitrary target. -/
noncomputable def occupied (D : Fin 256 → ℕ) (lo hi target t : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (((candidates D lo hi).filter Nat.Prime).erase target).image
    (fun p => (p / 2^(793+t), p % 2^(t+1)))

/-- Every mixed prefix/suffix split has at least 2^227 occupied cells when
one full aligned 2^1020 block lies in the window. -/
theorem count_cells {D : Fin 256 → ℕ} {lo hi t j : ℕ} (target : ℕ)
    (low : 2^1023 ≤ lo) (high : hi < 2^1024)
    (start : lo ≤ j*2^1020) (finish : (j+1)*2^1020 ≤ hi+1)
    (bits : t ≤ 227) (localEst : LocalEstimates D lo hi t) :
    2^227 ≤ (occupied D lo hi target t).card := by
  classical
  let U := 2^(793+t)
  let V := 2^(227-t)
  have up : 0 < U := by unfold U; positivity
  have prod : V * U = 2^1020 := by
    unfold V U
    rw [←pow_add,show 227-t+(793+t) = 1020 by omega]
  have count : (range V ×ˢ range (2^t)).card = 2^227 := by
    rw [card_product,card_range,card_range]
    unfold V
    rw [←pow_add,Nat.sub_add_cancel bits]
  rw [←count]
  apply Finset.card_le_card_of_injOn (fun z => (j*V+z.1,2*z.2+1))
  · rintro ⟨i,u⟩ h
    obtain ⟨hi',hu⟩ := mem_product.mp h
    have il := mem_range.mp hi'
    have ul := mem_range.mp hu
    let r := j*V+i
    let a := r*U
    let b := (r+1)*U-1
    have l : lo ≤ a := by
      unfold a r
      rw [add_mul,mul_assoc,prod]
      exact start.trans (Nat.le_add_right _ _)
    have h' : (r+1)*U ≤ hi+1 := by
      have diff : r+1 ≤ (j+1)*V := by unfold r; rw [add_mul,one_mul]; omega
      have lt := Nat.mul_le_mul_right U diff
      rw [mul_assoc (j+1),prod] at lt
      exact lt.trans finish
    have h : b ≤ hi := by unfold b; omega
    have w : b-a+1 = 2^(793+t) := by
      change b-a+1=U
      unfold b a
      rw [add_mul,one_mul]
      omega
    obtain ⟨ψ,analytic⟩ := localEst a b u l h w ul
    have many := wrong_primes (low.trans l) (h.trans_lt high) w.ge analytic target
    obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) many)
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨cand,pr,rem⟩ := mem_filter.mp mem
    obtain ⟨win,test⟩ := mem_filter.mp cand
    obtain ⟨le,ge⟩ := mem_Icc.mp win
    have eq : p / U = r := by
      apply le_antisymm
      · apply Nat.lt_succ_iff.mp
        apply (Nat.div_lt_iff_lt_mul up).mpr
        unfold b at ge
        have positive : 0 < (r+1)*U := by positivity
        exact lt_of_le_of_lt ge (Nat.sub_lt positive (by decide))
      · exact (Nat.le_div_iff_mul_le up).mpr le
    exact mem_image.mpr ⟨p,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨l.trans le,ge.trans h⟩,test⟩,pr⟩⟩,Prod.ext eq rem⟩
  rintro ⟨i,u⟩ _ ⟨k,v⟩ _ h
  simp only [Prod.mk.injEq] at h ⊢
  omega

end PrimeFactors.PrimeSignLanes
