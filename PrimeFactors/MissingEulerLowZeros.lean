import PrimeFactors.DivisorSignal
import PrimeFactors.Certificate

/-! How long the positive boundary zeros alternate in a balanced semiprime.
The existing DivisorSignal module identifies the two Euler progressions. -/
namespace PrimeFactors.MissingEulerLowZeros

/-- Ordinate number k in the missing Euler factor for x. Zero is indexed by 0. -/
noncomputable def ordinate (x k : ℕ) : ℝ := k * eulerHeight x

/-- Count each factor's positive ordinates through t, including a zero at t. -/
noncomputable def count (p q : ℕ) (t : ℝ) : ℕ := ⌊t/eulerHeight p⌋₊ + ⌊t/eulerHeight q⌋₊

private theorem height_pos {x : ℕ} (h : 1 < x) : 0 < eulerHeight x :=
  div_pos (by positivity) (Real.log_pos (by exact_mod_cast h))

/-- Sorting two positive progressions amounts to an exact integer power comparison. -/
theorem order_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (i j : ℕ) :
    ordinate p i < ordinate q j ↔ q^i < p^j := by
  have P : 1 < (p:ℝ) := by exact_mod_cast hp
  have Q : 1 < (q:ℝ) := by exact_mod_cast hq
  have c : 0 < 2 * Real.pi := by positivity
  unfold ordinate eulerHeight
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ (Real.log_pos P) (Real.log_pos Q),
    mul_right_comm (i:ℝ), mul_right_comm (j:ℝ), mul_lt_mul_right c,
    ← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (pow_pos (by linarith) _) (pow_pos (by linarith) _)]
  exact_mod_cast Iff.rfl

/-- Distinct primes have disjoint positive zero progressions. -/
theorem no_ties {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q) (pos : 0 < i) :
    ordinate p i ≠ ordinate q j := by
  intro eq
  have fwd := order_iff hp.one_lt hq.one_lt i j
  have rev := order_iff hq.one_lt hp.one_lt j i
  have powers : q^i = p^j := le_antisymm
    (le_of_not_gt fun h => (rev.mpr h).ne eq.symm) (le_of_not_gt fun h => (fwd.mpr h).ne eq)
  have dvd : q ∣ p^j := powers ▸ dvd_pow_self q pos.ne'
  exact distinct ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow dvd)).symm

/-- The first comparison across consecutive pairs uses a cutoff involving
only the public product and a proposed larger factor. -/
theorem crossing {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (k : ℕ) :
    ordinate p k < ordinate q (k+1) ↔ q^(2*k+1) < (p*q)^(k+1) := by
  rw [order_iff hp hq, mul_pow, show 2*k+1=k+(k+1) by omega, pow_add q k (k+1)]
  exact (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < q) (k+1))).symm

private theorem own_lt {x : ℕ} (hx : 1 < x) (k : ℕ) : ordinate x k < ordinate x (k+1) :=
  (order_iff hx hx ..).mpr (Nat.pow_lt_pow_right hx (Nat.lt_succ_self _))

/-- Balance keeps kth ordinates interlaced until at least 2^k exceeds p. -/
theorem before_next {p q : ℕ} (hp : 1 < p) (lt : p < q) (band : q < 2*p)
    {k : ℕ} (wide : 2^k ≤ p) : ordinate p k < ordinate q (k+1) := by
  rw [order_iff hp (hp.trans lt)]
  by_cases zero : k = 0
  · simpa only [zero, pow_zero, zero_add, pow_one] using hp
  · calc
      q^k < (2*p)^k := Nat.pow_lt_pow_left band zero
      _ = 2^k*p^k := mul_pow ..
      _ ≤ p*p^k := Nat.mul_le_mul_right _ wide
      _ = p^(k+1) := by rw [pow_succ, Nat.mul_comm]

/-- There are k positive multiples of the period through t in this cell. -/
private theorem floor_in_cell {x k : ℕ} (hx : 1 < x) {t : ℝ}
    (left : ordinate x k ≤ t) (right : t < ordinate x (k+1)) :
    ⌊t/eulerHeight x⌋₊ = k := by
  have h := height_pos hx
  have low := (le_div_iff₀ h).mpr left
  exact (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans low)).mpr
    ⟨low, (div_lt_iff₀ h).mpr (by simpa only [ordinate, Nat.cast_add, Nat.cast_one] using right)⟩

private theorem q_first {p q : ℕ} (hp : 1 < p) (lt : p < q) (k : ℕ) :
    ordinate q (k+1) < ordinate p (k+1) :=
  (order_iff (hp.trans lt) hp ..).mpr (Nat.pow_lt_pow_left lt (Nat.succ_ne_zero k))

/-- The next larger-prime ordinate has rank 2k+1 as long as pair k is in order. -/
theorem odd_rank {p q : ℕ} (hp : 1 < p) (lt : p < q) (k : ℕ)
    (ordered : ordinate p k < ordinate q (k+1)) :
    count p q (ordinate q (k+1)) = 2*k+1 := by
  rw [count, floor_in_cell hp ordered.le (q_first hp lt k),
    floor_in_cell (hp.trans lt) (le_refl _) (own_lt (hp.trans lt) (k+1))]
  omega

/-- The following smaller-prime ordinate has even rank while it precedes the
next larger-prime ordinate. -/
theorem even_rank {p q : ℕ} (hp : 1 < p) (lt : p < q) (k : ℕ)
    (ordered : ordinate p (k+1) < ordinate q (k+2)) :
    count p q (ordinate p (k+1)) = 2*(k+1) := by
  rw [count, floor_in_cell hp (le_refl _) (own_lt hp (k+1)),
    floor_in_cell (hp.trans lt) (q_first hp lt k).le ordered]
  omega

/-- At b+1 bits, the first 2b+1 labels are already fixed by the public width.
The incomplete final pair contributes its larger-prime member. -/
theorem same_width {p q b : ℕ} (hp : 1 < p) (lt : p < q) (low : 2^b ≤ p) (hi : q < 2^(b+1)) :
    (∀ k ≤ b, count p q (ordinate q (k+1)) = 2*k+1) ∧
    (∀ k < b, count p q (ordinate p (k+1)) = 2*(k+1)) := by
  have band : q < 2*p := by
    have h := Nat.mul_le_mul_left 2 low
    rw [pow_succ, Nat.mul_comm] at hi
    omega
  have valid (k : ℕ) (h : k ≤ b) := before_next hp lt band ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans low)
  exact ⟨fun k hk => odd_rank hp lt k (valid _ hk), fun k hk => even_rank hp lt k (valid _ hk)⟩

/-- At an arbitrary public time, only one carry bit of the count can depend on
the unknown split of the public product. -/
theorem count_bit {p q : ℕ} (hp : 1 < p) (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) :
    (count p q t : ℤ) = ⌊t/eulerHeight (p*q : ℕ)⌋ ∨
    (count p q t : ℤ) = ⌊t/eulerHeight (p*q : ℕ)⌋ - 1 := by
  have P : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have Q : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have total : t/eulerHeight p + t/eulerHeight q = t/eulerHeight (p*q : ℕ) := by
    simp only [eulerHeight, Nat.cast_mul, Real.log_mul P.ne' Q.ne', div_div_eq_mul_div]
    ring
  rw [count, Nat.cast_add, Int.natCast_floor_eq_floor (div_nonneg ht (height_pos hp).le),
    Int.natCast_floor_eq_floor (div_nonneg ht (height_pos hq).le)]
  have lo := Int.le_floor_add_floor (t/eulerHeight p) (t/eulerHeight q)
  have hi := Int.le_floor_add (t/eulerHeight p) (t/eulerHeight q)
  rw [total] at lo hi
  omega

/-- At the public test time for x above the smaller factor and with q < x²,
the entire count is exactly the threshold comparison x ≤ q. Any integer x
strictly above sqrt(p*q) has both properties when p < q. -/
theorem threshold {p q x : ℕ} (hp : 1 < p) (hq : 1 < q) (small : p < x) (large : q < x^2) :
    count p q (ordinate x 1) = if x ≤ q then 1 else 0 := by
  have hx := hp.trans small
  have pos : 0 ≤ ordinate x 1 := by simpa [ordinate] using (height_pos hx).le
  have beforeP : ordinate x 1 < ordinate p 1 := (order_iff hx hp ..).mpr (by simpa using small)
  have clear := floor_in_cell hp (k:=0) (by simpa [ordinate] using pos) beforeP
  rw [count, clear, zero_add]
  split_ifs with hit
  · apply floor_in_cell hq
    · apply le_of_not_gt
      intro wrong
      have := (order_iff hx hq ..).mp wrong
      simpa using (not_lt_of_ge hit (by simpa using this))
    · exact (order_iff hx hq ..).mpr (by simpa using large)
  · apply floor_in_cell hq (by simpa [ordinate] using pos)
    exact (order_iff hx hq ..).mpr (by simpa using (lt_of_not_ge hit))

/-- In the single-ordinate observation model, the error intervals for two
candidate factors overlap exactly at half their kth-harmonic separation. -/
theorem timing_overlap (k : ℕ) (x y ε : ℝ) :
    (∃ t : ℝ, |t-k*eulerHeight x| ≤ ε ∧ |t-k*eulerHeight y| ≤ ε) ↔
    (k:ℝ)*|eulerHeight x - eulerHeight y| ≤ 2*ε := by
  have diff : |k*eulerHeight x - k*eulerHeight y| = (k:ℝ)*|eulerHeight x-eulerHeight y| := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  rw [← diff]
  constructor
  · rintro ⟨t, h₁, h₂⟩
    obtain ⟨lo₁, hi₁⟩ := abs_le.mp h₁
    obtain ⟨lo₂, hi₂⟩ := abs_le.mp h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    obtain ⟨lo, hi⟩ := abs_le.mp h
    exact ⟨(k*eulerHeight x+k*eulerHeight y)/2,
      abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The exact adversarial error radius at any two real candidates, in
logarithms of the candidates themselves. -/
theorem timing_radius {x y : ℝ} (hx : 1 < x) (hi : x < y) (k : ℕ) (ε : ℝ) :
    (∃ t : ℝ, |t-k*eulerHeight x| ≤ ε ∧ |t-k*eulerHeight y| ≤ ε) ↔
    Real.pi*k*Real.log (y/x) / (Real.log x*Real.log y) ≤ ε := by
  have lx := Real.log_pos hx
  have ly := Real.log_pos (hx.trans hi)
  have delta : 0 ≤ eulerHeight x-eulerHeight y :=
    sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) lx
      (Real.log_le_log (by linarith) hi.le))
  rw [timing_overlap, abs_of_nonneg delta]
  have gap : k*(eulerHeight x-eulerHeight y) =
      2*(Real.pi*k*Real.log (y/x)/(Real.log x*Real.log y)) := by
    rw [Real.log_div (by linarith) (by linarith)]
    unfold eulerHeight
    field_simp
    ring
  rw [gap]
  exact mul_le_mul_left (by norm_num : (0:ℝ) < 2)

/-- The five-bit pair nearest the ends of its bit interval reverses at k=5.
The closer pair with the same smaller prime makes it all the way to k=26. -/
theorem controls :
    ordinate 17 4 < ordinate 31 5 ∧ ordinate 31 6 < ordinate 17 5 ∧
    ordinate 17 25 < ordinate 19 26 ∧ ordinate 19 27 < ordinate 17 26 := by
  norm_num [order_iff (by decide : 1 < 17) (by decide : 1 < 31),
    order_iff (by decide : 1 < 31) (by decide : 1 < 17),
    order_iff (by decide : 1 < 17) (by decide : 1 < 19),
    order_iff (by decide : 1 < 19) (by decide : 1 < 17)]

/-- The first seventeen labels are forced by nine-bit width and the eighteenth
is a second consecutive larger-prime label. The factors are certified separately. -/
theorem sharp_example : ExactFactorization 130813 [257, 509] ∧
    ordinate 257 8 < ordinate 509 9 ∧ ordinate 509 10 < ordinate 257 9 := by
  refine ⟨by norm_num [ExactFactorization], ?_, ?_⟩
  · exact (order_iff (by decide : 1 < 257) (by decide : 1 < 509) ..).mpr (by decide)
  · exact (order_iff (by decide : 1 < 509) (by decide : 1 < 257) ..).mpr (by decide)

end PrimeFactors.MissingEulerLowZeros
