import PrimeFactors.CubicHasseWindowReflection

/-! Readings around a product of distinct odd primes and around its half-index. -/
namespace PrimeFactors.CubicHasseWindowProduct
open CubicHasseTrinomial CubicHasseWindowReflection
open private product_half from PrimeFactors.TranslatedHasse
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

private theorem cast_T (p n : ℕ) : ((T ℤ n : ℤ) : ZMod p) = T (ZMod p) n :=
  map_T (Int.castRingHom (ZMod p)) n

private theorem combine (ne : p≠q) {x y : ℤ} (l : (x:ZMod p)=y) (r : (x:ZMod q)=y) :
    x ≡ y [ZMOD (p:ℤ)*q] := by
  apply (Int.modEq_and_modEq_iff_modEq_mul (m:=(p:ℤ)) (n:=(q:ℤ)) ?_).mp
  · exact ⟨(ZMod.intCast_eq_intCast_iff ..).mp l,(ZMod.intCast_eq_intCast_iff ..).mp r⟩
  · simpa using ((Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr ne)

/-- The anchor at the product determines all forward readings before a local block ends. -/
theorem after_product (ne : p≠q) (j : ℕ) (lp : j<p) (lq : j<q) :
    T ℤ (p*q+j) ≡ T ℤ (p*q)*T ℤ j [ZMOD (p:ℤ)*q] := by
  apply combine ne <;> simp only [Int.cast_mul, cast_T]
  · simpa only [Nat.add_comm j] using
      CubicHasseTrinomialBlocks.determined (recurrence (R:=ZMod p)) q j lp
  · simpa only [Nat.add_comm j, Nat.mul_comm q p] using
      CubicHasseTrinomialBlocks.determined (recurrence (R:=ZMod q)) p j lq

private theorem before_local {m h : ℕ} (hp : p=2*h+1) (pos : 0<m) (j : ℕ) (small : j<p) :
    (-3:ZMod p)^j*T (ZMod p) (p*m-1-j) = T (ZMod p) (p*m-1)*T (ZMod p) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have i : p*k.succ-1-j=(p-1-j)+p*k := by rw [Nat.mul_succ]; omega
  have z : p*k.succ-1=(p-1)+p*k := by rw [Nat.mul_succ]; omega
  rw [i,z,lucas _ _ (by omega),lucas _ _ (by omega)]
  have high := reverse_digit hp 0 (Fact.out : p.Prime).pos
  simp only [pow_zero, one_mul, Nat.sub_zero, initial.1, mul_one] at high
  rw [high]
  linear_combination T (ZMod p) k * reverse_digit hp j small

/-- The anchor just below the product determines the backward readings when `-3` is a unit. -/
theorem before_product (po : Odd p) (qo : Odd q) (ne : p≠q) (j : ℕ) (lp : j<p) (lq : j<q) :
    (-3:ℤ)^j*T ℤ (p*q-1-j) ≡ T ℤ (p*q-1)*T ℤ j [ZMOD (p:ℤ)*q] := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  apply combine ne <;> simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, cast_T]
  · exact before_local hp (Fact.out : q.Prime).pos j lp
  · simpa only [Nat.mul_comm q p] using before_local hq (Fact.out : p.Prime).pos j lq

omit [Fact q.Prime] in
private theorem half_local {h k : ℕ} (hp : p=2*h+1) (hq : q=2*k+1) (t : ℕ) (small : t≤h) :
    T (ZMod p) ((p*q-1)/2+t) = (-3:ZMod p)^t*T (ZMod p) ((p*q-1)/2-t) := by
  rw [product_half hp hq, show h+p*k+t=(h+t)+p*k by omega,
    show h+p*k-t=(h-t)+p*k by omega, lucas _ _ (by omega), lucas _ _ (by omega), mirror hp t small]
  ring

/-- Opposite offsets give equivalent readings inside the central block when `-3` is a unit. -/
theorem around_half (po : Odd p) (qo : Odd q) (ne : p≠q) (t : ℕ)
    (lp : 2*t<p) (lq : 2*t<q) :
    T ℤ ((p*q-1)/2+t) ≡ (-3:ℤ)^t*T ℤ ((p*q-1)/2-t) [ZMOD (p:ℤ)*q] := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  apply combine ne <;> simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, cast_T]
  · exact half_local hp hq t (by omega)
  · simpa only [Nat.mul_comm q p] using half_local hq hp t (by omega)

/-- The factor clearing the first `t-1` divisions to the right of the midpoint. -/
def denominator : ℕ → ℕ
  | 0 => 1
  | k+1 => (2*k+1)*denominator k

/-- The same integral recurrence works at every odd modulus. Its two inputs are the
consecutive anchor values. -/
def cleared {R : Type*} [CommRing R] (a b : R) : ℕ → R
  | 0 => a
  | 1 => b
  | k+2 => 12*(k+1 : R)*cleared a b (k+1) + 3*(2*k+1 : R)^2*cleared a b k

private theorem midpoint_step {n h : ℕ} (odd : n=2*h+1) (k : ℕ) :
    (2*k+3 : ZMod n)*T (ZMod n) (h+(k+2)) =
      12*(k+1 : ZMod n)*T (ZMod n) (h+(k+1)) + 3*(2*k+1 : ZMod n)*T (ZMod n) (h+k) := by
  have half : 2*(h:ZMod n)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (show ((2*h+1 : ℕ) : ZMod n)=0 by rw [←odd, ZMod.natCast_self])
  have raw := step (R:=ZMod n) (h+k)
  simp only [Nat.add_assoc,Nat.cast_add] at raw
  linear_combination 2*raw +
    (6*T (ZMod n) (h+(k+1)) + 3*T (ZMod n) (h+k) - T (ZMod n) (h+(k+2)))*half

/-- Once the two genuine central anchors are supplied, every subsequent midpoint
reading is fixed whenever the displayed odd double factorial is invertible. -/
theorem central_anchors {n h : ℕ} (odd : n=2*h+1) (t : ℕ) :
    (denominator t : ZMod n)*T (ZMod n) (h+t) =
      cleared (T (ZMod n) h) (T (ZMod n) (h+1)) t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _|(_|k)
    · simp [denominator,cleared]
    · simp [denominator,cleared]
    · rw [cleared, ←ih (k+1) (by omega), ←ih k (by omega)]
      simp only [denominator, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linear_combination (2*k+1 : ZMod n)*(denominator k : ZMod n)*midpoint_step odd k

end PrimeFactors.CubicHasseWindowProduct
