import PrimeFactors.JacobiEighthParity

/-! # The signed prime sum from the first eighth and sixteenth

The two inclusive Jacobi-prefix parities, together with the product modulo
128, give the prime sum modulo 128 up to overall sign. We choose the
representative congruent to two modulo eight. -/

namespace PrimeFactors.DyadicPrefixSignedSum

open JacobiEighthParity

/-- Binary digit, in the field of two elements. -/
noncomputable def digit (n j : ℕ) : ZMod 2 := (n / 2^j : ℕ)

/-- The parity of the actual integer character sum through the first dyadic fraction. -/
noncomputable def reading (N j : ℕ) : ZMod 2 := characterSum N (N / 2^j)

/-- At every proper dyadic denominator, parity is the XOR of the three binary digits. -/
theorem reading_eq {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (pos : 0 < j) :
    reading (p*q) j = digit (p*q) j + digit p j + digit q j := by
  have h := quotients (m := 2^j) pp qp ne (Nat.one_lt_two_pow pos.ne')
  push_cast at h
  change reading (p*q) j + (digit p j + digit q j) = digit (p*q) j at h
  linear_combination h - CharTwo.add_self_eq_zero (digit p j) - CharTwo.add_self_eq_zero (digit q j)

/-- The parity equals the public digit exactly when the two factor digits match. -/
theorem public_match {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (pos : 0 < j) :
    reading (p*q) j = digit (p*q) j ↔ p / 2^j % 2 = q / 2^j % 2 := by
  rw [reading_eq pp qp ne pos, add_assoc, add_eq_left,
      ← CharTwo.sub_eq_add, sub_eq_zero, digit]
  exact ZMod.natCast_eq_natCast_iff ..

/-- Orient a sum congruent to two or six modulo eight by choosing the sign giving two. -/
def oriented (s : ℕ) : ℕ := if s%8 = 2 then s%128 else (128 - s%128)%128

/-- Compare each supplied parity with the corresponding public product digit. -/
noncomputable def correction (N : ℕ) (e f : ZMod 2) : ℕ :=
  if e ≠ digit N 3 then 16 else if f ≠ digit N 4 then 64 else 0

private def gapCorrection (p q : ℕ) : ℕ :=
  if p/8%2 ≠ q/8%2 then 16 else if p/16%2 ≠ q/16%2 then 64 else 0

/-- Twice the oriented square root of N+c. The integer coefficient 112 is −16 modulo 128. -/
def rootSum (N c : ℕ) : ℕ :=
  let t := (N%128+c)/8
  (2+8*t+112*t^2)%128

/-- The polynomial giving the oriented square root for every residue 1 modulo eight. -/
theorem root_polynomial (t : ℤ) : (1+4*t-8*t^2)^2 ≡ 1+8*t [ZMOD 128] := by
  obtain ⟨k,h⟩ := t.even_mul_pred_self.two_dvd
  rw [Int.modEq_iff_dvd]
  refine ⟨-t^2*k,?_⟩
  linear_combination -64*t^2*h

/-- The supplied parity pair and the low seven product bits fix the output. -/
theorem public_only {N M : ℕ} (same : N ≡ M [MOD 128]) (e f : ZMod 2) :
    rootSum N (correction N e f) = rootSum M (correction M e f) := by
  change N%128 = M%128 at same
  have d3 : digit N 3 = digit M 3 := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show N/8%2 = M/8%2 by omega)
  have d4 : digit N 4 = digit M 4 := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show N/16%2 = M/16%2 by omega)
  simp only [rootSum,correction,same,d3,d4]

private theorem inputs {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) :
    correction (p*q) (reading (p*q) 3) (reading (p*q) 4) = gapCorrection p q := by
  simp only [correction, gapCorrection, ne_eq, public_match pp qp ne (by decide : 0<3),
    public_match pp qp ne (by decide : 0<4)]
  rfl

private theorem half_square (s : ℕ) : (s/2)^2%128 = (s%128/2)^2%128 := by
  have split : s/2 = s%128/2 + 64*(s/128) := by omega
  rw [split,add_sq]
  have eq : 2*(s%128/2)*(64*(s/128)) + (64*(s/128))^2 =
      128*((s%128/2)*(s/128)+32*(s/128)^2) := by ring
  rw [Nat.add_assoc, eq, Nat.add_mul_mod_self_left]

private theorem common_three (p q : ℕ) (one : (p*q)%8 = 1) : p%8 = q%8 := by
  have table : ∀ a b : Fin 8, (a.val*b.val)%8 = 1 → a.val = b.val := by decide +kernel
  exact table ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨q%8,Nat.mod_lt _ (by decide)⟩
    ((Nat.mul_mod p q 8).symm.trans one)

private theorem residue_table : ∀ (a : Fin 128) (v : Fin 16),
    let b := a.val%8 + 8*v.val
    (a.val*b)%8 = 1 →
    let c := gapCorrection a.val b
    (((a.val+b)%128/2)^2)%128 = (a.val*b+c)%128 ∧
      oriented (a.val+b) = rootSum (a.val*b) c := by
  decide +kernel

private theorem algebra (p q : ℕ) (one : (p*q)%8 = 1) :
    ((p+q)/2)^2%128 = (p*q+gapCorrection p q)%128 ∧
      oriented (p+q) = rootSum (p*q) (gapCorrection p q) := by
  let a : Fin 128 := ⟨p%128, Nat.mod_lt _ (by decide)⟩
  let b : Fin 128 := ⟨q%128, Nat.mod_lt _ (by decide)⟩
  have prod : (p*q)%128 = (a.val*b.val)%128 := Nat.mul_mod ..
  have sum : (p+q)%128 = (a.val+b.val)%128 := Nat.add_mod ..
  have rem (n : ℕ) : n/8%2 = n%128/8%2 ∧ n/16%2 = n%128/16%2 := by omega
  have c : gapCorrection p q = gapCorrection a.val b.val := by
    dsimp [gapCorrection,a,b]
    rw [← (rem p).1,← (rem q).1,← (rem p).2,← (rem q).2]
  let v : Fin 16 := ⟨b.val/8, by have := b.isLt; omega⟩
  have same := common_three p q one
  have split : a.val%8 + 8*v.val = b.val := by dsimp [a,b,v]; omega
  have tab := residue_table a v
  dsimp only at tab
  rw [split] at tab
  obtain ⟨sq,root⟩ := tab (by omega)
  rw [half_square, sum, c, sq]
  constructor
  · exact (show a.val*b.val ≡ p*q [MOD 128] from prod.symm).add_right _
  · have o : oriented (p+q) = oriented (a.val+b.val) := by
      simp only [oriented, sum, (show (p+q)%8 = (a.val+b.val)%8 by omega)]
    rw [o, root]
    simp only [rootSum,prod]

/-- The input bits determine the midpoint square and the signed sum at modulus 128. -/
theorem recover {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (one : (p*q)%8 = 1) :
    let N := p*q
    let c := correction N (reading N 3) (reading N 4)
    ((p+q)/2)^2%128 = (N+c)%128 ∧ oriented (p+q) = rootSum N c := by
  dsimp only
  rw [inputs pp qp ne]
  exact algebra p q one

/-- On one public product remainder, the three prime products have distinct
oriented sums and either individual prefix parity fails to distinguish two. -/
theorem prime_controls :
    (57%128, reading 57 3, reading 57 4, oriented (3+19)) =
      (57, 1, 0, 106) ∧
    (185%128, reading 185 3, reading 185 4, oriented (5+37)) =
      (57, 1, 1, 42) ∧
    (697%128, reading 697 3, reading 697 4, oriented (17+41)) =
      (57, 0, 0, 58) := by
  have a (j : ℕ) (pos : 0 < j) := reading_eq (p:=3) (q:=19) (by norm_num) (by norm_num)
    (by decide) pos
  have b (j : ℕ) (pos : 0 < j) := reading_eq (p:=5) (q:=37) (by norm_num) (by norm_num)
    (by decide) pos
  have c (j : ℕ) (pos : 0 < j) := reading_eq (p:=17) (q:=41) (by norm_num) (by norm_num)
    (by decide) pos
  change (57%128, reading (3*19) 3, reading (3*19) 4, _) = _ ∧
    (185%128, reading (5*37) 3, reading (5*37) 4, _) = _ ∧
    (697%128, reading (17*41) 3, reading (17*41) 4, _) = _
  rw [a 3 (by decide), a 4 (by decide), b 3 (by decide), b 4 (by decide),
    c 3 (by decide), c 4 (by decide)]
  decide +kernel

end PrimeFactors.DyadicPrefixSignedSum
