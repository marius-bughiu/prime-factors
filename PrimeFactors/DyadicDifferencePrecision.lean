import PrimeFactors.DyadicPrefixSignedSum
import Mathlib.Data.Nat.Bitwise

/-! # Signed sum precision from the first two unequal binary digits

The observation stops at the second unequal digit. All higher digits can be
arbitrary. The useful precision is the sum of the two digit indices. -/

namespace PrimeFactors.DyadicDifferencePrecision

open Finset DyadicPrefixSignedSum
open private PrimeFactors.DyadicPrefixSignedSum.common_three from PrimeFactors.DyadicPrefixSignedSum

/-- The XOR has exactly two set bits through position b, inclusive. -/
def FirstTwo (p q a b : ℕ) : Prop := a < b ∧ ∀ j ≤ b,
  (p ^^^ q).testBit j = decide (j=a ∨ j=b)

/-- Every positive digit can be read by comparing one true prefix parity with a public bit. -/
theorem xor_digit {p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p ≠ q) (pos : 0 < j) :
    (p ^^^ q).testBit j = true ↔ reading (p*q) j ≠ digit (p*q) j := by
  rw [ne_eq,public_match hp hq distinct pos,Nat.testBit_xor]
  simp only [Nat.testBit_to_div_mod]
  have h1 := Nat.mod_lt (p/2^j) (by decide : 0<2)
  have h2 := Nat.mod_lt (q/2^j) (by decide : 0<2)
  by_cases h : p / 2^j % 2 = 1 <;> by_cases k : q / 2^j % 2 = 1 <;> simp [h,k] <;> omega

/-- In this product class the positive prefixes from 3 through b exactly recognize the pattern. -/
theorem firstTwo_iff_prefix {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (one : (p*q)%8=1) (low : 3≤a) (lt : a<b) :
    FirstTwo p q a b ↔ ∀ j, 3≤j → j≤b →
      (reading (p*q) j ≠ digit (p*q) j ↔ j=a ∨ j=b) := by
  constructor
  · intro h j jl jb
    rw [← xor_digit hp hq ne (by omega),h.2 j jb,decide_eq_true_eq]
  · intro obs
    refine ⟨lt,fun j jb => ?_⟩
    by_cases jl : 3≤j
    · apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (xor_digit hp hq ne (by omega)).trans (obs j jl jb)
    · have hj : j<3 := by omega
      have eq := congrArg (fun n : ℕ => n.testBit j) (PrimeFactors.DyadicPrefixSignedSum.common_three p q one)
      change (p%2^3).testBit j = (q%2^3).testBit j at eq
      simp only [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at eq
      simp [Nat.testBit_xor, eq, (show j≠a by omega), (show j≠b by omega)]

private def bit (p j : ℕ) : ℤ := (p.testBit j).toNat

private theorem low_bits (p k : ℕ) :
    (↑(p%2^k) : ℤ) = ∑ j ∈ range k, (2:ℤ)^j * bit p j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mod_pow_succ, sum_range_succ, Nat.cast_add, ih, Nat.cast_mul, Nat.cast_pow]
    simp [bit,Nat.toNat_testBit]

private theorem low_diff (p q k : ℕ) :
    (p:ℤ)-q ≡ ∑ j ∈ range k, (2:ℤ)^j * (bit p j - bit q j) [ZMOD (2:ℤ)^k] := by
  have low (n : ℕ) : (n:ℤ) ≡ (↑(n%2^k):ℤ) [ZMOD (2:ℤ)^k] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr (Nat.mod_modEq n (2^k)).symm
  convert (low p).sub (low q) using 1
  rw [low_bits,low_bits,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  ring

private theorem sign_of_xor {p q i : ℕ} (h : (p ^^^ q).testBit i = true) :
    bit p i - bit q i = 1 ∨ bit p i - bit q i = -1 := by
  rw [Nat.testBit_xor] at h
  cases hp : p.testBit i <;> cases hq : q.testBit i <;> simp [hp,hq,bit] at *

private theorem pair_subset {a b : ℕ} (lt : a<b) : ({a,b}:Finset ℕ) ⊆ range (b+1) := by
  intro j mem
  rcases mem_insert.mp mem with h|h
  · exact mem_range.mpr (by omega)
  · exact mem_range.mpr (by have := mem_singleton.mp h; omega)

/-- Reading the XOR through b supplies its whole residue modulo 2^(b+1). -/
theorem xor_low {p q a b : ℕ} (h : FirstTwo p q a b) :
    (p ^^^ q) % 2^(b+1) = 2^a+2^b := by
  obtain ⟨lt,pattern⟩ := h
  apply Int.ofNat_inj.mp
  rw [low_bits,← sum_subset (pair_subset lt)]
  · have ha : bit (p ^^^ q) a = 1 := by unfold bit; rw [pattern a lt.le]; simp
    have hb : bit (p ^^^ q) b = 1 := by unfold bit; rw [pattern b (le_refl b)]; simp
    simp [lt.ne,ha,hb]
  · intro j inside outside
    have jb := mem_range.mp inside
    have ne : j ≠ a ∧ j ≠ b := by simpa using outside
    simp [bit,pattern j (by omega),ne.1,ne.2]

private theorem truncated_gap {p q a b : ℕ} (h : FirstTwo p q a b) :
    let A := (2:ℤ)^a
    let B := (2:ℤ)^b
    ∃ u v : ℤ, (u=A ∨ u = -A) ∧ (v=B ∨ v = -B) ∧
      (p:ℤ)-q ≡ u+v [ZMOD 2*B] := by
  obtain ⟨lt,pattern⟩ := h
  let f := fun j => (2:ℤ)^j*(bit p j-bit q j)
  have restricted : ∑ j ∈ range (b+1), f j = f a + f b := by
    have sub := pair_subset lt
    rw [← sum_subset sub]
    · simp [lt.ne]
    · intro j inside outside
      have jb := mem_range.mp inside
      have ne : j ≠ a ∧ j ≠ b := by simpa using outside
      have xor := pattern j (by omega)
      rw [Nat.testBit_xor] at xor
      cases hp : p.testBit j <;> cases hq : q.testBit j <;> simp [f,bit,hp,hq,ne.1,ne.2] at *
  have sa := sign_of_xor (p:=p) (q:=q) (i:=a) (by simpa using pattern a lt.le)
  have sb := sign_of_xor (p:=p) (q:=q) (i:=b) (by simpa using pattern b (le_refl b))
  refine ⟨f a,f b,?_,?_,?_⟩
  · rcases sa with e|e <;> simp [f,e]
  · rcases sb with e|e <;> simp [f,e]
  · simpa only [← restricted, f, pow_succ, mul_comm ((2:ℤ)^b) 2] using low_diff p q (b+1)

private theorem lifted_square {x r A B : ℤ} (ar : A ∣ r) (ab : A ∣ B)
    (h : x ≡ r [ZMOD 2*B]) : x^2 ≡ r^2 [ZMOD 4*A*B] := by
  obtain ⟨s,hs⟩ := ar
  obtain ⟨t,ht⟩ := ab
  obtain ⟨v,hv⟩ := Int.modEq_iff_add_fac.mp h.symm
  rw [Int.modEq_iff_dvd]
  refine ⟨-v*(s+t*v),?_⟩
  rw [hv,hs,ht]
  ring

private theorem two_signs (A B : ℤ) {u v : ℤ} (ha : u=A ∨ u = -A) (hb : v=B ∨ v = -B) :
    (u+v)^2 ≡ (A+B)^2 [ZMOD 4*A*B] := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rw [Int.modEq_iff_dvd]
  · simp
  · exact ⟨1, by ring⟩
  · exact ⟨1, by ring⟩
  · exact ⟨0, by ring⟩

/-- The truncated XOR alone gives the square of the full integer gap. -/
theorem gap_square {p q a b : ℕ} (h : FirstTwo p q a b) :
    ((p:ℤ)-q)^2 ≡ ((2:ℤ)^a+2^b)^2 [ZMOD (2:ℤ)^(a+b+2)] := by
  obtain ⟨u,v,ha,hb,gap⟩ := truncated_gap h
  have div : (2:ℤ)^a ∣ 2^b := pow_dvd_pow 2 h.1.le
  have du : (2:ℤ)^a ∣ u := by rcases ha with e|e <;> simp [e]
  have dv : (2:ℤ)^a ∣ v := by rcases hb with e|e <;> simp [e,div]
  have eq : (2:ℤ)^(a+b+2) = 4*2^a*2^b := by rw [pow_add,pow_add]; ring
  rw [eq]
  exact (lifted_square (dvd_add du dv) div gap).trans (two_signs _ _ ha hb)

/-- The same congruence holds for the complete XOR, including every unknown upper bit. -/
theorem full_xor_square {p q a b : ℕ} (h : FirstTwo p q a b) :
    ((p:ℤ)-q)^2 ≡ (↑(p ^^^ q):ℤ)^2 [ZMOD (2:ℤ)^(a+b+2)] := by
  have r : (p ^^^ q) ≡ 2^a+2^b [MOD 2^(b+1)] :=
    (Nat.mod_modEq _ _).symm.trans (congrArg (fun n=>n % 2^(b+1)) (xor_low h))
  have r' : (↑(p ^^^ q):ℤ) ≡ (2:ℤ)^a+2^b [ZMOD (2:ℤ)^(b+1)] := by
    exact_mod_cast Int.natCast_modEq_iff.mpr r
  rw [pow_succ, mul_comm ((2:ℤ)^b) 2] at r'
  have div : (2:ℤ)^a ∣ 2^b := pow_dvd_pow 2 h.1.le
  have sq := lifted_square (dvd_add (dvd_refl _) div) div r'
  have power : (2:ℤ)^(a+b+2) = 4*2^a*2^b := by rw [pow_add,pow_add]; ring
  rw [← power] at sq
  exact (gap_square h).trans sq.symm

/-- An arbitrary public representative of the low a+b product bits can be used. -/
theorem sum_square {p q a b : ℕ} {N : ℤ} (h : FirstTwo p q a b)
    (product : (p:ℤ)*q ≡ N [ZMOD (2:ℤ)^(a+b)]) :
    ((p:ℤ)+q)^2 ≡ 4*N+((2:ℤ)^a+2^b)^2 [ZMOD (2:ℤ)^(a+b+2)] := by
  have lifted : 4*((p:ℤ)*q) ≡ 4*N [ZMOD (2:ℤ)^(a+b+2)] := by
    simpa only [pow_add _ (a+b) 2, show (2:ℤ)^2 = 4 by decide, mul_comm (2^(a+b):ℤ) 4]
      using product.mul_left' (c:=4)
  convert lifted.add (gap_square h) using 1
  ring

/-- Canonical orientation, when the sum is either two or six modulo eight. -/
def orient (s : ℤ) : ℤ := if s%8=2 then s else -s

private theorem oriented_root {x y : ℤ} {k : ℕ} (sx : x%8=2) (sy : y%8=2)
    (sq : x^2 ≡ y^2 [ZMOD (2:ℤ)^(k+2)]) : x ≡ y [ZMOD (2:ℤ)^k] := by
  let c := (x+y)/4
  have sum : x+y=4*c := by dsimp [c]; omega
  have odd : c%2=1 := by dsimp [c]; omega
  have cop : IsCoprime (2:ℤ) c := ⟨-(c/2),1,by omega⟩
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp sq
  rw [pow_add] at ht
  have div : (2:ℤ)^k ∣ c*(y-x) := by
    refine ⟨t,?_⟩
    apply mul_left_cancel₀ (a := (4:ℤ)) (by decide)
    linear_combination ht - (y-x)*sum
  exact Int.modEq_iff_dvd.mpr ((cop.pow_left).dvd_of_dvd_mul_left div)

private theorem oriented_two {p q : ℕ} (one : (p*q)%8=1) : (orient ((p:ℤ)+q))%8=2 := by
  have prod := Nat.mul_mod p q 8
  have tab : ∀ x y : Fin 8, (x.val*y.val)%8=1 → (x.val+y.val)%8=2 ∨ (x.val+y.val)%8=6 := by
    decide +kernel
  have h := tab ⟨p%8,Nat.mod_lt _ (by decide)⟩ ⟨q%8,Nat.mod_lt _ (by decide)⟩ (prod.symm.trans one)
  have add := Nat.add_mod p q 8
  simp only at h
  unfold orient
  split <;> omega

/-- Of all integers two modulo eight satisfying the observed square congruence,
there is exactly one residue modulo 2^(a+b), that of the oriented true sum. -/
theorem oriented_iff {p q a b : ℕ} {N s : ℤ} (one : (p*q)%8=1) (h : FirstTwo p q a b)
    (product : (p:ℤ)*q ≡ N [ZMOD (2:ℤ)^(a+b)]) (sgn : s%8=2) :
    s^2 ≡ 4*N+((2:ℤ)^a+2^b)^2 [ZMOD (2:ℤ)^(a+b+2)] ↔
      s ≡ orient ((p:ℤ)+q) [ZMOD (2:ℤ)^(a+b)] := by
  have trueSq := sum_square h product
  let z := orient ((p:ℤ)+q)
  have zsq : z^2 = ((p:ℤ)+q)^2 := by dsimp [z,orient]; split <;> ring
  rw [← zsq] at trueSq
  refine ⟨fun sx => oriented_root sgn (oriented_two one) (sx.trans trueSq.symm),?_⟩
  intro sx
  have ztwo : z%8=2 := oriented_two one
  obtain ⟨t,ht⟩ := Int.modEq_iff_add_fac.mp sx.symm
  apply Int.ModEq.trans _ trueSq
  rw [Int.modEq_iff_dvd,pow_add _ (a+b) 2]
  have four : 4 ∣ s+z := by omega
  obtain ⟨v,hv⟩ := four
  refine ⟨-t*v,?_⟩
  calc
    z^2-s^2 = -(s-z)*(s+z) := by ring
    _ = _ := by rw [hv,ht]; ring

/-- Above width three, toggling the next oriented-sum bit toggles the next
tested square bit. A supplied square residue can therefore be decoded one bit at a time. -/
theorem next_root_bit {k : ℕ} {s : ℤ} (width : 3≤k) (sgn : s%8=2) :
    (s+2^k)^2 ≡ s^2+2^(k+2) [ZMOD (2:ℤ)^(k+3)] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le width
  let v := s/4
  have eq : s=2+4*v := by dsimp [v]; omega
  rw [Int.modEq_iff_dvd]
  refine ⟨-v-(2:ℤ)^d,?_⟩
  rw [eq]
  simp only [pow_add]
  ring

/-- The factor XOR in this toy control has a third set bit at 7. The first two
mismatches already give the signed sum modulo 512. -/
theorem nine_bits :
    FirstTwo 13 197 3 6 ∧ (13 ^^^ 197)=200 ∧
    (reading 2561 3, reading 2561 4, reading 2561 5, reading 2561 6) =
      (1,0,0,1) ∧
    ∀ s : ℤ, s%8=2 → (s^2 ≡ 1092 [ZMOD 2048] ↔ s ≡ 210 [ZMOD 512]) := by
  have h : FirstTwo 13 197 3 6 := by
    refine ⟨by decide,fun j hj => ?_⟩
    interval_cases j <;> decide
  have values (j : ℕ) (hj : 0<j) := reading_eq (p:=13) (q:=197) (by norm_num) (by norm_num)
    (by decide) hj
  refine ⟨h,by decide,?_,fun s hs => ?_⟩
  · change (reading (13*197) 3, reading (13*197) 4, reading (13*197) 5, reading (13*197) 6) = _
    rw [values 3 (by decide),values 4 (by decide),values 5 (by decide),values 6 (by decide)]
    decide +kernel
  · have result := oriented_iff (N:=1) (by decide) h (by decide) hs
    have offset : (4*1+((2:ℤ)^3+2^6)^2) ≡ 1092 [ZMOD 2048] := by decide
    exact ⟨fun eq => result.mp (eq.trans offset.symm), fun eq => (result.mpr eq).trans offset⟩

end PrimeFactors.DyadicDifferencePrecision
