import PrimeFactors.TiltedTraceBand

/-! Ten shears of a primitive tilted direction. Each previously bad prime
is good in all ten choices. Every other selected prime spoils at most one. -/
namespace PrimeFactors.TiltedShears
open Finset

/-- Primitivity is in coordinates (a,z) of the row lattice. -/
theorem companion {a z t s M : ℤ} (prim : IsCoprime a z)
    (line : t = s*a+M*z) : ∃ b u : ℤ, M ∣ u-s*b ∧ a*u-t*b=M := by
  obtain ⟨x,y,h⟩ := prim
  refine ⟨-y, s*(-y)+M*x, ⟨x,by ring⟩, ?_⟩
  rw [line]
  linear_combination M*h

private theorem center {a : ℚ} (nz : a ≠ 0) (b : ℚ) :
    ∃ k : ℤ, ∀ i : ℕ, i < 10 → |b+((k:ℚ)+i)*a| ≤ 5*|a| := by
  refine ⟨-⌊b/a⌋-5,?_⟩
  intro i hi
  have eq : b+((↑(-⌊b/a⌋-5:ℤ):ℚ)+i)*a = (b/a-⌊b/a⌋-5+i)*a := by
    push_cast
    field_simp
    ring
  rw [eq,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have large : (i:ℚ) ≤ 9 := by exact_mod_cast (show i≤9 by omega)
  rw [abs_le]
  constructor <;> linarith [Int.floor_le (b/a), Int.lt_floor_add_one (b/a), Nat.cast_nonneg (α:=ℚ) i]

private theorem other {a t b u : ℚ} (big : 1 ≤ 5*|a|) (small : |a| ≤ 1)
    (dom : |t| ≤ |a|) (det : |a*u-t*b| ≤ 6/5) (centered : |b| ≤ 5*|a|) :
    |u| ≤ 7 := by
  apply le_of_mul_le_mul_left _ (show 0 < |a| by linarith)
  calc
    |a| * |u| = |(a*u-t*b)+t*b| := by rw [sub_add_cancel,abs_mul]
    _ ≤ |a*u-t*b|+|t*b| := abs_add_le ..
    _ ≤ 6/5 + |a| * (5*|a|) := by
      rw [abs_mul]
      exact add_le_add det (mul_le_mul dom centered (abs_nonneg _) (abs_nonneg _))
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr small)]

/-- In coordinates normalized by the two public bounds, the determinant
has magnitude (K+1)/K. Center in the larger coordinate to bound both. -/
theorem window {a t b u : ℚ} (big : 1 ≤ 5*max |a| |t|)
    (small : max |a| |t| ≤ 1) (det : |a*u-t*b| ≤ 6/5) :
    ∃ k : ℤ, ∀ i : ℕ, i < 10 →
      |b+((k:ℚ)+i)*a| ≤ 7 ∧ |u+((k:ℚ)+i)*t| ≤ 7 := by
  rcases le_total |t| |a| with le|le
  · rw [max_eq_left le] at big small
    obtain ⟨k,h⟩ := center (show a ≠ 0 by intro eq; norm_num [eq] at big) b
    refine ⟨k,fun i hi => ⟨by linarith [h i hi],other big small le ?_ (h i hi)⟩⟩
    convert det using 2
    ring
  · rw [max_eq_right le] at big small
    obtain ⟨k,h⟩ := center (show t ≠ 0 by intro eq; norm_num [eq] at big) u
    refine ⟨k,fun i hi => ⟨other big small le ?_ (h i hi),by linarith [h i hi]⟩⟩
    rw [←abs_neg]
    convert det using 2
    ring

private theorem exclusive {p : ℕ} {a t b u M s : ℤ} (square : ¬ (p:ℤ)^2 ∣ M)
    (div : (p:ℤ) ∣ M) (first : M ∣ t-s*a) (second : M ∣ u-s*b)
    (det : a*u-t*b=M) (z : ℤ) (bad : (p:ℤ) ∣ b+z*a) : ¬ (p:ℤ) ∣ a := by
  intro pa
  have pb : (p:ℤ) ∣ b := by simpa using dvd_sub bad (dvd_mul_of_dvd_right pa z)
  have pt : (p:ℤ) ∣ t := by simpa using dvd_add (div.trans first) (dvd_mul_of_dvd_right pa s)
  have pu : (p:ℤ) ∣ u := by simpa using dvd_add (div.trans second) (dvd_mul_of_dvd_right pb s)
  exact square (by rw [←det,pow_two]; exact dvd_sub (mul_dvd_mul pa pu) (mul_dvd_mul pt pb))

/-- The selected set has 56 primes for the 307#/6 modulus. -/
theorem few (S : Finset ℕ) {a t b u M s : ℤ}
    (pr : ∀ p ∈ S, p.Prime ∧ 10 ≤ p ∧ (p:ℤ) ∣ M ∧ ¬ (p:ℤ)^2 ∣ M)
    (size : S.card ≤ 56) (many : 7 ≤ (S.filter fun p : ℕ => (p:ℤ) ∣ a).card)
    (first : M ∣ t-s*a) (second : M ∣ u-s*b) (det : a*u-t*b=M) (k : ℤ) :
    ∃ i : ℕ, i < 10 ∧ b+(k+i)*a ≠ 0 ∧
      (S.filter fun p : ℕ => (p:ℤ) ∣ b+(k+i)*a).card ≤ 4 := by
  let bad (i p : ℕ) := (p:ℤ) ∣ b+(k+i)*a
  let T := S.filter fun p : ℕ => ¬ (p:ℤ) ∣ a
  have disjoint (i p : ℕ) (hp : p ∈ S) (hit : bad i p) : ¬ (p:ℤ) ∣ a :=
    exclusive (pr p hp).2.2.2 (pr p hp).2.2.1 first second det (k+i) hit
  have once (p : ℕ) (hp : p ∈ T) : ((range 10).filter fun i => bad i p).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨is,bi⟩ := mem_filter.mp hi
    obtain ⟨js,bj⟩ := mem_filter.mp hj
    obtain ⟨hp',good⟩ := mem_filter.mp hp
    obtain ⟨prime,cap,_⟩ := pr p hp'
    have h : (p:ℤ) ∣ ((j:ℤ)-i)*a := by
      convert dvd_sub bj bi using 1
      ring
    have eq : i ≡ j [MOD p] := Nat.modEq_iff_dvd.mpr (((Nat.prime_iff_prime_int.mp prime).dvd_mul.mp h).resolve_right good)
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt ((mem_range.mp is).trans_le cap),
      Nat.mod_eq_of_lt ((mem_range.mp js).trans_le cap)] using eq
  have bound : (∑ i ∈ range 10, (S.filter (bad i)).card) ≤ T.card := by
    have same (i : ℕ) : S.filter (bad i) = T.filter (bad i) := by
      ext p
      simp only [T,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,disjoint i p h.1 h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    simp_rw [same,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter]
    simpa using sum_le_sum (s:=T) once
  have short : T.card ≤ 49 := by
    have balance := filter_card_add_filter_neg_card_eq_card (s:=S) (fun p : ℕ => (p:ℤ) ∣ a)
    unfold T
    omega
  by_contra! h
  have high : (∑ _i ∈ range 10, (5:ℕ)) ≤ ∑ i ∈ range 10, (S.filter (bad i)).card := by
    apply sum_le_sum
    intro i hi
    have nz : b+(k+i)*a ≠ 0 := by
      intro zero
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (S.filter fun p : ℕ => (p:ℤ) ∣ a).card by omega)
      exact disjoint i p (mem_filter.mp hp).1 (by unfold bad; rw [zero]; exact dvd_zero _) (mem_filter.mp hp).2
    exact h i (mem_range.mp hi) nz
  simp at high
  omega

end PrimeFactors.TiltedShears
