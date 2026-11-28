import PrimeFactors.LocalSumMenu
import PrimeFactors.QuotientStripTailSweep

/-! # False square tests after sieving the unit-slope tail

The full sweep contains a consecutive interval of ordinary factor-sum labels.
Each complete wheel period contributes every locally possible sum. For a
semiprime only its true sum can have a square discriminant inside this interval.

The wheel may depend on the public product. The cardinality bound covers
filters with one common modulus, including any sequence of tests at its
divisors. It counts distinct discriminants in the complete scheduled tail.
-/

namespace PrimeFactors.QuotientStripWheelDensity

open LocalSumMenu QuotientStripTailSweep
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Width of a consecutive interval of labels inside the covered tail. -/
abbrev W : ℕ := 2^333

/-- The checked local density cost specialized to this interval width. -/
theorem density {n m : ℕ} (pos : 0<m) (cap : m≤W) (cop : m.Coprime n) :
    m < (3*2^65) * count n m := by
  let C := ∏ p∈m.primeFactors, charge p
  have nonempty : 0<count n m := by
    letI : NeZero m := ⟨pos.ne'⟩
    haveI : Nonempty {s : ZMod m // AdmissibleSum (n : ZMod m) s} :=
      ⟨⟨1+n,1,n,one_mul _,rfl⟩⟩
    exact Nat.card_pos
  have cost : C<2^197 := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
    exact (charge_bound_squared m).trans_le (by decide +kernel)
  have upper : m^8 < ((3*2^65)*count n m)^8 := calc
    _ ≤ m*C*(count n m)^8 := density_budget n m pos cop
    _ < (m*2^197)*(count n m)^8 := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left cost pos) (pow_pos nonempty _)
    _ ≤ (W*2^197)*(count n m)^8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide +kernel)
  exact (Nat.pow_lt_pow_iff_left (by decide : 8≠0)).mp upper

/-- Positive modulus at most the interval length; start can depend on the product. -/
theorem admissible {n m : ℕ} (pos : 0<m) (cap : m≤W) (cop : m.Coprime n) (start : ℕ) :
    2^265+1 < Nat.card {k : Fin W // AdmissibleSum (n : ZMod m) ((start+k.val : ℕ) : ZMod m)} := by
  let q := W/m
  have qp : 0<q := Nat.div_pos cap pos
  have L : W < (2*m)*q := calc
    W < m*(q+1) := Nat.lt_mul_div_succ W pos
    _ ≤ m*(2*q) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  have lt : W < (2*(3*2^65))*(q*count n m) := calc
    _ < (2*m)*q := L
    _ < (2*((3*2^65)*count n m))*q := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (density pos cap cop) (by decide)) qp
    _ = _ := by ac_rfl
  have left : 2^265+1 < q*count n m := by
    by_contra! small
    have := lt.trans_le (Nat.mul_le_mul_left _ small)
    exact (not_lt_of_ge (by decide +kernel : (2*(3*2^65))*(2^265+1) ≤ W)) this
  exact left.trans_le (periodic_interval_lower_bound pos (AdmissibleSum (n : ZMod m)) start W)

/-- The integer discriminant determines the only possible nontrivial factor sum. -/
theorem sum_of_square_int {p q z : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (lo : 4*(p*q)≤z^2) (hi : z<p*q+1) (square : IsSquare ((z:ℤ)^2-4*(p*q:ℕ))) :
    z=p+q := by
  apply semiprime_sum_of_square_discriminant hp hq ordered lo hi
  apply Int.isSquare_natCast_iff.mp
  simpa only [Nat.cast_sub lo, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using square

/-- At most one square can survive in the nontrivial semiprime sum window. -/
theorem all_but_one {p q start w : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (P : Fin w → Prop)
    (band : ∀ k : Fin w, 4*(p*q)<(start+k.val)^2 ∧ start+k.val<p*q+1) :
    Nat.card {k : Fin w // P k} ≤ Nat.card {k : Fin w // P k ∧
      ¬ IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))}+1 := by
  classical
  let A := {k : Fin w // P k}
  let B := {k : Fin w // P k ∧ ¬ IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))}
  have unique (k : Fin w) (square : IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))) :
      start+k.val=p+q :=
    sum_of_square_int hp hq ordered (band k).1.le (band k).2 square
  let f (k : A) : Option B := if h : IsSquare (((start+k.val.val:ℕ):ℤ)^2-4*(p*q:ℕ)) then
      none else some ⟨k.val,k.property,h⟩
  have inj : Function.Injective f := by
    intro x y eq
    by_cases hx : IsSquare (((start+x.val.val:ℕ):ℤ)^2-4*(p*q:ℕ)) <;>
      by_cases hy : IsSquare (((start+y.val.val:ℕ):ℤ)^2-4*(p*q:ℕ))
    · have ex := unique x.val hx
      have ey := unique y.val hy
      exact Subtype.ext (Fin.ext (by omega))
    · simp only [f,dif_pos hx,dif_neg hy,reduceCtorEq] at eq
    · simp only [f,dif_neg hx,dif_pos hy,reduceCtorEq] at eq
    · simp only [f,dif_neg hx,dif_neg hy,Option.some.injEq] at eq
      exact Subtype.ext (Subtype.mk.inj eq)
  have discard := Nat.card_le_card_of_injective f inj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using discard

/-- The uniform arbitrary-wheel lower bound counts actual false positives. -/
theorem false_count {p q m start : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (pos : 0<m) (cap : m≤W) (cop : m.Coprime (p*q))
    (band : ∀ k : Fin W, 4*(p*q)<(start+k.val)^2 ∧ start+k.val<p*q+1) :
    2^265 < Nat.card {k : Fin W //
      AdmissibleSum (↑(p*q) : ZMod m) ((start+k.val : ℕ) : ZMod m) ∧
      ¬ IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))} :=
  Nat.lt_of_succ_lt_succ ((admissible pos cap cop start).trans_le
    (all_but_one hp hq ordered _ band))

/-- Every positive modulus, with no upper bound or coprimality requirement. -/
theorem period_bound {p q m start w : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (pos : 0<m) (band : ∀ k : Fin w, 4*(p*q)<(start+k.val)^2 ∧ start+k.val<p*q+1) :
    w/m*count (p*q) m ≤ Nat.card {k : Fin w //
      AdmissibleSum (↑(p*q) : ZMod m) ((start+k.val : ℕ) : ZMod m) ∧
      ¬ IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))}+1 :=
  (periodic_interval_lower_bound pos (AdmissibleSum (↑(p*q):ZMod m)) start w).trans
    (all_but_one hp hq ordered _ band)

/-- The common elementary progression z≡1+N gives the same bound with one class. -/
theorem single_class_bound {p q m start w : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (pos : 0<m) (band : ∀ k : Fin w, 4*(p*q)<(start+k.val)^2 ∧ start+k.val<p*q+1) :
    w/m ≤ Nat.card {k : Fin w //
      ((start+k.val : ℕ) : ZMod m) = 1+↑(p*q) ∧
      ¬ IsSquare (((start+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))}+1 := by
  let P := fun s : ZMod m => s=1+↑(p*q)
  have one : Nat.card {s : ZMod m // P s}=1 := Nat.card_eq_one_iff_exists.mpr
    ⟨⟨1+↑(p*q),rfl⟩,fun s => Subtype.ext s.property⟩
  have lo := periodic_interval_lower_bound pos P start w
  rw [one,mul_one] at lo
  exact lo.trans (all_but_one hp hq ordered _ band)

/-- First label of the consecutive interval, four above twice the floor square root. -/
def start (n : ℕ) := 2*n.sqrt+4

/-- Every offset really belongs to an actual full unit-slope block of the scan. -/
theorem admitted_offset {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) (k : Fin W) :
    ∃ j : ℤ, Admitted n j (start n+k.val:ℕ) := by
  apply (interval_covered lo hi ?_ ?_).2
  · dsimp [start]; push_cast; omega
  · have off := k.isLt
    dsimp [start]; push_cast; unfold W at off; omega

theorem valid_band {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) (k : Fin W) :
    4*n<(start n+k.val)^2 ∧ start n+k.val<n+1 := by
  have ⟨rootlo,roothi,_,_⟩ := QuotientStripTailCost.root_bounds lo hi
  have lower := Nat.lt_succ_sqrt' n
  have wide : (2*(n.sqrt+1))^2 ≤ (start n+k.val)^2 := Nat.pow_le_pow_left (by dsimp [start]; omega) _
  have off := k.isLt
  unfold W at off
  constructor
  · nlinarith only [wide,lower]
  · dsimp [start]; omega

/-- All these integer discriminants are distinct and positive, even in arbitrary order. -/
theorem distinct_positive {n : ℕ} (lo : 2^2047≤n) (hi : n<2^2048) :
    Function.Injective (fun k : Fin W => ((start n+k.val:ℕ):ℤ)^2-4*(n:ℤ)) ∧
    ∀ k : Fin W, 0 < ((start n+k.val:ℕ):ℤ)^2-4*(n:ℤ) := by
  refine ⟨?_,?_⟩
  · intro a b eq
    have aNon : (0:ℤ)≤ (start n+a.val:ℕ) := Int.natCast_nonneg _
    have bNon : (0:ℤ)≤ (start n+b.val:ℕ) := Int.natCast_nonneg _
    have sqs : ((start n+a.val:ℕ):ℤ)^2 = ((start n+b.val:ℕ):ℤ)^2 := sub_left_inj.mp eq
    have same := ((sq_eq_sq_iff_abs_eq_abs _ _).mp sqs)
    rw [abs_of_nonneg aNon, abs_of_nonneg bNon] at same
    apply Fin.ext
    exact Nat.add_left_cancel (Int.natCast_inj.mp same)
  · intro k
    have h : (4:ℤ)*n<((start n+k.val:ℕ):ℤ)^2 := by exact_mod_cast (valid_band lo hi k).1
    omega

theorem full_width {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (ordered : p≤q)
    (lo : 2^2047 ≤ p*q) (hi : p*q < 2^2048) (pos : 0<m) (cap : m≤W) (cop : m.Coprime (p*q)) :
    2^265 < Nat.card {k : Fin W //
      AdmissibleSum (↑(p*q) : ZMod m) ((start (p*q)+k.val : ℕ) : ZMod m) ∧
      ¬ IsSquare (((start (p*q)+k.val:ℕ):ℤ)^2-4*(p*q:ℕ))} :=
  false_count hp hq ordered pos cap cop (valid_band lo hi)

/-- A factor-residue witness survives both square and exact local factor-sum tests
at every divisor of the total modulus, whether or not the divisor is squarefree. -/
theorem reduce_both {n m d s : ℕ} (div : d∣m) (passes : AdmissibleSum (n:ZMod m) s) :
    AdmissibleSum (n:ZMod d) s ∧ IsSquare ((s:ZMod d)^2-4*n) := by
  have ok := LocalSumMenu.reduce div passes
  refine ⟨ok,?_⟩
  obtain ⟨x,y,prod,sum⟩ := ok
  exact ⟨x-y, by rw [← prod,← sum]; ring⟩

/-- More than 2^265 distinct positive integer nonsquares really occur in full
unit-direction tail blocks and pass the strongest local product-sum image for
every divisor of any one coprime wheel of size at most 2^333. -/
theorem arbitrary_wheel {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p≤q)
    (lo : 2^2047≤p*q) (hi : p*q<2^2048) (pos : 0<m) (size : m≤2^333) (cop : m.Coprime (p*q)) :
    ∃ H : Finset ℤ, 2^265<H.card ∧ ∀ D∈H, 0<D ∧ ¬IsSquare D ∧
      ∃ z : ℕ, ∃ k : ℤ, Admitted (p*q) k z ∧ D=(z:ℤ)^2-4*(p*q:ℕ) ∧
        ∀ d : ℕ, d∣m → AdmissibleSum (↑(p*q):ZMod d) z ∧ IsSquare (D:ZMod d) := by
  classical
  let N := p*q
  let z (i : Fin W) := start N + i.val
  let D (i : Fin W) := (z i:ℤ)^2-4*(N:ℤ)
  let S := Finset.univ.filter fun i : Fin W => AdmissibleSum (N:ZMod m) (z i) ∧ ¬IsSquare (D i)
  refine ⟨S.image D,?_,?_⟩
  · rw [Finset.card_image_of_injective _ (distinct_positive lo hi).1]
    simpa only [S,D,z,N,Nat.card_eq_fintype_card,Fintype.card_subtype] using full_width hp hq ord lo hi pos size cop
  · intro disc mem
    obtain ⟨i,si,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨yes,false_sq⟩ := (Finset.mem_filter.mp si).2
    obtain ⟨k,block⟩ := admitted_offset lo hi i
    refine ⟨(distinct_positive lo hi).2 i,false_sq,z i,k,block,rfl,fun d div => ?_⟩
    obtain ⟨localPair,localSquare⟩ := reduce_both div yes
    exact ⟨localPair,by simpa only [D, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast] using localSquare⟩

end PrimeFactors.QuotientStripWheelDensity
