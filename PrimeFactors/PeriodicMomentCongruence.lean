import PrimeFactors.NegativeEightSquareReading

/-! # Finite congruences for all Euler moments of a periodic series

The denominator of the generating function at one is the odd period N.
Positive moments of its geometric denominator vanish modulo the dyadic
row length. Thus one list of integer row weights gives every moment to
the prescribed precision. -/

namespace PrimeFactors.PeriodicMomentCongruence

open Finset NegativeEightMoments

/-- Rational multiples of 2^k with odd denominator form an additive subgroup. -/
noncomputable def multiples (k : ℕ) : AddSubgroup ℚ where
  carrier := {x | Delta k x 0}
  zero_mem' := ⟨0,1,by decide,by simp⟩
  add_mem' := by
    intro x y hx hy
    simpa only [add_zero] using NegativeEightSquareReading.delta_add hx hy
  neg_mem' := by
    rintro x ⟨z,w,odd,eq⟩
    refine ⟨-z,w,odd,?_⟩
    push_cast
    linear_combination -eq

private theorem integer_mem (a : ℤ) : (a:ℚ)∈multiples 0 :=
  ⟨a,1,by decide,by simp⟩

theorem cancel_odd {k : ℕ} {n : ℤ} {x : ℚ} (odd : Odd n)
    (member : (n:ℚ)*x∈multiples k) : x∈multiples k := by
  obtain ⟨z,w,ow,eq⟩ := member
  refine ⟨z,w*n,ow.mul odd,?_⟩
  push_cast
  linear_combination eq

private theorem times_int {k : ℕ} {x : ℚ} (h : x∈multiples k) (a : ℤ) :
    (a:ℚ)*x∈multiples k := by simpa only [zsmul_eq_mul] using (multiples k).zsmul_mem h a

private theorem scale {x : ℚ} (k : ℕ) (h : x∈multiples 0) :
    (2:ℚ)^k*x∈multiples k := by
  obtain ⟨z,w,ow,eq⟩ := h
  refine ⟨z,w,ow,?_⟩
  simp only [sub_zero,pow_zero,one_mul] at eq ⊢
  linear_combination (2:ℚ)^k*eq

/-- Moments of Q(X)=1+X^U+...+X^((N-1)U). -/
noncomputable def denominator (N U k : ℕ) : ℤ := ∑ i∈range N, ((U*i:ℕ):ℤ)^k

private theorem constant_denominator (N U : ℕ) : denominator N U 0=N := by simp [denominator]

private theorem divides_denominator (N U : ℕ) {k : ℕ} (pos : 0<k) :
    (U:ℤ) ∣ denominator N U k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  apply Finset.dvd_sum
  intro i _
  rw [pow_succ,Nat.cast_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

/-- Leibniz relation for the jets of a numerator and its quotient by Q. -/
def Recurrence (N U : ℕ) (A : ℕ → ℤ) (V : ℕ → ℚ) : Prop :=
  ∀ m, (A m:ℚ) = ∑ j∈range (m+1), (m.choose j:ℚ)*(denominator N U (m-j):ℚ)*V j

private theorem solve {N U : ℕ} {A : ℕ → ℤ} {V : ℕ → ℚ} (rec : Recurrence N U A V) (m : ℕ) :
    (N:ℚ)*V m = A m-∑ j∈range m, (m.choose j:ℚ)*(denominator N U (m-j):ℚ)*V j := by
  have h := rec m
  rw [sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,constant_denominator] at h
  push_cast at h
  linarith only [h]

/-- The quotient moments have odd denominators when the constant denominator is odd. -/
theorem odd_denominators {N U : ℕ} {A : ℕ → ℤ} {V : ℕ → ℚ}
    (odd : Odd N) (rec : Recurrence N U A V) (m : ℕ) : V m∈multiples 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    apply cancel_odd (by exact_mod_cast odd : Odd (N:ℤ))
    rw [Int.cast_natCast,solve rec]
    apply (multiples 0).sub_mem (integer_mem _)
    apply (multiples 0).sum_mem
    intro j hj
    simpa using times_int (ih j (mem_range.mp hj)) ((m.choose j:ℤ)*denominator N U (m-j))

theorem lower {i j : ℕ} (le : i≤j) {x : ℚ} (h : x∈multiples j) : x∈multiples i := by
  obtain ⟨z,w,ow,eq⟩ := h
  refine ⟨2^(j-i)*z,w,ow,?_⟩
  push_cast
  rw [←mul_assoc,←pow_add,show i+(j-i)=j by omega]
  exact eq

/-- Reducing a moment modulo 2^k only requires reducing the power sum of the
numerator. All positive geometric denominator derivatives disappear. -/
theorem single {N k : ℕ} {A : ℕ → ℤ} {V : ℕ → ℚ}
    (odd : Odd N) (rec : Recurrence N (2^k) A V) (m : ℕ) :
    (A m-(N:ℚ)*V m)∈multiples k := by
  rw [solve rec,sub_sub_cancel]
  apply (multiples k).sum_mem
  intro j hj
  have lt := mem_range.mp hj
  obtain ⟨v,hv⟩ := divides_denominator N (2^k) (show 0<m-j by omega)
  rw [hv]
  push_cast
  convert times_int (scale k (odd_denominators odd rec j)) ((m.choose j:ℤ)*v) using 1
  push_cast
  ring

/-- The coefficient of the polynomial numerator in row j, position t,
after canceling 1-X^U in the original character polynomial. -/
noncomputable def rowPrefix (χ : ℕ → ℤ) (U j t : ℕ) : ℤ := ∑ l∈range (t+1), χ (j+U*l)

noncomputable def numeratorMoment (χ : ℕ → ℤ) (N U m : ℕ) : ℤ :=
  ∑ j∈range U, ∑ t∈range N, rowPrefix χ U j t * ((j+U*t:ℕ):ℤ)^m

/-- Moment of the position within a single arithmetic progression. -/
noncomputable def rowWeight (χ : ℕ → ℤ) (N U j : ℕ) : ℤ := ∑ t∈range N, (t:ℤ)*χ (j+U*t)

private theorem sum_prefix (f : ℕ → ℤ) (N : ℕ) :
    (∑ t∈range N, ∑ l∈range (t+1),f l) =
      N*(∑ l∈range N,f l)-∑ t∈range N,(t:ℤ)*f t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ,ih,sum_range_succ (f:=f),sum_range_succ (f:=fun t => (t:ℤ)*f t)]
    push_cast
    ring

/-- Modulo U, each coefficient in a row sees the same power j^m. The remaining
sum of the prefixes is the negative first moment of the row. -/
theorem collapse {χ : ℕ → ℤ} {N U : ℕ}
    (cancel : ∀ j<U, ∑ t∈range N, χ (j+U*t)=0) (m : ℕ) :
    (U:ℤ) ∣ numeratorMoment χ N U m +
        ∑ j∈range U, rowWeight χ N U j * (j:ℤ)^m := by
  unfold numeratorMoment
  rw [←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have eq := sum_prefix (fun l => χ (j+U*l)) N
  rw [cancel j (mem_range.mp hj),mul_zero,zero_sub] at eq
  change (∑ t∈range N, rowPrefix χ U j t) = -rowWeight χ N U j at eq
  rw [show rowWeight χ N U j = -(∑ t∈range N, rowPrefix χ U j t) by omega,neg_mul,←sub_eq_add_neg,
    sum_mul,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro t _
  rw [←mul_sub]
  apply dvd_mul_of_dvd_right
  have same : (j:ℤ) ≡ ((j+U*t:ℕ):ℤ) [ZMOD (U:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨t,by push_cast; ring⟩
  exact Int.modEq_iff_dvd.mp (same.pow m)

theorem of_dvd {k : ℕ} {a : ℤ} (h : (2:ℤ)^k ∣ a) : (a:ℚ)∈multiples k := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨v,1,by decide,by push_cast; ring⟩

/-- All quotient derivatives use the same row weights modulo 2^k.
There is no dependence on the size of the exponent in the list of rows. -/
theorem row_formula {χ : ℕ → ℤ} {N k : ℕ} {V : ℕ → ℚ} (odd : Odd N)
    (cancel : ∀ j<2^k, ∑ t∈range N, χ (j+2^k*t)=0)
    (rec : Recurrence N (2^k) (numeratorMoment χ N (2^k)) V) (m : ℕ) :
    (N:ℚ)*V m + ((∑ j∈range (2^k),rowWeight χ N (2^k) j*(j:ℤ)^m : ℤ):ℚ) ∈ multiples k := by
  have a := single odd rec m
  have b := of_dvd (k:=k) (by exact_mod_cast collapse cancel m)
  convert (multiples k).sub_mem b a using 1
  push_cast
  ring

end PrimeFactors.PeriodicMomentCongruence
