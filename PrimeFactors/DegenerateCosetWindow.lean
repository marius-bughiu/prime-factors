import PrimeFactors.QuadraticCollisionRows
import PrimeFactors.PrimeCompanionSlope

/-! A short rational representative of a square class can force the best
projected row to be degenerate at a specified sieve prime. The coefficient
bound below uses only congruences of the public factor-remainder class. -/
namespace PrimeFactors.DegenerateCosetWindow
open QuadraticCollisionRows

/-- Two directions on the same lane have determinant divisible by the
companion modulus, even when either leading coefficient is a nonunit. -/
theorem determinant {T r N j a t d e : ℤ} (unit : IsCoprime T N)
    (matching : T ∣ d*j^2-e*N) (row : r*T ∣ t*N-a*j^2) : T ∣ d*t-a*e := by
  obtain ⟨v,hv⟩ := matching
  obtain ⟨w,hw⟩ := row
  apply unit.dvd_of_dvd_mul_right
  exact ⟨a*v+d*r*w,by linear_combination a*hv+d*hw⟩

/-- A zero determinant at a coprime mismatch forces the leading coefficient
to vanish at the sieve prime. -/
theorem zero_forces {T r N j a t d e : ℤ}
    (mismatch : IsCoprime r (d*j^2-e*N)) (row : r*T ∣ t*N-a*j^2)
    (zero : d*t=a*e) : r ∣ a := by
  obtain ⟨w,hw⟩ := row
  apply mismatch.dvd_of_dvd_mul_left
  exact ⟨-d*T*w,by linear_combination N*zero-d*hw⟩

/-- Every usable row pays for a nonzero multiple of the companion modulus.
This also covers signed target numerators and arbitrary nonunit denominators. -/
theorem separation {T r N j a t d e K : ℤ} (unit : IsCoprime T N)
    (matching : T ∣ d*j^2-e*N) (mismatch : IsCoprime r (d*j^2-e*N))
    (apos : 0≤a) (cap : a≤K) (usable : ¬r∣a) (row : r*T ∣ t*N-a*j^2) :
    T ≤ |d| * |t| + K * |e| := by
  have nz : d*t-a*e≠0 := fun h => usable (zero_forces mismatch row (sub_eq_zero.mp h))
  have gap := Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs ..).mpr (determinant unit matching row))
  have triangle := abs_sub (d*t) (a*e)
  rw [abs_mul,abs_mul,abs_of_nonneg apos] at triangle
  exact gap.trans (triangle.trans (add_le_add_left (mul_le_mul_of_nonneg_right cap (abs_nonneg e)) _))

/-- Multiplying a representative by the sieve prime always encodes a row
when the lane itself is a unit. -/
theorem scaled_row {T r N j d e : ℤ} (lane : IsCoprime (r*T) j)
    (matching : T ∣ d*j^2-e*N) : ∃ b c, Encodes N (r*T) j (r*d) b c (r*e) := by
  obtain ⟨v,hv⟩ := matching
  exact (slopes lane).mpr ⟨-v,by linear_combination -r*hv⟩

/-- For an integral representative, every sufficiently short row is exactly
a multiple of (r,re). -/
theorem short_row {T r N j a t e K : ℤ} (unit : IsCoprime T N)
    (matching : T ∣ j^2-e*N) (mismatch : IsCoprime r (j^2-e*N))
    (apos : 0≤a) (cap : a≤K) (short : |t|+K*|e|<T)
    (row : r*T ∣ t*N-a*j^2) : t=a*e ∧ r∣a := by
  have localMatch : T ∣ 1*j^2-e*N := by simpa using matching
  have localMiss : IsCoprime r (1*j^2-e*N) := by simpa using mismatch
  have div : T ∣ t-a*e := by simpa using determinant unit localMatch row
  have upper := abs_sub t (a*e)
  rw [abs_mul,abs_of_nonneg apos] at upper
  have lt : |t-a*e|<T := by
    linarith only [upper,short,mul_le_mul_of_nonneg_right cap (abs_nonneg e)]
  have eq : t=a*e := by
    by_contra h
    exact (not_lt_of_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) ((dvd_abs ..).mpr div))) lt
  exact ⟨eq,zero_forces localMiss row (by simpa using eq)⟩

set_option exponentiation.threshold 2048 in
/-- At the 410-bit modulus scale a positive representative below 2^199
gives a feasible row below 2^202, whereas every seven-usable row has
absolute error greater than 2^405. The existence of such a representative
and the construction of the lane are separate from this arithmetic bound. -/
theorem full_width {T N j e K : ℤ} (size : 2^406≤T) (ep : 0<e) (small : e<2^199)
    (klo : 7≤K) (khi : K≤2^205) (unit : IsCoprime T N) (lane : IsCoprime (7*T) j)
    (matching : T∣j^2-e*N) (mismatch : IsCoprime 7 (j^2-e*N)) :
    7≤K ∧ (∃ b c, Encodes N (7*T) j 7 b c (7*e)) ∧ 7*e<2^202 ∧
    (∀ a b c t, 0<a → a≤K → Encodes N (7*T) j a b c t → |t|≤7*e → a=7 ∧ t=7*e) ∧
    (∀ a b c t, 0<a → a≤K → ¬7∣a → Encodes N (7*T) j a b c t → 2^405 < |t|) := by
  have matchOne : T ∣ 1*j^2-e*N := by simpa using matching
  have missOne : IsCoprime 7 (1*j^2-e*N) := by simpa using mismatch
  have product := mul_le_mul khi small.le (by omega : 0≤e) (by positivity)
  have sizeGap : 2^405+K*e<T := by omega
  have smallRow : 7*e<2^202 := by omega
  refine ⟨klo,by simpa using scaled_row lane matchOne,smallRow,?_,?_⟩
  · intro a b c t ap ac enc low
    have row := (slopes lane).mp ⟨b,c,enc⟩
    obtain ⟨eq,div⟩ := short_row unit matching mismatch ap.le ac (by rw [abs_of_pos ep]; omega) row
    have lo := Int.le_of_dvd ap div
    have positive := mul_pos ap ep
    rw [eq,abs_of_pos positive] at low
    have hi := le_of_mul_le_mul_right low ep
    exact ⟨by omega,by rwa [show a=7 by omega] at eq⟩
  · intro a b c t ap ac usable enc
    have row := (slopes lane).mp ⟨b,c,enc⟩
    have bound := separation unit matchOne missOne ap.le ac usable row
    simp only [abs_one,one_mul,abs_of_pos ep] at bound
    omega

/-- The selected row exists on this lane, uniquely minimizes the projected
error, and every row that can sieve at seven exceeds the displayed cutoff. -/
def ForcedSeven (N T j e : ℕ) : Prop :=
  (∃ b c, Encodes N (7*(T:ℤ)) j 7 b c (7*e)) ∧
  (∀ a b c t : ℤ, 0<a → a≤(7*T).sqrt → Encodes N (7*(T:ℤ)) j a b c t →
    |t|≤7*e → a=7 ∧ t=7*e) ∧
  (∀ a b c t : ℤ, 0<a → a≤(7*T).sqrt → ¬7∣a → Encodes N (7*(T:ℤ)) j a b c t →
    2^405 < |t|)

set_option exponentiation.threshold 2048 in
/-- A supplied natural representative and a CRT lane suffice for the row bound. -/
theorem from_witness {T N e j : ℕ} (size : 2^406≤T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (ep : 0<e) (small : e<2^199) (ju : j.Coprime (7*T))
    (sq : j^2 ≡ e*N [MOD T]) (miss : ¬j^2 ≡ e*N [MOD 7]) : ForcedSeven N T j e := by
  have same : (T:ℤ) ∣ (j:ℤ)^2-(e:ℤ)*N := by simpa using Nat.modEq_iff_dvd.mp sq.symm
  have diff : ¬(7:ℤ) ∣ (j:ℤ)^2-(e:ℤ)*N := by
    intro dv
    exact miss (Nat.modEq_iff_dvd.mpr (by simpa using dv)).symm
  have seven := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have localUnit : IsCoprime (7:ℤ) ((j:ℤ)^2-(e:ℤ)*N) :=
    (seven.irreducible.isCoprime_or_dvd _).resolve_right diff
  have unitT : IsCoprime (T:ℤ) (N:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using unit.symm)
  have lane : IsCoprime (7*(T:ℤ)) (j:ℤ) := by
    exact_mod_cast (Int.isCoprime_iff_nat_coprime.mpr (by simpa using ju.symm) :
      IsCoprime ((7*T:ℕ):ℤ) (j:ℤ))
  have lower : 7≤(7*T).sqrt := Nat.le_sqrt.mpr (by omega)
  have upper : (7*T).sqrt<2^205 := Nat.sqrt_lt'.mpr (by simpa only [←pow_mul] using hi)
  obtain ⟨_,existsRow,_,unique,large⟩ := full_width (K:=((7*T).sqrt:ℤ)) (by exact_mod_cast size) (by exact_mod_cast ep)
    (by exact_mod_cast small) (by exact_mod_cast lower) (by exact_mod_cast upper.le) unitT lane same localUnit
  exact ⟨existsRow,unique,large⟩

set_option exponentiation.threshold 2048 in
/-- The explicit least-prime-in-a-coset bound forces a degenerate optimum
somewhere on the public unit classes of every such auxiliary modulus. -/
theorem some_lane {T N : ℕ} (odd : Odd T) (lo : 2^409≤7*T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (cop : Nat.Coprime 7 T) (least : SmallCosetSlopeWitness.LeastCosetBound T) :
    ∃ e j : ℕ, e.Prime ∧ e<2^141 ∧ j<7*T ∧ j.Coprime (7*T) ∧ ForcedSeven N T j e := by
  have size : 2^406≤T := by omega
  obtain ⟨e,j,ep,small,_,bound,ju,sq,miss⟩ :=
    SmallCosetSlopeWitness.with_seven odd size (by omega) unit cop least
  exact ⟨e,j,ep,small,bound,ju,from_witness size hi unit ep.pos (by omega) ju sq miss⟩

set_option exponentiation.threshold 2048 in
/-- For a prime companion the unconditional published nonresidue estimate
suffices. The small representative can equal one when the input is a square. -/
theorem prime_lane {T N : ℕ} (prime : T.Prime) (lo : 2^409≤7*T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (published : PrimeCompanionSlope.TrevinoBound T) :
    ∃ e j : ℕ, (e=1 ∨ e.Prime) ∧ e<2^111 ∧ j<7*T ∧ j.Coprime (7*T) ∧ ForcedSeven N T j e := by
  have size : 2^406≤T := by omega
  obtain ⟨e,j,ep,small,_,bound,ju,sq,miss⟩ :=
    PrimeCompanionSlope.with_seven prime size (by omega) unit published
  have pos : 0<e := ep.elim (fun h => h ▸ Nat.zero_lt_one) Nat.Prime.pos
  exact ⟨e,j,ep,small,bound,ju,from_witness size hi unit pos (by omega) ju sq miss⟩

end PrimeFactors.DegenerateCosetWindow
