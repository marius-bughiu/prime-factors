import PrimeFactors.QuotientStripWheelDensity

/-! # Persistent false positives in the unit-slope tail

A half-sum whose square differs from the public product by a local square
gives two factor coordinates at that modulus. Regular residue classes of the
half-sum persist to every precision. Fourteen complete periods in the scheduled
tail leave more than 2^267 distinct globally nonsquare discriminants even
when the sieve chooses the precision separately at each prime and each label.
-/

namespace PrimeFactors.QuotientStripPersistentSieve

open private PrimeFactors.PersistentLocalSurvivors.discard_midpoint from PrimeFactors.PersistentLocalSurvivors

open PersistentLocalSurvivors QuotientStripWheelDensity QuotientStripTailSweep
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- No asymptotic estimate: 239 fits fourteen periods and adjoining 241 fits none. -/
theorem period_constants :
    (smallPrimes 239).card = 52 ∧
    (2^332-1)/period 239=14 ∧
    (2^332-1)/period 241=0 ∧
    2^267+1 < ((2^332-1)/period 239)*minPerPeriod 239 := by decide +kernel

/-- Every interval of the stated length has this many wrong midpoints surviving
every prime power with base at most 239. -/
theorem wrong_midpoints {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 239<p) (ql : 239<q) (start : ℕ) :
    2^267 < Nat.card (WrongOffsets 239 start (2^332-1) p q) := by
  have unit (s : ℕ) (mem : s ∈ smallPrimes 239) : ¬s ∣ p*q := by
    obtain ⟨lim,prime⟩ := Finset.mem_filter.mp mem
    have bound : s<239+1 := Finset.mem_range.mp lim
    intro h
    rcases prime.dvd_mul.mp h with h|h
    · have := (Nat.prime_dvd_prime_iff_eq prime hp).mp h; omega
    · have := (Nat.prime_dvd_prime_iff_eq prime hq).mp h; omega
  have survive := persistent_interval 239 start (2^332-1) (p*q) unit
  have drop := PrimeFactors.PersistentLocalSurvivors.discard_midpoint
    (fun k : Fin (2^332-1) => ∀ s ∈ smallPrimes 239, ∀ e : ℕ,
      IsSquare ((((start+k.val:ℕ):ℤ)^2-(p*q:ℕ) : ℤ) : ZMod (s^e)))
    start (p+q)
  exact Nat.lt_of_succ_lt_succ (period_constants.2.2.2.trans_le (survive.trans drop))

/-- A midpoint square at a local modulus supplies both factor coordinates;
the label z=2h therefore passes the complete local pair test. -/
theorem local_pair {m : ℕ} {h N : ℤ} (sq : IsSquare ((h^2-N:ℤ):ZMod m)) :
    ∃ x y : ZMod m, x*y=N ∧ x+y=2*(h:ZMod m) := by
  obtain ⟨w,hw⟩ := sq
  push_cast at hw
  refine ⟨h-w,h+w,?_,by ring⟩
  linear_combination hw

/-- Independent witnesses at prime powers combine into an exact pair modulo
any positive modulus supported on the same primes. -/
theorem combine {N z C : ℕ} (powers : ∀ r : ℕ, r.Prime → r≤C → ∀ e : ℕ,
    AdmissibleSum (N:ZMod (r^e)) z) (m : ℕ) (pos : 0<m)
    (support : ∀ r : ℕ, r.Prime → r∣m → r≤C) : AdmissibleSum (N:ZMod m) z := by
  induction m using Nat.recOnPrimeCoprime with
  | h0 => omega
  | hp r e prime =>
    cases e with
    | zero =>
      rw [pow_zero]
      exact ⟨0,0,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
    | succ e =>
      exact powers r prime (support r prime (dvd_pow_self _ (Nat.succ_ne_zero _))) (e+1)
  | h a b ha hb cop ih jh =>
    apply (admissibleSum_crt_iff cop _ _).mpr
    simp only [map_natCast,Prod.fst_natCast,Prod.snd_natCast]
    exact ⟨ih (by omega) (fun r hr h => support r hr (h.trans (dvd_mul_right a b))),
      jh (by omega) (fun r hr h => support r hr (h.trans (dvd_mul_left b a)))⟩

/-- A single set of distinct global nonsquares survives every wheel supported on
primes through 239. The exponents and the modulus may depend on the label,
and there is no upper bound on the size of the supported modulus. -/
theorem all_prime_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p ≤ q)
    (pl : 239 < p) (lo : 2^2047 ≤ p*q) (hi : p*q < 2^2048) :
    ∃ H : Finset ℤ, 2^267 < H.card ∧ ∀ D∈H, 0<D ∧ ¬IsSquare D ∧
      ∃ z : ℕ, ∃ j : ℤ, Admitted (p*q) j z ∧ D=(z:ℤ)^2-4*(p*q:ℕ) ∧
        ∀ m : ℕ, 0<m → (∀ ℓ : ℕ, ℓ.Prime → ℓ∣m → ℓ≤239) →
          AdmissibleSum ((p*q:ℕ):ZMod m) z ∧ IsSquare (D:ZMod m) := by
  classical
  let n := p*q
  let t := n.sqrt
  let A := WrongOffsets 239 (t+2) (2^332-1) p q
  let I (k : A) : Fin W := ⟨2*k.val.val,by have o := k.val.isLt; dsimp [W]; omega⟩
  let Z (k : A) := start n+(I k).val
  let disc (k : A) := ((Z k):ℤ)^2-4*(n:ℤ)
  have index : Function.Injective I := by
    intro x y h
    have eq := congrArg Fin.val h
    change 2*x.val.val=2*y.val.val at eq
    exact Subtype.ext (Fin.ext (by omega))
  have inject : Function.Injective disc := (distinct_positive lo hi).1.comp index
  have height (k : A) : Z k=2*(t+2+k.val.val) := by dsimp [Z,I,start,t]; omega
  letI : Fintype A := by dsimp [A,WrongOffsets]; infer_instance
  refine ⟨Finset.univ.image disc,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inject,Finset.card_univ,←Nat.card_eq_fintype_card]
    exact wrong_midpoints hp hq pl (pl.trans_le ord) (t+2)
  intro D mem
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨squares,wrong⟩ := k.property
  obtain ⟨lb,ub⟩ := valid_band lo hi (I k)
  change 4*n < (Z k)^2 at lb
  change Z k < n+1 at ub
  have no : ¬IsSquare (disc k) := by
    intro square
    apply wrong
    rw [←height]
    exact sum_of_square_int hp hq ord lb.le ub square
  obtain ⟨i,covered⟩ := admitted_offset lo hi (I k)
  refine ⟨(distinct_positive lo hi).2 (I k),no,Z k,i,covered,rfl,?_⟩
  intro m pos supported
  have powers (ℓ : ℕ) (prime : ℓ.Prime) (small : ℓ≤239) (e : ℕ) :
      AdmissibleSum (↑n:ZMod (ℓ^e)) (Z k) := by
    have mem : ℓ∈smallPrimes 239 := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prime⟩
    have pair := local_pair (squares ℓ mem e)
    rw [height]; push_cast
    dsimp [AdmissibleSum,n]
    push_cast at pair ⊢
    exact pair
  have adm := combine powers m pos supported
  have both := reduce_both (dvd_refl m) adm
  exact ⟨adm,by simpa only [disc,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat,
    Int.cast_natCast] using both.2⟩

end PrimeFactors.QuotientStripPersistentSieve
