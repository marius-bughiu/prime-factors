import PrimeFactors.DivisorFourierSupport

/-!
# Equal columns after removing powers of 2 and 3

The bins have period M and degree cutoff 4N. A residual prime or 1 has a
known divisor sum. Each residual composite has its own unknown divisor sum.
The claim concerns the columns for these unknowns under precisely this rule.
-/

namespace PrimeFactors.WheelCoreCollision
open Finset DivisorAliasInterval
open ArithmeticFunction (sigma)
set_option exponentiation.threshold 8192
variable {R : Type*} [Semiring R]

/-- Column of a residual core under an arbitrary integer weight for each bin,
when all the available multipliers are in {1,2,3,4}. -/
noncomputable def column (N M x : ℕ) (w : ℕ → R) : R :=
  ∑ h ∈ Icc 1 (4*N/x), w ((h*x)%M) * (sigma 1 h : ℕ)

/-- On the top fifth of the cutoff's first quarter the only multipliers are
1, 2, 3 and 4, all supported on the primes 2 and 3. -/
theorem four_multipliers {N x : ℕ} (low : 4*N < 5*x) (high : x ≤ N) :
    4*N/x = 4 :=
  Nat.div_eq_of_lt_le (Nat.mul_le_mul_left 4 high) low

theorem equal_columns {N M x : ℕ} (low : 4*N < 5*x) (high : x ≤ N)
    (same : Nat.ModEq M x N) (w : ℕ → R) : column N M x w = column N M N w := by
  have pos : 0 < N := by omega
  simp only [column, four_multipliers low high,
    four_multipliers (show 4*N < 5*N by omega) le_rfl]
  apply sum_congr rfl
  intro h _
  rw [show (h*x)%M = (h*N)%M from same.mul_left h]

/-- This is the actual weighted sigma contribution of the four multiples.
The offsets from subtracting n+1 in coeff(n) are public. -/
theorem actual_weight {N M x : ℕ} (low : 4*N < 5*x) (high : x ≤ N)
    (cop : x.Coprime 6) (w : ℕ → R) :
    (∑ h ∈ Icc 1 (4*N/x), w ((h*x)%M) * (sigma 1 (h*x) : ℕ)) =
      column N M x w * (sigma 1 x : ℕ) := by
  rw [column, sum_mul, four_multipliers low high]
  apply sum_congr rfl
  intro h hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hm
  have hdiv : h ∣ 6^2 := by interval_cases h <;> decide
  have hc := Nat.Coprime.of_dvd_left hdiv (cop.symm.pow_left 2)
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,Nat.cast_mul,mul_assoc]

/-- The publicly chosen composite has factors 6M+1 and N mod 6M + 6M*k. -/
def core (N M t : ℕ) : ℕ :=
  let L := 6*M
  let s := (L+1)*L
  (L+1)*(N%L + L*(N/s-(t+1)))

private theorem geometry {N c s K t : ℕ} (sp : 0 < s) (cp : c < s)
    (room : 5*((K+2)*s) < N) (index : t < K) :
    let k := N/s-(t+1)
    0 < k ∧ c+s*k < N ∧ 4*N < 5*(c+s*k) := by
  dsimp only
  have cap : K+2 ≤ N/s := (Nat.le_div_iff_mul_le sp).mpr (by omega)
  have identity : (N/s-(t+1))*s + (t+1)*s + N%s = N := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
    exact Nat.div_add_mod' N s
  have one : s ≤ (t+1)*s := by simpa using Nat.mul_le_mul_right s (show 1 ≤ t+1 by omega)
  have width : (t+2)*s ≤ (K+2)*s := Nat.mul_le_mul_right _ (by omega)
  have rem := Nat.mod_lt N sp
  have top : c+s*(N/s-(t+1)) < N := by rw [Nat.mul_comm s]; omega
  have bottom : N < c+s*(N/s-(t+1)) + (t+2)*s := by
    rw [Nat.mul_comm s,show (t+2)*s = (t+1)*s+s by ring]
    omega
  exact ⟨by omega,top,by omega⟩

private theorem capacity {N M : ℕ} (lo : 2^2046 ≤ N) (model : M ≤ 2^40) :
    5*((2^1958+2)*((6*M+1)*(6*M))) < N := by
  calc
    _ ≤ 5*((2^1958+2)*((6*2^40+1)*(6*2^40))) := by gcongr
    _ < 2^2046 := by decide +kernel
    _ ≤ _ := lo

/-- If the interval has enough room for K steps, the public construction
gives K distinct composite residual cores in the same class as N modulo M. -/
theorem family {N M K : ℕ} (mp : 0 < M)
    (width : 5*((K+2)*((6*M+1)*(6*M))) < N) (cop : N.Coprime 6) :
    Function.Injective (fun t : Fin K => core N M t.val) ∧
    ∀ t : Fin K, let x := core N M t.val
      4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧ Nat.ModEq M x N := by
  let L := 6*M
  let a := L+1
  let s := a*L
  let c := a*(N%L)
  have lp : 0 < L := by dsimp [L]; omega
  have ap : 1 < a := by dsimp [a]; omega
  have sp : 0 < s := Nat.mul_pos (by omega) lp
  have cp : c < s := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt N lp) (by omega)
  have room : 5*((K+2)*s) < N := width
  have cap : K+2 ≤ N/s := (Nat.le_div_iff_mul_le sp).mpr (by omega)
  have form (t : ℕ) : core N M t = c+s*(N/s-(t+1)) := by
    dsimp [core,c,s,a,L]; ring
  constructor
  · intro i j h
    change core N M i.val = core N M j.val at h
    rw [form,form,Nat.add_left_cancel_iff] at h
    have he := Nat.mul_left_cancel sp h
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  intro t
  let k := N/s-(t.val+1)
  let b := N%L+L*k
  have facts := geometry sp cp room t.isLt
  obtain ⟨kp,hi,low⟩ := facts
  have hi' : core N M t.val < N := (form t.val).trans_lt hi
  have low' : 4*N < 5*core N M t.val := by rwa [form]
  have six : 6 ≤ L := by dsimp [L]; omega
  have bp : 1 < b := by
    have mk : L ≤ L*k := by simpa using Nat.mul_le_mul_left L (show 1 ≤ k from kp)
    dsimp [b]; omega
  have product : core N M t.val = a*b := rfl
  have eqL : Nat.ModEq L (core N M t.val) N := by
    change core N M t.val % L = N % L
    rw [product,show a*b = N%L+L*(N%L+k+L*k) by dsimp [a,b]; ring]
    simp
  have modM : Nat.ModEq M (core N M t.val) N :=
    eqL.of_dvd (show M ∣ L from ⟨6,Nat.mul_comm ..⟩)
  have mod6 : Nat.ModEq 6 (core N M t.val) N := eqL.of_dvd ⟨M,rfl⟩
  exact ⟨low',hi',by rw [product]; nlinarith only [ap,bp],
    product ▸ Nat.not_prime_mul (by omega) (by omega),mod6.gcd_eq.trans cop,
    modM⟩

/-- These same K witnesses collide simultaneously on every grid whose
period divides M. Each grid may choose its own phases and signed weights. -/
theorem divisor_periods {N M K : ℕ} (mp : 0 < M)
    (width : 5*((K+2)*((6*M+1)*(6*M))) < N) (cop : N.Coprime 6)
    (t : Fin K) {m : ℕ} (div : m ∣ M) (w : ℕ → R) :
    column N m (core N M t.val) w = column N m N w := by
  obtain ⟨low,hi,_,_,_,same⟩ := (family mp width cop).2 t
  exact equal_columns low hi.le (same.of_dvd div) w

/-- At least 2^1958 pairwise distinct residual composite cores have exactly
the column of N. The bound applies to any N ≥ 2^2046 coprime to 6, using any
single common period 1 ≤ M ≤ 2^40 and arbitrary real, complex or integer bin weights. -/
theorem full_size {N M : ℕ} (lo : 2^2046 ≤ N) (mp : 0 < M)
    (model : M ≤ 2^40) (cop : N.Coprime 6) :
    Function.Injective (fun t : Fin (2^1958) => core N M t.val) ∧
    ∀ t : Fin (2^1958), let x := core N M t.val
      4*N < 5*x ∧ x < N ∧ 1 < x ∧ ¬x.Prime ∧ x.Coprime 6 ∧
      Nat.ModEq M x N ∧ (∀ w : ℕ → R, column N M x w = column N M N w) := by
  obtain ⟨inj,each⟩ := family mp (capacity lo model) cop
  refine ⟨inj, fun t => ?_⟩
  obtain ⟨low,hi,xp,nprime,x6,modM⟩ := each t
  exact ⟨low,hi,xp,nprime,x6,modM,equal_columns low hi.le modM⟩

/-- Canceling all the residual composite columns below the target also
cancels the target. This includes any number of phase bins at the same period. -/
theorem no_isolation {N M : ℕ} (lo : 2^2046 ≤ N) (mp : 0 < M)
    (model : M ≤ 2^40) (cop : N.Coprime 6) (w : ℕ → R)
    (vanish : ∀ x, 4*N < 5*x → x < N → 1 < x → ¬x.Prime → x.Coprime 6 →
      column N M x w = 0) : column N M N w = 0 := by
  let t : Fin (2^1958) := ⟨0, by positivity⟩
  obtain ⟨low,hi,xp,nprime,x6,_,eq⟩ := (full_size (R:=R) lo mp model cop).2 t
  exact (eq w).symm.trans (vanish _ low hi xp nprime x6)

/-- Each collision carries a large genuine divisor contribution even before
including any divisors beyond the two factors used to construct it. -/
theorem large_coefficient {N M : ℕ} (lo : 2^2046 ≤ N) (mp : 0 < M)
    (model : M ≤ 2^40) (cop : N.Coprime 6) (t : Fin (2^1958)) :
    (2:ℤ)^2002 < coeff (core N M t.val) := by
  let L := 6*M
  let a := L+1
  let s := a*L
  let b := N%L+L*(N/s-(t.val+1))
  let x := core N M t.val
  have product : x = a*b := rfl
  obtain ⟨low,_,xp,_,_,_,_⟩ := (full_size (R:=ℤ) lo mp model cop).2 t
  change 4*N < 5*x at low
  have ap : 1 < a := by dsimp [a,L]; omega
  have small : a ≤ 2^43 := by dsimp [a,L]; omega
  have huge : 2^2002 < b := by
    by_contra! h
    have bound := Nat.mul_le_mul small h
    have num : 5*(2^43*2^2002) < 4*2^2046 := by decide +kernel
    rw [product] at low
    omega
  have bx : (b,a) ∈ DivisorFourierSupport.pairs x :=
    (DivisorFourierSupport.mem_pairs xp).mpr ⟨by omega,ap,(Nat.mul_comm b a).trans product.symm⟩
  have bound : b ≤ ∑ v ∈ DivisorFourierSupport.pairs x,v.1 :=
    single_le_sum (f:=Prod.fst) (fun _ _ => Nat.zero_le _) bx
  change _ < coeff x
  rw [DivisorFourierSupport.coeff_pairs xp]
  exact_mod_cast huge.trans_le bound

end PrimeFactors.WheelCoreCollision
