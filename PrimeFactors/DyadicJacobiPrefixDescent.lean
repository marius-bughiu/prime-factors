import PrimeFactors.FifthJacobiPrefixScan

/-! # Decreasing indices for Jacobi symbols on the first quarter

The Jacobi symbol at an integer is unchanged by multiplying its argument by
a power of two, reducing modulo N and changing its sign when N is 1 modulo
eight. At a rational boundary, a shared divisor of the argument and the
denominator forces a zero. These two rules yield a family of explicit
cutoffs for direct symbol samples. -/

namespace PrimeFactors.DyadicJacobiPrefixDescent

open private PrimeFactors.QuarterJacobiPrefixGrid.symbol_double from PrimeFactors.QuarterJacobiPrefixGrid

/-- Integer multiplier at a stage, starting at 4 and squaring at every step. -/
def multiplier : ℕ → ℕ
  | 0 => 4
  | n+1 => multiplier n ^ 2

/-- The stage cutoff is numerator(n)/(multiplier(n)+1). -/
def numerator : ℕ → ℕ
  | 0 => 1
  | n+1 => numerator n * (multiplier n - 1)

/-- Absolute distance between dt and the selected multiple of N. -/
def distance (N d a t : ℕ) : ℕ := ((d:ℤ)*t-a*N).natAbs

/-- A computed zero or a prior table entry, chosen only from integer indices. -/
def predecessor (N : ℕ) : ℕ → ℕ → Option ℕ
  | 0,t => some (distance N 4 1 t)
  | n+1,t =>
    if numerator n*N < (multiplier n+1)*t then predecessor N n t
    else if numerator n*N = (multiplier n+1)*t then none
    else some (distance N (multiplier (n+1)) (numerator (n+1)) t)

private theorem dyadic (n : ℕ) : 1 < multiplier n ∧ ∃ e, multiplier n = 2^e := by
  induction n with
  | zero => exact ⟨by decide, 2, by decide⟩
  | succ n ih =>
    obtain ⟨large,e,eq⟩ := ih
    refine ⟨by rw [multiplier]; nlinarith only [large],e*2,?_⟩
    rw [multiplier,eq,pow_mul]

private theorem symbol_power {N : ℕ} (one : N%8=1) (e t : ℕ) :
    jacobiSym ((2^e*t:ℕ):ℤ) N=jacobiSym t N := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',Nat.mul_assoc,PrimeFactors.QuarterJacobiPrefixGrid.symbol_double one,ih]

private theorem invariant {N d : ℕ} (one : N%8=1) (power : ∃ e, d=2^e) (a t : ℕ) :
    jacobiSym (distance N d a t : ℤ) N = jacobiSym t N := by
  obtain ⟨e,rfl⟩ := power
  let z := ((2^e:ℕ):ℤ)*t-a*N
  have odd : Odd N := Nat.odd_iff.mpr (by omega)
  have absEqual : jacobiSym |z| N = jacobiSym z N := by
    rcases le_total 0 z with hi|lo
    · rw [abs_of_nonneg hi]
    · rw [abs_of_nonpos lo,jacobiSym.neg _ odd]
      simp [ZMod.χ₄_nat_one_mod_four (by omega : N%4=1)]
  have cong : z ≡ ((2^e*t:ℕ):ℤ) [ZMOD (N:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨a,by dsimp [z]; push_cast; ring⟩
  change jacobiSym (z.natAbs:ℤ) N = jacobiSym t N
  rw [Int.natCast_natAbs,absEqual,jacobiSym.mod_left' cong,symbol_power one]

private theorem smaller {N d a t : ℕ} (left : d*t < a*N+t) (right : a*N < d*t+t) :
    distance N d a t < t := by
  have lo : (d:ℤ)*t < a*N+t := by exact_mod_cast left
  have hi : (a:ℤ)*N < d*t+t := by exact_mod_cast right
  rw [←Nat.cast_lt (α:=ℤ), distance,Int.natCast_natAbs,abs_lt]
  omega

private theorem boundary {N q a t : ℕ} (qp : 0<q) (room : q<N) (equal : a*N=q*t) :
    jacobiSym t N = 0 := by
  apply jacobiSym.eq_zero_iff.mpr
  refine ⟨by omega,?_⟩
  rw [Int.gcd_natCast_natCast]
  intro unit
  have cop : N.Coprime t := (show t.Coprime N from unit).symm
  have dvd : N ∣ q*t := equal ▸ dvd_mul_left N a
  exact (not_le.mpr room) (Nat.le_of_dvd qp (cop.dvd_of_dvd_mul_right dvd))

/-- The two explicit outcomes, including the strict decrease needed by a
forward table. -/
def Valid (N t : ℕ) (p : Option ℕ) : Prop :=
  match p with
  | none => jacobiSym t N=0
  | some s => s<t ∧ jacobiSym s N=jacobiSym t N

/-- Each stage enlarges the interval with a known predecessor. Only the
earlier boundary denominators must be less than N. -/
theorem predecessor_correct {N : ℕ} (one : N%8=1) (n : ℕ)
    (room : ∀ i<n, multiplier i+1<N) (t : ℕ) (cap : t≤N/4)
    (above : numerator n*N < (multiplier n+1)*t) : Valid N t (predecessor N n t) := by
  induction n with
  | zero =>
    simp only [numerator,multiplier,one_mul] at above
    exact ⟨smaller (by omega) (by omega),invariant one ⟨2,rfl⟩ 1 t⟩
  | succ n ih =>
    rw [predecessor]
    split
    · rename_i higher
      exact ih (fun i hi => room i (by omega)) higher
    split
    · rename_i eq
      exact boundary (by omega) (room n (by omega)) eq
    rename_i off
    let d := multiplier n
    let a := numerator n
    have large : 1<d := (dyadic n).1
    have below : (d+1)*t<a*N := by change (multiplier n+1)*t<numerator n*N; omega
    have strict := Nat.mul_lt_mul_of_pos_left below (show 0<d-1 by omega)
    have join : d-1+1=d := by omega
    have factor : (d-1)*(d+1)+1=d^2 := by nlinarith only [join,congrArg (fun u : ℕ => u*d) join]
    have lhs : d^2*t < (a*(d-1))*N+t := by
      rw [←factor,Nat.add_mul,one_mul]
      nlinarith only [strict]
    have rhs : (a*(d-1))*N < d^2*t+t := by
      simpa only [numerator,multiplier,Nat.add_mul,one_mul,d,a] using above
    exact ⟨smaller lhs rhs,invariant one (dyadic (n+1)).2 _ _⟩

/-- Given the sampled prefix, compute any one value through N/4. To
reconstruct a whole table, each non-sampled row can use its already computed
predecessor once. -/
def read (N n : ℕ) (samples : ℕ → ℤ) (t : ℕ) : ℤ :=
  if (multiplier n+1)*t ≤ numerator n*N then samples t
  else match predecessor N n t with
    | none => 0
    | some u => if _h : u<t then read N n samples u else 0
termination_by t

/-- Values in the sampled fraction determine the genuine Jacobi symbols
through the original quarter cutoff. -/
theorem read_correct {N : ℕ} (one : N%8=1) (n : ℕ)
    (room : ∀ i<n, multiplier i+1<N)
    (samples : ℕ → ℤ) (known : ∀ t, (multiplier n+1)*t ≤ numerator n*N → samples t=jacobiSym t N)
    (t : ℕ) (cap : t≤N/4) : read N n samples t = jacobiSym t N := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rw [read]
    split
    · exact known _ ‹_›
    rename_i later
    have good := predecessor_correct one n room t cap (by omega)
    split <;> rename_i eq
    · rw [eq] at good
      exact (show jacobiSym t N=0 from good).symm
    · rw [eq] at good
      rw [dif_pos good.1,ih _ good.1 (good.1.le.trans cap),good.2]

/-- Three concrete rational cutoffs. -/
theorem cutoffs :
    (numerator 1, multiplier 1+1) = (3,17) ∧
    (numerator 2, multiplier 2+1) = (45,257) ∧
    (numerator 3, multiplier 3+1) = (11475,65537) := by decide

theorem multiplier_eq (n : ℕ) : multiplier n = 2^(2^(n+1)) := by
  induction n with
  | zero => decide
  | succ n ih => rw [multiplier,ih,←pow_mul,←pow_succ]

set_option exponentiation.threshold 1024 in
/-- The tenth stage applies to every denominator of at least 2,048 bits
in the stated residue class. Its cutoff is bounded by exact fractions. -/
theorem full_width_room {N : ℕ} (big : 2^2047≤N) {i : ℕ} (lt : i<10) :
    multiplier i+1<N := by
  have exp : 2^(i+1)≤1024 := by
    change 2^(i+1)≤2^10
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have base : multiplier i≤2^1024 := by
    rw [multiplier_eq]
    exact Nat.pow_le_pow_right (by decide : 0<2) exp
  have sep : 2^1024+1<2^2047 := by decide +kernel
  omega

theorem cutoff_ten :
    175091932719*(multiplier 10+1) < 10^12*numerator 10 ∧
      10^12*numerator 10 < 175091932720*(multiplier 10+1) := by decide +kernel

/-- One strict reduction and one exceptional zero, both chosen without
inspecting a factorization. -/
theorem controls :
    predecessor 1769 2 311 = some 11 ∧ jacobiSym 311 1769 = 1 ∧
      predecessor 105 1 21 = none ∧ jacobiSym 21 105 = 0 := by
  refine ⟨by decide, ?_, by decide, ?_⟩ <;> norm_num

end PrimeFactors.DyadicJacobiPrefixDescent
