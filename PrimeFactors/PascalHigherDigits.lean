import PrimeFactors.PascalHarmonicLifts
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Factorial

/-! Signed Pascal differences at arbitrary precision.
Integer interval polynomials give the corrected coefficients. Canonical
base-N digits also depend on a Euclidean carry. -/
noncomputable section
namespace PrimeFactors.PascalHigherDigits

open Polynomial Finset PascalHarmonicLifts
open scoped Polynomial

/-- Each denominator in the interval appears once. -/
noncomputable def window (u v : ℕ) : ℤ[X] := ∏ i ∈ Ico u v, (X + C ((i+1 : ℕ) : ℤ))

theorem symmetric_coeff {u v r : ℕ} (size : r≤v-u) :
    (window u v).coeff r =
      ∑ t ∈ (Ico u v).powersetCard (v-u-r), ∏ i ∈ t, ((i+1 : ℕ) : ℤ) := by
  simpa only [window,Nat.card_Ico] using
    (Ico u v).prod_X_add_C_coeff (fun i => ((i+1 : ℕ) : ℤ)) (by simpa using size)

private theorem next_window {u v : ℕ} (order : u≤v) :
    window u (v+1)=window u v*(X+C ((v+1 : ℕ) : ℤ)) := prod_Ico_succ_top order _

/-- An exact interval identity, without a restriction on the prime factors. -/
theorem interval {N u v : ℕ} (pos : 0<N) (order : u≤v) :
    (window u v).eval 0*signed N v=signed N u*(window u v).eval (-(N:ℤ)) := by
  induction v,order using Nat.le_induction with
  | base => simp [window]
  | succ v h ih =>
    rw [next_window h,eval_mul,eval_mul,eval_add,eval_add,eval_X,eval_X,eval_C,eval_C,zero_add]
    linear_combination (window u v).eval 0 * recurrence pos v + ((v+1 : ℕ) - (N:ℤ))*ih

private theorem prefix_zero (k : ℕ) : (window 0 k).eval 0 = (k.factorial : ℤ) := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [next_window (Nat.zero_le k),eval_mul,ih,Nat.factorial_succ]
    simp [mul_comm]

private theorem prefix_value {N : ℕ} (pos : 0<N) (k : ℕ) :
    (k.factorial : ℤ)*signed N k=(window 0 k).eval (-(N:ℤ)) := by
  simpa only [prefix_zero,signed,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul] using
    interval pos (Nat.zero_le k)

/-- Both prefixes use the common denominator v!. -/
noncomputable def difference (u v : ℕ) : ℤ[X] :=
  window 0 v - C (((v.factorial/u.factorial : ℕ)) : ℤ) * window 0 u

private theorem ratio {u v : ℕ} (order : u≤v) :
    (((v.factorial/u.factorial : ℕ)) : ℤ)*(u.factorial : ℤ) = (v.factorial : ℤ) := by
  exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial order)

theorem exact_difference {N u v : ℕ} (pos : 0<N) (order : u≤v) :
    (v.factorial : ℤ)*(signed N v-signed N u)=(difference u v).eval (-(N:ℤ)) := by
  rw [difference,eval_sub,eval_mul,eval_C,←prefix_value pos,←prefix_value pos,←mul_assoc,ratio order,mul_sub]

/-- Successive scaled remainders after stripping the constant term. -/
noncomputable def tail (F : ℤ[X]) : ℕ → ℤ[X]
  | 0 => F
  | i+1 => (tail F i).divX

private theorem tail_coeff (F : ℤ[X]) (i j : ℕ) : (tail F i).coeff j=F.coeff (j+i) := by
  induction i generalizing j with
  | zero => simp [tail]
  | succ i ih => rw [tail,coeff_divX,ih];congr 1;omega

noncomputable def layer (F : ℤ[X]) (N : ℤ) (i : ℕ) := (-1 : ℤ)^i*(tail F i).eval (-N)

noncomputable def term (F : ℤ[X]) (i : ℕ) := (-1 : ℤ)^i*F.coeff i

private theorem layer_step (F : ℤ[X]) (N : ℤ) (i : ℕ) :
    layer F N i=term F i+N*layer F N (i+1) := by
  have eq := congrArg (eval (-N)) (divX_mul_X_add (tail F i))
  simp only [eval_add,eval_mul,eval_X,eval_C,tail_coeff,zero_add] at eq
  unfold layer term
  rw [tail,pow_succ,←eq]
  ring

/-- Correcting by the actual lower coefficients leaves precisely the next
symmetric coefficient, times its sign, modulo N. -/
theorem expansion (F : ℤ[X]) (N : ℤ) (r : ℕ) :
    F.eval (-N)=(∑ j ∈ range r, N^j*term F j)+N^r*layer F N r := by
  induction r with
  | zero => simp [layer,tail]
  | succ r ih =>
    rw [ih,layer_step F N r,sum_range_succ,pow_succ]
    ring

private theorem prefix_bound (k i : ℕ) :
    0≤(window 0 k).coeff i ∧ (window 0 k).coeff i≤((k+1).factorial : ℤ) := by
  induction k generalizing i with
  | zero => simp [window,coeff_one];split <;> decide
  | succ k ih =>
    rw [next_window (Nat.zero_le k),mul_add,coeff_add,coeff_mul_C]
    have cap : (((k+1+1).factorial : ℕ):ℤ)=((k+1:ℕ):ℤ)*((k+1).factorial:ℤ)+((k+1).factorial:ℤ) := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one];ring
    rw [cap]
    have term_bound := mul_le_mul_of_nonneg_right (ih i).2 (Int.natCast_nonneg (k+1))
    have term_lo := mul_nonneg (ih i).1 (Int.natCast_nonneg (k+1))
    cases i with
    | zero => rw [coeff_mul_X_zero];constructor <;> linarith [Int.natCast_nonneg (k+1).factorial]
    | succ i => rw [coeff_mul_X];constructor <;> linarith [(ih i).1,(ih i).2]

theorem coefficient_bound {u v : ℕ} (order : u≤v) (i : ℕ) :
    |term (difference u v) i| ≤ ((v+1).factorial : ℤ) := by
  obtain ⟨ul,uh⟩:=prefix_bound u i
  obtain ⟨vl,vh⟩:=prefix_bound v i
  let R : ℤ := (v.factorial/u.factorial:ℕ)
  have Rlo : 0≤R := Int.natCast_nonneg _
  have top : R*((u+1).factorial:ℤ)≤((v+1).factorial:ℤ) := by
    have ratio_eq := ratio order
    change R*(u.factorial:ℤ)=(v.factorial:ℤ) at ratio_eq
    simp only [Nat.factorial_succ,Nat.cast_mul]
    rw [← mul_left_comm,ratio_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ order) (Int.natCast_nonneg _)
  have lo := mul_nonneg Rlo ul
  have hi := (mul_le_mul_of_nonneg_left uh Rlo).trans top
  simp only [term,difference,coeff_sub,coeff_C_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  change |(window 0 v).coeff i-R*(window 0 u).coeff i|≤_
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Euclidean division also defines the digits of negative differences. -/
def digit (A N : ℤ) (i : ℕ) := (A/N^i)%N

noncomputable def carry (F : ℤ[X]) (A D N : ℤ) (i : ℕ) := layer F N i-D*(A/N^i)

theorem digit_step (F : ℤ[X]) (A D : ℤ) {N : ℤ} (pos : 0<N) (i : ℕ) :
    D*digit A N i = term F i - carry F A D N i + N*carry F A D N (i+1) := by
  have split := Int.emod_add_ediv (A/N^i) N
  rw [Int.ediv_ediv_eq_ediv_mul _ (pow_nonneg pos.le i),←pow_succ] at split
  unfold carry digit
  rw [layer_step F N i]
  linear_combination D*split

/-- If all signed coefficients fit strictly inside one radix, the entire
carry sequence stays in [0,D], independently of the number of digits. -/
theorem carry_bounds (F : ℤ[X]) {A D N : ℤ} (pos : 0<N) (dp : 0≤D)
    (rep : D*A=F.eval (-N)) (small : ∀ i, |term F i|<N) (i : ℕ) :
    0≤carry F A D N i ∧ carry F A D N i≤D := by
  induction i with
  | zero => simp [carry,layer,tail,←rep,dp]
  | succ i ih =>
    have step := digit_step F A D pos i
    have dlo : 0≤digit A N i := Int.emod_nonneg _ pos.ne'
    have dhi : digit A N i≤N-1 := by have := Int.emod_lt_of_pos (A/N^i) pos;unfold digit;omega
    have low := mul_nonneg dp dlo
    have high := mul_le_mul_of_nonneg_left dhi dp
    obtain ⟨a,b⟩:=abs_lt.mp (small i)
    constructor
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show carry F A D N (i+1)≤ -1 by omega) pos.le
      linarith
    · by_contra! h
      have hh := mul_le_mul_of_nonneg_left (show D+1≤carry F A D N (i+1) by omega) pos.le
      linarith

/-- At every requested precision, removing the *polynomial* lower terms
separates the next elementary symmetric coefficient from the higher ones. -/
theorem corrected {N u v : ℕ} (pos : 0<N) (order : u≤v) (r : ℕ) :
    let F:=difference u v
    let A:=signed N v-signed N u
    ((v.factorial:ℤ)*A-∑ j ∈ range r, (N:ℤ)^j*term F j)/(N:ℤ)^r ≡ term F r [ZMOD N] := by
  dsimp only
  rw [exact_difference pos order,expansion (difference u v) (N:ℤ) r,
    add_sub_cancel_left,Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by exact_mod_cast pos.ne'))]
  rw [layer_step,Int.modEq_iff_dvd]
  exact ⟨-layer (difference u v) N (r+1),by ring⟩

private theorem difference_constant {u v : ℕ} (order : u≤v) : (difference u v).coeff 0=0 := by
  rw [coeff_zero_eq_eval_zero,difference,eval_sub,eval_mul,eval_C,prefix_zero,prefix_zero,ratio order,sub_self]

/-- At third-digit precision, subtracting the first *canonical* digit
also subtracts its carry. The carry is an integer quotient known from N,
the first digit, and the two public column labels. -/
theorem third {N u v : ℕ} (pos : 0<N) (order : u≤v)
    (divides : (N:ℤ) ∣ signed N v - signed N u) :
    let F:=difference u v
    let A:=signed N v-signed N u
    let D:ℤ:=v.factorial
    let h:=(D*digit A N 1+F.coeff 1)/(N:ℤ)
    (N:ℤ)*h=D*digit A N 1+F.coeff 1 ∧
      D*digit A N 2 ≡ F.coeff 2-h [ZMOD N] := by
  dsimp only
  let F:=difference u v
  let A:=signed N v-signed N u
  let D:ℤ:=v.factorial
  have npos : (0:ℤ)<N := by exact_mod_cast pos
  have base : carry F A D N 0=0 := by
    simp [carry,layer,tail,F,A,D,←exact_difference pos order]
  have zero := digit_step F A D npos 0
  have init : digit A N 0=0 := by simpa [digit] using Int.emod_eq_zero_of_dvd divides
  have c1 : carry F A D N 1=0 := by
    rw [base,init,show term F 0=0 by simp [term,F,difference_constant order]] at zero
    exact (mul_eq_zero.mp (show (N:ℤ)*carry F A D N 1=0 by linarith)).resolve_left npos.ne'
  have one := digit_step F A D npos 1
  have two := digit_step F A D npos 2
  rw [c1] at one
  simp only [term,pow_one,neg_one_mul,sub_zero] at one
  have eq : D*digit A N 1+F.coeff 1=(N:ℤ)*carry F A D N 2 := by linarith
  change (N:ℤ)*((D*digit A N 1+F.coeff 1)/(N:ℤ))=_ ∧ D*digit A N 2 ≡ F.coeff 2-_ [ZMOD N]
  rw [eq,Int.mul_ediv_cancel_left _ npos.ne']
  refine ⟨rfl,Int.modEq_iff_dvd.mpr ⟨-carry F A D N 3,?_⟩⟩
  norm_num [term] at two
  linarith

/-- Select the carry by a public congruence when the product exceeds B₁.
The half-open interval of length D makes it unique for coprime D,N. -/
theorem carry_selection {A D N B h : ℤ} (pos : 0<N) (dp : 0<D) (lo : 0<B) (hi : B<N)
    (eq : N*h=D*digit A N 1+B) : 0<h ∧ h≤D ∧ N*h ≡ B [ZMOD D] := by
  have dlo := Int.emod_nonneg (A/N^1) pos.ne'
  have dhi := Int.emod_lt_of_pos (A/N^1) pos
  change 0≤digit A N 1 at dlo
  change digit A N 1<N at dhi
  have hh : 0<N*h := by rw [eq];linarith [mul_nonneg dp.le dlo]
  refine ⟨pos_of_mul_pos_right hh pos.le,?_,Int.modEq_iff_dvd.mpr ⟨-digit A N 1,by linarith⟩⟩
  by_contra! hgt
  have lower := mul_le_mul_of_nonneg_left (show D+1≤h by omega) pos.le
  have upper := mul_le_mul_of_nonneg_left (show digit A N 1≤N-1 by omega) dp.le
  linarith

/-- The selected carry is determined by the product residue modulo D. -/
theorem carry_unique {N M B D h k : ℤ} (cop : IsCoprime D N)
    (same : N ≡ M [ZMOD D]) (first : N*h ≡ B [ZMOD D]) (second : M*k ≡ B [ZMOD D])
    (hl : 0<h) (hu : h≤D) (kl : 0<k) (ku : k≤D) : h=k := by
  have eq := first.trans (second.symm.trans (same.mul_right k).symm)
  have cut := Int.modEq_iff_dvd.mp eq
  rw [←mul_sub] at cut
  have gap := cop.dvd_of_dvd_mul_left cut
  have z := Int.eq_zero_of_abs_lt_dvd gap (abs_lt.mpr ⟨by omega,by omega⟩)
  omega

/-- A factor exceeding every carry-adjusted coefficient can only divide a
zero digit. This statement includes digits beyond the polynomial degree. -/
theorem large_divisor {F : ℤ[X]} {A B D N p : ℤ} (np : 0<N) (dp : 0≤D)
    (cop : IsCoprime N D) (rep : D*A=F.eval (-N)) (coeff : ∀ i, |term F i|≤B)
    (pn : p∣N) (hi : B+D<p) (pN : p≤N) {i : ℕ} (hit : p∣digit A N i) :
    digit A N i=0 := by
  obtain ⟨lo,up⟩:=carry_bounds F np dp rep (fun i=>(coeff i).trans_lt (by omega)) i
  have step := digit_step F A D np i
  have target : p∣term F i-carry F A D N i := by
    have := dvd_sub (dvd_mul_of_dvd_right hit D) (dvd_mul_of_dvd_left pn (carry F A D N (i+1)))
    convert this using 1;linarith
  have ct := abs_le.mp (coeff i)
  have zero := Int.eq_zero_of_abs_lt_dvd target (abs_lt.mpr ⟨by omega,by omega⟩)
  rw [zero,zero_add] at step
  have use := cop.dvd_of_dvd_mul_left (show N∣D*digit A N i from ⟨_,step⟩)
  exact Int.eq_zero_of_dvd_of_nonneg_of_lt (Int.emod_nonneg _ np.ne') (Int.emod_lt_of_pos _ np) use

/-- Every nonzero digit is a unit if both primes exceed the explicit
coefficient-plus-carry bound. -/
theorem semiprime {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p≤q) (order : u≤v)
    (size : (v+1).factorial+v.factorial<p) (i : ℕ) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  let A:=signed (p*q) v-signed (p*q) u
  let d:=digit A ((p*q:ℕ):ℤ) i
  change d=0 ∨ d.natAbs.Coprime (p*q)
  by_cases z : d=0
  · exact Or.inl z
  have vp : v<p := by have := Nat.self_le_factorial v;omega
  have unit := Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
    (fun h => (not_le_of_gt vp) (hp.dvd_factorial.mp h))).symm,
    (hq.coprime_iff_not_dvd.mpr (fun h=>(not_le_of_gt (vp.trans_le pq)) (hq.dvd_factorial.mp h))).symm⟩
  have co : IsCoprime ((p*q : ℕ):ℤ) (v.factorial : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr unit.symm.gcd_eq_one
  have positive:=Nat.mul_pos hp.pos hq.pos
  have pp : p≤p*q := Nat.le_mul_of_pos_right _ hq.pos
  have qq : q≤p*q := Nat.le_mul_of_pos_left _ hp.pos
  have no (s : ℕ) (sd : s∣p*q) (ls : p≤s) (su : s≤p*q) : ¬s∣d.natAbs := by
    intro hit
    have h : (s:ℤ)∣d := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hit)
    exact z (large_divisor (F:=difference u v) (by exact_mod_cast positive) (Int.natCast_nonneg _) co
      (exact_difference positive order) (coefficient_bound order) (Int.natCast_dvd_natCast.mpr sd)
      (by exact_mod_cast size.trans_le ls) (by exact_mod_cast su) h)
  exact Or.inr (Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr
    (no p (dvd_mul_right _ _) le_rfl pp)).symm,
    (hq.coprime_iff_not_dvd.mpr (no q (dvd_mul_left _ _) pq qq)).symm⟩)

set_option maxRecDepth 8192 in
theorem no_split_through_169 {p q u v : ℕ} (hp : p.Prime) (hq : q.Prime)
    (width : 2^1023≤p) (pq : p≤q) (order : u≤v) (early : v≤169) (i : ℕ) :
    let d:=digit (signed (p*q) v-signed (p*q) u) (p*q) i
    d=0 ∨ d.natAbs.Coprime (p*q) := by
  have cap := Nat.add_le_add (Nat.factorial_le (Nat.succ_le_succ early)) (Nat.factorial_le early)
  exact semiprime hp hq pq order (cap.trans_lt ((by decide +kernel : (170:ℕ).factorial+(169:ℕ).factorial<2^1023).trans_le width)) i

end PrimeFactors.PascalHigherDigits
