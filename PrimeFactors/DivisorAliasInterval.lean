import PrimeFactors.CircularCoefficientFilter
import PrimeFactors.DivisorSum
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A factor-sum interval from multiples of the target

For each N ≥ 2 the polynomial contains all proper-divisor coefficients
from degree 2 through mN. Sampling on the complete Nth-root grid keeps
m multiples. When each multiplier is coprime to N, their sum gives a
public affine expression in the target with gain Σσ(k). The real grid has
floor(N/2)+1 distinct positions for every multiplier limit. Increasing m
relaxes the absolute reading precision while increasing the degree.

On a shorter equally spaced grid, unconstrained nonnegative coefficients
can reproduce all changes at the multiples without changing a single sample.
The indistinguishable polynomials model knowledge of the multiplier relations;
the actual divisor polynomial has additional arithmetic structure.

At N = 35 the real mean uses 35 grid positions, or 18 distinct real readings
after conjugation. Errors of at most 14 on these readings suffice to distinguish
the even sum 12. The precision bound assumes access to those readings. Direct
construction of the polynomial already enumerates its proper divisor pairs.

The final two real inequalities bound the defects of formulas associated with
an infinite divisor series. Their proofs concern the displayed algebraic
expressions. The finite DFT proof above concerns the explicitly given polynomial.
-/

namespace PrimeFactors.DivisorAliasInterval
open Finset
open ArithmeticFunction (sigma)
open scoped ComplexConjugate

/-- For n≥2 this sums the proper first coordinates of ab=n with a,b≥2. -/
noncomputable def coeff (n : ℕ) : ℤ := (sigma 1 n : ℤ) - n - 1

/-- Degree-mN input, containing every proper divisor coefficient from degree two
through mN. The grid takes N samples for every choice of multiplier limit m. -/
noncomputable def gridPolynomial (N m : ℕ) (z : ℂ) :=
  ∑ n∈Icc 2 (m*N), (coeff n : ℂ)*z^n

/-- The multiplier of the target coefficient in the averaged readings. -/
noncomputable def gain (m : ℕ) : ℕ := ∑ k∈Icc 1 m, sigma 1 k

/-- Known intercept after removing the trivial divisors from each multiple. -/
noncomputable def intercept (N m : ℕ) : ℤ :=
  (gain m:ℤ)*(N+1) - N*(∑ k∈Icc 1 m,(k:ℤ)) - m

/-- Distinct prime factors exceeding the cutoff supply all needed coprimality
conditions. This particular implication does not require the primes to differ. -/
theorem small_coprime {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (pl : m<p) (ql : m<q)
    {k : ℕ} (km : k∈Icc 1 m) : k.Coprime (p*q) := by
  have ⟨kp,kh⟩ := mem_Icc.mp km
  exact Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_of_lt_prime kp (kh.trans_lt pl) hp).symm,
    (Nat.coprime_of_lt_prime kp (kh.trans_lt ql) hq).symm⟩

/-- All m retained coefficients have the same unknown target with known
multipliers. Their total is an affine function of that target. -/
theorem multiplier_sum {N m : ℕ} (cop : ∀ k∈Icc 1 m,k.Coprime N) :
    (∑ k∈Icc 1 m, coeff (k*N)) = (gain m:ℤ)*coeff N+intercept N m := by
  have row (k : ℕ) (km : k∈Icc 1 m) : coeff (k*N) =
      ((sigma 1 k:ℕ):ℤ)*(coeff N+(N:ℤ)+1) - k*N - 1 := by
    simp only [coeff,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop k km),
      Nat.cast_mul]
    ring
  rw [sum_congr rfl row]
  simp only [sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,Nat.card_Icc,
    Nat.add_sub_cancel,gain,intercept,Nat.cast_sum]
  ring

theorem gain_pos {m : ℕ} (mp : 0<m) : 0<gain m := by
  have one : 1∈Icc 1 m := mem_Icc.mpr ⟨le_rfl,mp⟩
  have h := single_le_sum (f:=fun k => sigma 1 k) (fun _ _ => Nat.zero_le _) one
  exact (by decide +kernel : 0<sigma 1 1).trans_le h

/-- The Fourier observations on the complete Nth-root grid, with all aliases
through degree mN retained and their known multipliers combined. -/
theorem grid_dft {N m : ℕ} (size : 2≤N) (cop : ∀ k∈Icc 1 m,k.Coprime N)
    {ω : ℂ} (primitive : IsPrimitiveRoot ω N) :
    (∑ j∈range N, gridPolynomial N m (ω^j)) =
      (N:ℂ)*((gain m:ℂ)*coeff N+intercept N m) := by
  have grid := CircularCoefficientFilter.finite_filter primitive (Icc 2 (m*N))
    (fun n => (coeff n:ℂ)) 1 0
  simp only [pow_zero,one_mul,one_pow,mul_one,Nat.add_zero] at grid
  have terms : (Icc 2 (m*N)).filter (fun n => N∣n) = (Icc 1 m).image (fun k => k*N) := by
    ext n
    constructor
    · rintro h
      obtain ⟨⟨nl,nh⟩,k,rfl⟩ := (by simpa only [mem_filter,mem_Icc] using h :
        (2≤n ∧ n≤m*N) ∧ N∣n)
      have pos : 1≤k := by
        cases k with
        | zero => simp at nl
        | succ _ => omega
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨pos,Nat.le_of_mul_le_mul_right
        (by rwa [Nat.mul_comm k N]) (by omega)⟩,Nat.mul_comm ..⟩
    · rintro h
      obtain ⟨k,km,rfl⟩ := mem_image.mp h
      obtain ⟨kp,kh⟩ := mem_Icc.mp km
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by simpa using
        (size.trans (by simpa using Nat.mul_le_mul_right N kp))),
        Nat.mul_le_mul_right _ kh⟩,dvd_mul_left ..⟩
  rw [terms,sum_image (by
    intro k _ l _ h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h)] at grid
  have adjusted : (∑ k∈Icc 1 m, (coeff (k*N):ℂ))=
      (gain m:ℂ)*coeff N+intercept N m := by exact_mod_cast multiplier_sum cop
  exact grid.trans (congrArg (fun v : ℂ => (N:ℂ)*v) adjusted)

/-- Dirichlet coefficients are used in a polynomial with additive phase n. -/
noncomputable def polynomialValue (N : ℕ) (w : ℂ) := gridPolynomial N 4 w

/-- At a product of distinct primes the proper divisor coefficients have sum p+q. -/
theorem coeff_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    coeff (p*q) = (p:ℤ)+q := by
  rw [coeff,PrimeFactors.sigma_semiprime hp hq ne]
  push_cast
  ring

/-- The three extra multiples contribute known affine functions of the target. -/
theorem four_aliases {N : ℕ} (cop : ∀ k∈Icc 1 4, k.Coprime N) :
    coeff N + coeff (2*N) + coeff (3*N) + coeff (4*N) =
      15*coeff N + 5*N + 11 := by
  have aux (k : ℕ) (kl : k∈Icc 1 4) : sigma 1 (k*N)=sigma 1 k*sigma 1 N :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (cop k kl)
  have h2 := aux 2 (by decide)
  have h3 := aux 3 (by decide)
  have h4 := aux 4 (by decide)
  simp only [coeff,h2,h3,h4,show sigma 1 2=3 by decide +kernel,
    show sigma 1 3=4 by decide +kernel,show sigma 1 4=7 by decide +kernel]
  push_cast;ring

/-- The unnormalized zeroth Fourier bin sums all N readings of the degree-4N
polynomial. The formula is valid for every primitive Nth root and uses no
values of the factors of N to select samples. -/
theorem dft {N : ℕ} (size : 2≤N) (cop : ∀ k∈Icc 1 4,k.Coprime N)
    {ω : ℂ} (primitive : IsPrimitiveRoot ω N) :
    ∑ j∈range N, polynomialValue N (ω^j) = (N:ℂ)*(15*(coeff N:ℂ)+5*N+11) := by
  have gain4 : gain 4=15 := by decide +kernel
  have shift : intercept N 4=5*(N:ℤ)+11 := by
    rw [intercept,gain4,show (∑ k∈Icc (1:ℕ) 4, (k:ℤ))=10 by decide +kernel]
    push_cast
    ring
  simpa only [polynomialValue,gain4,shift,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat,Nat.cast_ofNat,add_assoc] using grid_dft (m:=4) size cop primitive

/-- For this finite control each observed real part may have a certified
absolute error of fourteen, including when all errors share a common sign. -/
theorem toy {ω : ℂ} (primitive : IsPrimitiveRoot ω 35) (Y : ℕ→ℝ)
    (enclosure : ∀ j∈range 35, |Y j-(polynomialValue 35 (ω^j)).re|≤14) :
    |((∑ j∈range 35,Y j)/35-186)/15-(12:ℝ)|≤14/15 := by
  have co : ∀ k∈Icc 1 4, k.Coprime 35 := by decide
  have calcC := dft (by decide : 2≤35) co primitive
  have val : coeff 35=12 := by decide +kernel
  have calcR := congrArg Complex.re calcC
  simp [Complex.re_sum,val] at calcR
  have e := (abs_sum_le_sum_abs (fun j => Y j-(polynomialValue 35 (ω^j)).re) (range 35)).trans
    (sum_le_sum enclosure)
  rw [sum_sub_distrib] at e
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat] at e
  rw [calcR] at e
  rw [abs_le] at e ⊢
  constructor <;> linarith only [e.1,e.2]

private theorem root_mirror {M j : ℕ} {ω : ℂ} (root : IsPrimitiveRoot ω M)
    (hn : 0<M) (jj : j≤M) : ω^(M-j)=conj (ω^j) := by
  have on := root.norm'_eq_one hn.ne'
  have nz : ω≠0 := by intro z; simp [z] at on
  apply (mul_left_inj' (pow_ne_zero j nz)).mp
  rw [←pow_add,Nat.sub_add_cancel jj,root.pow_eq_one,←Complex.inv_eq_conj (by simp [norm_pow,on])]
  exact (inv_mul_cancel₀ (pow_ne_zero j nz)).symm

private theorem phased_conjugate {N m M j s : ℕ} {ω : ℂ} (root : IsPrimitiveRoot ω M)
    (hn : 0<M) (jj : j≤M) :
    ((ω^(M-j))^s*gridPolynomial N m (ω^(M-j))).re =
      ((ω^j)^s*gridPolynomial N m (ω^j)).re := by
  have rot := root_mirror root hn jj
  have mirrored : gridPolynomial N m (conj (ω^j))=conj (gridPolynomial N m (ω^j)) := by
    simp [gridPolynomial,map_sum]
  rw [rot,mirrored,←map_pow,←map_mul,Complex.conj_re]

/-- Mirroring an index preserves its real part at every multiplier limit. -/
theorem grid_conjugate {N m j : ℕ} {ω : ℂ} (root : IsPrimitiveRoot ω N)
    (hn : 0<N) (jj : j≤N) :
    (gridPolynomial N m (ω^(N-j))).re=(gridPolynomial N m (ω^j)).re := by
  simpa only [pow_zero,one_mul] using phased_conjugate (N:=N) (m:=m) (s:=0) root hn jj

/-- Real coefficients give identical real readings at conjugate grid points. -/
theorem conjugate_reading {N j : ℕ} {ω : ℂ} (root : IsPrimitiveRoot ω N)
    (hn : 0<N) (jj : j≤N) :
    (polynomialValue N (ω^(N-j))).re=(polynomialValue N (ω^j)).re := by
  exact grid_conjugate root hn jj

private theorem mirrored_mean {N : ℕ} {T : ℕ→ℝ} {z ε : ℝ} (np : 0<N)
    (mirror : ∀ j≤N,T (N-j)=T j) (eq : (∑ j∈range N,T j)=(N:ℝ)*z) (Y : ℕ→ℝ)
    (enc : ∀ j∈range (N/2+1), |Y j-T j|≤ε) :
    |(∑ j∈range N,Y (min j (N-j)))/N-z|≤ε := by
  have full (j : ℕ) (jmem : j∈range N) : |Y (min j (N-j))-T j|≤ε := by
    have lt := mem_range.mp jmem
    by_cases low : j≤N/2
    · rw [min_eq_left (by omega : j≤N-j)]
      exact enc j (mem_range.mpr (by omega))
    · rw [min_eq_right (by omega : N-j≤j),←mirror j lt.le]
      exact enc _ (mem_range.mpr (by omega))
  have e := (abs_sum_le_sum_abs (fun j => Y (min j (N-j))-T j) (range N)).trans (sum_le_sum full)
  rw [sum_sub_distrib] at e
  simp only [sum_const,card_range,nsmul_eq_mul] at e
  have hp : 0<(N:ℝ) := by exact_mod_cast np
  rw [eq,abs_le] at e
  rw [abs_le]
  constructor
  · have l : z-ε≤(∑ j∈range N,Y (min j (N-j)))/N :=
      (le_div_iff₀ hp).mpr (by linarith only [e.1])
    linarith only [l]
  · have r : (∑ j∈range N,Y (min j (N-j)))/N≤z+ε :=
      (div_le_iff₀ hp).mpr (by linarith only [e.2])
    linarith only [r]

/-- floor(N/2)+1 real readings suffice at every degree mN. The mean error is
at most the individual error, even if all errors have the same sign. -/
theorem half_grid_error {N m : ℕ} (size : 2≤N) (cop : ∀ k∈Icc 1 m,k.Coprime N)
    {ω : ℂ} (root : IsPrimitiveRoot ω N) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range (N/2+1), |Y j-(gridPolynomial N m (ω^j)).re|≤ε) :
    |(∑ j∈range N,Y (min j (N-j)))/N -
      ((gain m:ℝ)*coeff N+intercept N m)|≤ε := by
  apply mirrored_mean (by omega) (fun j jl => grid_conjugate root (by omega) jl) _ _ enc
  simpa [Complex.re_sum] using congrArg Complex.re (grid_dft size cop root)

/-- After removing the known intercept and dividing by the gain, individual
absolute reading error ε translates to at most ε/gain in the target. -/
theorem recovered_error {N m : ℕ} (size : 2≤N) (mp : 0<m) (cop : ∀ k∈Icc 1 m,k.Coprime N)
    {ω : ℂ} (root : IsPrimitiveRoot ω N) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range (N/2+1), |Y j-(gridPolynomial N m (ω^j)).re|≤ε) :
    |((∑ j∈range N,Y (min j (N-j)))/N-intercept N m)/gain m-coeff N|≤ε/gain m := by
  have e := half_grid_error size cop root Y enc
  have gp : 0<(gain m:ℝ) := by exact_mod_cast gain_pos mp
  rw [div_sub',abs_div,abs_of_pos gp,div_le_div_iff_of_pos_right gp]
  · convert e using 2
    ring
  · exact gp.ne'

/-- The degree-308 control uses 39 real observations and has target sum 18. -/
theorem toy77_half_grid {ω : ℂ} (root : IsPrimitiveRoot ω 77) (Y : ℕ→ℝ)
    (enc : ∀ j∈range 39, |Y j-(polynomialValue 77 (ω^j)).re|≤14) :
    |((∑ j∈range 77,Y (min j (77-j)))/77-396)/15-(18:ℝ)|≤14/15 := by
  have e := recovered_error (N:=77) (m:=4) (by decide) (by decide) (by decide) root Y enc
  rw [show gain 4=15 by decide +kernel,show intercept 77 4=396 by decide +kernel,
    show coeff 77=18 by decide +kernel] at e
  exact_mod_cast e

/-- Eighteen enclosed real readings suffice for all positions of the 35-point
grid. The reconstruction uses each nonzero distinct reading twice. -/
theorem toy_half_grid {ω : ℂ} (root : IsPrimitiveRoot ω 35) (Y : ℕ→ℝ)
    (enc : ∀ j∈range 18,|Y j-(polynomialValue 35 (ω^j)).re|≤14) :
    |((∑ j∈range 35,Y (min j (35-j)))/35-186)/15-(12:ℝ)|≤14/15 := by
  apply toy root
  intro j mem
  have lt := mem_range.mp mem
  by_cases small : j≤17
  · rw [min_eq_left (by omega : j≤35-j)]
    exact enc j (mem_range.mpr (by omega))
  · rw [min_eq_right (by omega : 35-j≤j), ←conjugate_reading root (by decide) lt.le]
    exact enc (35-j) (mem_range.mpr (by omega))

/-- In the direct polynomial construction, first coordinate a runs from 2 to
floor(D/2) and its allowed second coordinates run from 2 to floor(D/a).
Each pair contributes separately at each distinct real sampling position. -/
theorem ordered_term_count (D : ℕ) :
    ((Icc 2 (D/2)).sigma (fun a => Icc 2 (D/a))).card =
      ∑ a∈Icc 2 (D/2), (D/a-1) := by
  rw [card_sigma]
  apply sum_congr rfl
  intro a _
  rw [Nat.card_Icc]
  omega

/-- Quantitative gain bounds from the divisor interpretation. Summing by the
divisor d gives exactly floor(m/d) copies of d. -/
theorem gain_accounting (m : ℕ) :
    gain m = ∑ d∈Icc 1 m,(m/d)*d ∧
    (∑ k∈Icc 1 m,k) ≤ gain m ∧ gain m≤m*m := by
  have span : Icc 1 m=Ioc 0 m := by ext t; simp [Nat.succ_le_iff]
  have row (k : ℕ) (km : k∈Icc 1 m) :
      sigma 1 k = ∑ d∈Icc 1 m, if d∣k then d else 0 := by
    rw [ArithmeticFunction.sigma_one_apply,←sum_filter]
    have kp := (mem_Icc.mp km).1
    congr 1
    ext d
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 kp,(Nat.le_of_dvd kp h.1).trans (mem_Icc.mp km).2⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  have exactGain : gain m=∑ d∈Icc 1 m,(m/d)*d := by
    rw [gain,sum_congr rfl row,sum_comm]
    apply sum_congr rfl
    intro d _
    rw [←sum_filter,span,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
    rfl
  refine ⟨exactGain,?_,?_⟩
  · apply sum_le_sum
    intro k km
    rw [ArithmeticFunction.sigma_one_apply]
    exact single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl,by have := (mem_Icc.mp km).1; omega⟩)
  · rw [exactGain]
    exact (sum_le_sum (s:=Icc 1 m) (fun d _ => Nat.div_mul_le_self m d)).trans_eq
      (by simp)

/-- Every grid shorter than N admits positive-coefficient perturbations with
identical complex readings and different values on the target multiples.
Adding either polynomial to any nonnegative baseline preserves the prescribed
affine multiplier relations: the first raises the target by two and each kN
coefficient by 2σ(k), the second changes only unconstrained coefficients.
This statement models knowledge of the multiplier relations alone. -/
theorem shorter_grid_ambiguity {N m M : ℕ} (size : 2≤N) (many : 2≤m)
    (positive : 0<M) (short : M<N) :
    ∃ P Q : Polynomial ℕ,
      (∀ d, d<2 ∨ m*N<d → P.coeff d=0 ∧ Q.coeff d=0) ∧
      (∀ k∈Icc 1 m, P.coeff (k*N)=2*sigma 1 k ∧ Q.coeff (k*N)=0) ∧
      ∀ z : ℂ, z^M=1 → P.eval₂ (Nat.castRingHom ℂ) z=Q.eval₂ (Nat.castRingHom ℂ) z := by
  let e (k : ℕ) := if k<m then k*N+M else k*N-M
  have away := Nat.not_dvd_of_pos_of_lt positive short
  have fact (k : ℕ) (km : k∈Icc 1 m) :
      (2≤e k ∧ e k≤m*N) ∧ ¬N∣e k ∧ ∀ z : ℂ, z^M=1 → z^(e k)=z^(k*N) := by
    obtain ⟨kp,kh⟩ := mem_Icc.mp km
    have base : N≤k*N := by simpa using Nat.mul_le_mul_right N kp
    by_cases lt : k<m
    · rw [show e k=k*N+M by simp [e,lt]]
      have pad := Nat.mul_le_mul_right N (show k+1≤m by omega)
      rw [Nat.add_mul,one_mul] at pad
      refine ⟨⟨by omega,by omega⟩,fun d => away ((Nat.dvd_add_right (dvd_mul_left ..)).mp d),?_⟩
      intro z hz; rw [pow_add,hz,mul_one]
    · have eq : k=m := by omega
      have tall := Nat.mul_le_mul_right N many
      rw [show e k=k*N-M by simp [e,lt],eq]
      have us : m*N-M+M=m*N := Nat.sub_add_cancel (by omega)
      refine ⟨⟨by omega,by omega⟩,fun d =>
        away ((Nat.dvd_add_right d).mp (by rw [us]; exact dvd_mul_left ..)),?_⟩
      intro z hz
      calc z^(m*N-M) = z^(m*N-M)*z^M := by rw [hz,mul_one]
           _ = z^(m*N) := by rw [←pow_add,us]
  let poly (f : ℕ→ℕ) : Polynomial ℕ :=
    ∑ k∈Icc 1 m,Polynomial.monomial (f k) (2*sigma 1 k)
  have value (f : ℕ→ℕ) (d : ℕ) :
      (poly f).coeff d=∑ k∈Icc 1 m, if f k=d then 2*sigma 1 k else 0 := by
    simp [poly,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
  refine ⟨poly (fun k => k*N),poly e,?_,?_,?_⟩
  · intro d bound
    constructor
    · rw [value]; apply sum_eq_zero
      intro k km
      have h1 := Nat.mul_le_mul_right N (mem_Icc.mp km).1
      have h2 := Nat.mul_le_mul_right N (mem_Icc.mp km).2
      simp only [one_mul] at h1
      exact if_neg (by omega)
    · rw [value]; apply sum_eq_zero
      intro k km
      have h1 := (fact k km).1
      exact if_neg (by omega)
  · intro k km
    constructor
    · rw [value,Finset.sum_eq_single k]
      · simp
      · intro t _ ne
        exact if_neg (fun h => ne (Nat.eq_of_mul_eq_mul_right (by omega) h))
      · exact fun h => (h km).elim
    · rw [value]; apply sum_eq_zero
      intro t tm
      apply if_neg
      intro he
      apply (fact t tm).2.1
      rw [he]
      exact dvd_mul_left ..
  · intro z hz
    simp only [poly,Polynomial.eval₂_finset_sum,Polynomial.eval₂_monomial]
    apply sum_congr rfl
    intro k km
    rw [(fact k km).2.2 z hz]

/-- A shorter grid can isolate the actual divisor coefficient when every
non-target position in the selected bin is known to vanish. Each observation
is the real part after multiplying the complex reading by its public phase. -/
theorem isolated_bin {N m M s : ℕ} (size : 2≤N) (mp : 0<m) (hp : 0<M)
    (bin : M∣N+s) (zero : ∀ n∈Icc 2 (m*N),M∣n+s → n≠N → coeff n=0)
    {ω : ℂ} (root : IsPrimitiveRoot ω M) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range (M/2+1), |Y j-((ω^j)^s*gridPolynomial N m (ω^j)).re|≤ε) :
    |(∑ j∈range M,Y (min j (M-j)))/M-(coeff N:ℝ)|≤ε := by
  have grid := CircularCoefficientFilter.finite_filter root (Icc 2 (m*N)) (fun n => (coeff n:ℂ)) 1 s
  simp only [one_mul,one_pow,mul_one] at grid
  have target : N∈(Icc 2 (m*N)).filter (fun n => M∣n+s) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨size,by simpa using Nat.mul_le_mul_right N mp⟩,bin⟩
  rw [sum_eq_single N (by
    intro n hn ne
    simp [zero n (mem_filter.mp hn).1 (mem_filter.mp hn).2 ne]) (fun h => (h target).elim)] at grid
  apply mirrored_mean hp (fun j jl => phased_conjugate root hp jl) _ _ enc
  simpa [gridPolynomial,Complex.re_sum] using congrArg Complex.re grid

/-- The five other entries in bin 11 modulo 24 through degree 140 have zero
proper divisor coefficient. At unit gain, 13 phase-weighted real samples
give absolute error at most the per-reading error. -/
theorem short35 {ω : ℂ} (root : IsPrimitiveRoot ω 24) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 13, |Y j-((ω^j)^13*polynomialValue 35 (ω^j)).re|≤ε) :
    |(∑ j∈range 24,Y (min j (24-j)))/24-(12:ℝ)|≤ε := by
  have bd := isolated_bin (N:=35) (m:=4) (M:=24) (s:=13) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) root Y enc
  rw [show coeff 35=12 by decide +kernel] at bd
  exact_mod_cast bd

/-- Bin 17 modulo 60 has four other entries through degree 308. All four are
prime. At unit gain, 31 phase-weighted real samples suffice. -/
theorem short77 {ω : ℂ} (root : IsPrimitiveRoot ω 60) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 31, |Y j-((ω^j)^43*polynomialValue 77 (ω^j)).re|≤ε) :
    |(∑ j∈range 60,Y (min j (60-j)))/60-(18:ℝ)|≤ε := by
  have bd := isolated_bin (N:=77) (m:=4) (M:=60) (s:=43) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) root Y enc
  rw [show coeff 77=18 by decide +kernel] at bd
  exact_mod_cast bd

/-- At 77 the opposite bin on the same 60-point grid vanishes as well. This
allows 31 ordinary, unphased real readings, multiplied by public cosine
weights of absolute value at most two. The reconstructed sum has error 2ε. -/
theorem short77_real {ω : ℂ} (root : IsPrimitiveRoot ω 60) (Y : ℕ→ℝ) {ε : ℝ}
    (enc : ∀ j∈range 31, |Y j-(polynomialValue 77 (ω^j)).re|≤ε) :
    |(∑ j∈range 60,2*((ω^(min j (60-j)))^43).re*Y (min j (60-j)))/60 - 18|≤2*ε := by
  let w (j : ℕ) := (ω^j)^43
  let h (j : ℕ) := polynomialValue 77 (ω^j)
  have second : (∑ j∈range 60, (ω^j)^17*h j)=0 := by
    have g := CircularCoefficientFilter.finite_filter root (Icc 2 (4*77))
      (fun n => (coeff n:ℂ)) 1 17
    simp only [one_mul,one_pow,mul_one] at g
    have vanish : ∀ n∈Icc 2 (4*77), 60∣n+17 → coeff n=0 := by decide +kernel
    have vz : (∑ n∈(Icc 2 (4*77)).filter (fun n => 60∣n+17), (coeff n:ℂ))=0 :=
      sum_eq_zero (fun n nm => by simp [vanish n (mem_filter.mp nm).1 (mem_filter.mp nm).2])
    rw [vz,mul_zero] at g
    exact g
  have first : (∑ j∈range 60,(w j * h j).re)=(60:ℝ)*18 := by
    have g := CircularCoefficientFilter.finite_filter root (Icc 2 (4*77))
      (fun n => (coeff n:ℂ)) 1 43
    simp only [one_mul,one_pow,mul_one] at g
    have vanish : ∀ n∈Icc 2 (4*77), 60∣n+43 → n≠77 → coeff n=0 := by decide +kernel
    have vz : (∑ n∈(Icc 2 (4*77)).filter (fun n => 60∣n+43), (coeff n:ℂ))=coeff 77 :=
      sum_eq_single 77 (fun n hn ne => by simp [vanish n (mem_filter.mp hn).1 (mem_filter.mp hn).2 ne])
        (fun h => (h (by decide)).elim)
    rw [vz,show coeff 77=18 by decide +kernel] at g
    simpa [w,h,polynomialValue,gridPolynomial,Complex.re_sum] using congrArg Complex.re g
  have on := root.norm'_eq_one (by decide)
  have sym (j : ℕ) : conj (w j) = (ω^j)^17 := by
    have oh : (ω^j)^60=1 := by rw [←pow_mul,mul_comm j,pow_mul,root.pow_eq_one,one_pow]
    have p : ((ω^j)^17)*(w j)=1 := by simpa [w,←pow_add] using oh
    have nz : w j≠0 := by
      have : ‖w j‖=1 := by simp [w,norm_pow,on]
      intro e; simp [e] at this
    apply (mul_left_inj' nz).mp
    rw [p,←Complex.inv_eq_conj (by simp [w,norm_pow,on]),inv_mul_cancel₀ nz]
  have decomp (j : ℕ) :
      2*(w j).re*(h j).re=(w j*h j).re+((ω^j)^17*h j).re := by
    rw [←sym]
    simp [Complex.mul_re]
    ring
  have weighted : (∑ j∈range 60,2*(w j).re*(h j).re)=(60:ℝ)*18 := by
    simp_rw [decomp,sum_add_distrib,first]
    have e := congrArg Complex.re second
    simp only [Complex.re_sum,Complex.zero_re] at e
    linarith only [e]
  refine mirrored_mean (by decide) (T:=fun j => 2*(w j).re*(h j).re) ?_ weighted
    (fun j => 2*(w j).re*Y j) ?_
  · intro j jl
    have z := root_mirror root (by decide) jl
    have wm : (w (60-j)).re=(w j).re := by dsimp [w]; rw [z,←map_pow,Complex.conj_re]
    have hm : (h (60-j)).re=(h j).re := by
      simpa only [pow_zero,one_mul] using
        phased_conjugate (N:=77) (m:=4) (s:=0) root (by decide) jl
    change 2*(w (60-j)).re*(h (60-j)).re = _
    rw [wm,hm]
  · intro j jm
    have norm : |(w j).re|≤1 := (Complex.abs_re_le_norm (w j)).trans_eq (by simp [w,norm_pow,on])
    rw [←mul_sub,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left norm (by norm_num)) (enc j jm)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)

/-- The infinite-series alias estimate, after normalizing by ζ(2)ζ(3),
is below the divisor sum by less than one throughout this balanced range. -/
theorem analytic_defect {p q : ℝ} (pl : 5≤p) (ord : p≤q) (bal : q≤2*p) :
    let A := (p+1-1/p^2)*(q+1-1/q^2)
    0 < (p+1)*(q+1)-A ∧ (p+1)*(q+1)-A<1 := by
  dsimp only
  have pp : 0<p := by linarith
  have qp := pp.trans_le ord
  have pq := pow_le_pow_left₀ pp.le ord 2
  have small : (q+1)/p^2+(p+1)/q^2<1 := calc
    _ ≤ (2*p+1)/p^2+(p+1)/p^2 := add_le_add (by gcongr)
      (div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos pp) pq)
    _ < 1 := by rw [←add_div,div_lt_one (sq_pos_of_pos pp)]; nlinarith [mul_nonneg (by linarith : 0≤p-5) pp.le]
  have id : (p+1)*(q+1)-(p+1-1/p^2)*(q+1-1/q^2) =
      (q+1)/p^2+(p+1)/q^2-1/(p^2*q^2) := by field_simp;ring
  rw [id]
  have tiny : 1/(p^2*q^2) ≤ (q+1)/p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left
      (show 1≤(q+1)*q^2 by nlinarith [mul_nonneg (by linarith : 0≤q-1) (sq_nonneg q),sq_nonneg (q-1)])
      (sq_nonneg p)]
  exact ⟨by linarith [div_pos (by linarith : 0<p+1) (sq_pos_of_pos qp)],
    (sub_le_self _ (by positivity)).trans_lt small⟩

/-- At the limiting residue, the squared-gcd mean is close to the sum after
a public shift. This checks the algebra of the limiting observable. -/
theorem pole_error {p q : ℝ} (pl : 8≤p) (ord : p≤q) (bal : q≤2*p) :
    |(1+p-1/p)*(1+q-1/q)-p*q+5/4-(p+q)|<1/2 := by
  have pp : 0<p := by linarith
  have qp := pp.trans_le ord
  have pq := mul_pos pp qp
  have e : (1+p-1/p)*(1+q-1/q)-p*q+5/4-(p+q)=
      9/4-(q^2+p^2)/(p*q)-(p+q-1)/(p*q) := by field_simp;ring
  have low : 2≤(q^2+p^2)/(p*q) := (le_div_iff₀ pq).2 (by nlinarith [sq_nonneg (p-q)])
  have high : (q^2+p^2)/(p*q)≤5/2 := (div_le_iff₀ pq).2 (by
    nlinarith [mul_nonneg (by linarith : 0≤2*q-p) (by linarith : 0≤2*p-q)])
  have bound : (p+q-1)/(p*q)<1/4 := (div_lt_iff₀ pq).2 (by
    nlinarith [mul_nonneg (by linarith : 0≤p-8) qp.le])
  have positive : 0≤(p+q-1)/(p*q) := div_nonneg (by linarith) pq.le
  rw [e,abs_lt]
  constructor <;> linarith only [low,high,bound,positive]

end PrimeFactors.DivisorAliasInterval
