import PrimeFactors.DivisorGridControls

/-!
# Recovering a coefficient from two Fourier bins with shared divisor sums

At period 120 the residues 18 and 92 of the degree-1292 divisor polynomial
share two unresolved divisor sums. Their integer linear combination cancels
both. A single real projection at each of 61 representatives of conjugate
pairs measures that combination. The noise estimate below assumes an error
bound on each reading. It leaves the cost of obtaining the readings open.
-/

namespace PrimeFactors.CoupledDivisorBin
open Finset DivisorAliasInterval DivisorGridControls
open ArithmeticFunction (sigma)

/-- Integer sum returned by the exact phased grid mean. -/
noncomputable def mass (N M s : ℕ) : ℤ := ∑ n∈bin N 4 M s,coeff n

private theorem split_mass (N M s : ℕ) (U : Finset ℕ) (sub : U⊆bin N 4 M s) :
    mass N M s=(∑ n∈U,coeff n)+(∑ n∈(bin N 4 M s)\U,coeff n) := by
  rw [mass,add_comm,sum_sdiff sub]

/-- Resolve only the public wheel multiplier. No sigma value for t is used. -/
private theorem wheel (h t : ℕ) (cop : h.Coprime t) :
    coeff (h*t)=((sigma 1 h:ℕ):ℤ)*(sigma 1 t:ℕ)-(h*t:ℕ)-1 := by
  simp only [coeff,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,Nat.cast_mul]

theorem mass18 :
    mass 323 120 102=3286+12*(sigma 1 143:ℕ)+12*(sigma 1 203:ℕ) := by
  let U : Finset ℕ := {858,1218}
  rw [split_mass _ _ _ U (by decide +kernel),
    show (∑ n∈(bin 323 4 120 102)\U,coeff n)=5364 by decide +kernel]
  rw [show U = {858, 1218} by rfl, sum_pair (by decide : (858 : ℕ) ≠ 1218)]
  rw [show (858:ℕ)=6*143 by decide,show (1218:ℕ)=6*203 by decide,
    wheel 6 143 (by decide),wheel 6 203 (by decide),show sigma 1 6=12 by decide +kernel]
  push_cast;ring

theorem mass92 :
    mass 323 120 28=1071+7*(sigma 1 143:ℕ)+7*(sigma 1 203:ℕ)+7*(sigma 1 323:ℕ) := by
  let U : Finset ℕ := {572,812,1292}
  rw [split_mass _ _ _ U (by decide +kernel),
    show (∑ n∈(bin 323 4 120 28)\U,coeff n)=3750 by decide +kernel]
  rw [show U = insert 572 {812, 1292} by rfl,
    sum_insert (by decide : (572 : ℕ) ∉ ({812, 1292} : Finset ℕ)),
    sum_pair (by decide : (812 : ℕ) ≠ 1292)]
  rw [show (572:ℕ)=4*143 by decide,show (812:ℕ)=4*203 by decide,
    show (1292:ℕ)=4*323 by decide,wheel 4 143 (by decide),wheel 4 203 (by decide),
    wheel 4 323 (by decide),show sigma 1 4=7 by decide +kernel]
  push_cast;ring

/-- The same equality holds for all values of the two shared nuisance variables. -/
theorem cancel (x y S : ℤ) :
    12*(1071+7*x+7*y+7*(S+324))-7*(3286+12*x+12*y)=17066+84*S := by ring

theorem weighted_bins : 12*mass 323 120 28-7*mass 323 120 102=17066+84*coeff 323 := by
  rw [mass18,mass92,coeff]; ring

/-- The period-165 single-bin control on 323 has gain four. -/
theorem single323 : mass 323 165 21 = 4339 + 4 * coeff 323 := by
  let U : Finset ℕ := {969}
  rw [split_mass _ _ _ U (by decide +kernel),
    show (∑ n ∈ (bin 323 4 165 21) \ U, coeff n) = 4013 by decide +kernel,
    show U = {969} by rfl, sum_singleton, show (969 : ℕ) = 3 * 323 by decide,
    wheel 3 323 (by decide), show sigma 1 3 = 4 by decide +kernel, coeff]
  push_cast
  ring

/-- At 221 the common unknown is the divisor sum of 407. -/
theorem bins221 :
    mass 221 70 26 = 2472 + 3 * (sigma 1 407 : ℕ) + 7 * (sigma 1 221 : ℕ) ∧
    mass 221 70 13 = 162 + (sigma 1 407 : ℕ) := by
  constructor
  · let U : Finset ℕ := {814, 884}
    rw [split_mass _ _ _ U (by decide +kernel),
      show (∑ n ∈ (bin 221 4 70 26) \ U, coeff n) = 4172 by decide +kernel,
      show U = {814, 884} by rfl, sum_pair (by decide : (814 : ℕ) ≠ 884),
      show (814 : ℕ) = 2 * 407 by decide, show (884 : ℕ) = 4 * 221 by decide,
      wheel 2 407 (by decide), wheel 4 221 (by decide),
      show sigma 1 2 = 3 by decide +kernel, show sigma 1 4 = 7 by decide +kernel]
    push_cast
    ring
  · let U : Finset ℕ := {407}
    rw [split_mass _ _ _ U (by decide +kernel),
      show (∑ n ∈ (bin 221 4 70 13) \ U, coeff n) = 570 by decide +kernel,
      show U = {407} by rfl, sum_singleton, coeff]
    push_cast
    ring

theorem weighted221 : mass 221 70 26 - 3 * mass 221 70 13 = 3540 + 7 * coeff 221 := by
  rw [bins221.1, bins221.2, coeff]
  ring

/-- A period-95 single bin at the same target also has gain seven. -/
theorem single221 : mass 221 95 66 = 2673 + 7 * coeff 221 := by
  let U : Finset ℕ := {884}
  rw [split_mass _ _ _ U (by decide +kernel),
    show (∑ n ∈ (bin 221 4 95 66) \ U, coeff n) = 2004 by decide +kernel,
    show U = {884} by rfl, sum_singleton, show (884 : ℕ) = 4 * 221 by decide,
    wheel 4 221 (by decide), show sigma 1 4 = 7 by decide +kernel, coeff]
  push_cast
  ring

/-- The matched complex measurements supply the integer sum of proper coefficients. -/
private theorem re_mass {N M s : ℕ} (mp : 0<M) {ω : ℂ} (root : IsPrimitiveRoot ω M) :
    (∑ j∈range M, ((ω^j)^s*polynomialValue N (ω^j)).re)=(M:ℝ)*(mass N M s:ℝ) := by
  have g := (div_eq_iff (by exact_mod_cast mp.ne' : (M:ℂ)≠0)).mp
    (exact_bin (N:=N) (m:=4) (s:=s) mp root)
  rw [←Int.cast_sum,mul_comm] at g
  simpa only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,mass,polynomialValue] using congrArg Complex.re g

/-- A single product-dependent public linear projection per conjugate pair,
normalized to operator norm at most one, suffices for these two bins. -/
noncomputable def projection (ω : ℂ) (j : ℕ) (z : ℂ) : ℝ :=
  (12*((ω^j)^28*z).re-7*((ω^j)^102*z).re)/19

/-- Apply the integer offset and gain after mirroring the 61 real readings. -/
noncomputable def estimate (Y : ℕ → ℝ) : ℝ :=
  (19 * ((∑ j ∈ range 120, Y (min j (120-j))) / 120) - 17066) / 84

theorem stable_projection (ω : ℂ) (unit : ‖ω‖=1) (j : ℕ) (z w : ℂ) :
    |projection ω j z-projection ω j w|≤‖z-w‖ := by
  have bd (e : ℕ) : |((ω^j)^e*z).re-((ω^j)^e*w).re|≤‖z-w‖ := by
    rw [←Complex.sub_re,←mul_sub]
    exact (Complex.abs_re_le_norm _).trans_eq (by simp [norm_mul,norm_pow,unit])
  have b := abs_le.mp (bd 28)
  have c := abs_le.mp (bd 102)
  rw [projection,projection,abs_le]
  constructor <;> linarith only [b.1,b.2,c.1,c.2]

theorem projected {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Y : ℕ→ℝ) {ε : ℝ}
    (read : ∀ j∈range 61,|Y j-projection ω j (polynomialValue 323 (ω^j))|≤ε) :
    |estimate Y - (coeff 323:ℝ)|≤19*ε/84 := by
  let F (j : ℕ) := projection ω j (polynomialValue 323 (ω^j))
  have eq : (∑ j∈range 120,F j)=(120:ℝ)*((17066+84*(coeff 323:ℝ))/19) := by
    have c : (12:ℝ)*(mass 323 120 28:ℝ)-7*(mass 323 120 102:ℝ)=17066+84*(coeff 323:ℝ) := by
      exact_mod_cast weighted_bins
    simp only [F, projection, ←sum_div, sum_sub_distrib, ←mul_sum,
      re_mass (by decide : 0<120) root, Nat.cast_ofNat]
    linarith only [c]
  have mirror (j : ℕ) (lo : j≤120) : F (120-j)=F j := by
    simp only [F,projection,polynomialValue,phased_conjugate root (by decide) lo]
  have h := abs_le.mp (mirrored_mean (by decide : 0<120) mirror eq Y read)
  rw [estimate, abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem raw {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Z : ℕ→ℂ) {ε : ℝ}
    (read : ∀ j∈range 61, ‖Z j-polynomialValue 323 (ω^j)‖≤ε) :
    |estimate (fun j => projection ω j (Z j)) - (coeff 323:ℝ)|≤19*ε/84 := by
  apply projected root (fun j => projection ω j (Z j))
  intro j jm
  exact (stable_projection ω (root.norm'_eq_one (by decide)) j ..).trans (read j jm)

/-- Decode the nearest even sum and then solve the quadratic with product 323. -/
noncomputable def decodedSigma (Y : ℕ → ℝ) : ℕ :=
  324 + 2 * ⌊(estimate Y + 1) / 2⌋₊

/-- Unit-width nearest-even recovery tolerates four units of error per reading. -/
theorem recover {ω : ℂ} (root : IsPrimitiveRoot ω 120) (Y : ℕ → ℝ)
    (read : ∀ j ∈ range 61, |Y j - projection ω j (polynomialValue 323 (ω^j))| ≤ 4) :
    recoverFromSigma 323 (decodedSigma Y) = (17, 19) ∧
      Nat.Prime 17 ∧ Nat.Prime 19 ∧ (17 : ℕ) < 19 ∧ 17 * 19 = (323 : ℕ) := by
  have trueSum : coeff 323 = 36 := by
    exact coeff_semiprime (p := 17) (q := 19) (by decide) (by decide) (by decide)
  have close := projected root Y read
  rw [trueSum] at close
  have sides := abs_le.mp close
  have rounded : ⌊(estimate Y + 1) / 2⌋₊ = 18 := by
    apply (Nat.floor_eq_iff' (by decide : (18 : ℕ) ≠ 0)).mpr
    norm_num at sides ⊢
    constructor <;> linarith only [sides.1, sides.2]
  rw [decodedSigma, rounded]
  decide +kernel

end PrimeFactors.CoupledDivisorBin
