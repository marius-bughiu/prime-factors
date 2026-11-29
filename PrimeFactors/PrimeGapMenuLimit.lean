import PrimeFactors.SumResiduePrimePairs

/-! # Finite menus of large gains for a measured sum remainder

The choice of modulus within a prescribed list may depend on the entire
product. The union below also includes the gains from proper divisors of
composite squarefree moduli.
-/

namespace PrimeFactors.PrimeGapMenuLimit
open Finset MixedPrefixSample SumResiduePrimePairs
open private PrimeFactors.SumResiduePrimePairs.member PrimeFactors.SumResiduePrimePairs.fraction_upper
  from PrimeFactors.SumResiduePrimePairs
set_option exponentiation.threshold 8192
attribute [local irreducible] upperPrimes hits pairs

/-- All pairs sharing a remainder at some member of a menu. -/
noncomputable def covered (M : Finset ℕ) := M.biUnion (hits upperPrimes)

/-- A bound for a union of moduli of any arithmetic shape. -/
theorem covered_bound {G : ℕ} (gp : 0<G) (M : Finset ℕ) (large : ∀ d∈M,G≤d) :
    (covered M).card ≤ upperPrimes.card*(M.card*(X/G)) := calc
  _ ≤ ∑ d∈M,(hits upperPrimes d).card := card_biUnion_le
  _ ≤ ∑ _d∈M,upperPrimes.card*(X/G) := sum_le_sum fun d hd =>
    (upper (gp.trans_le (large d hd))).trans
      (Nat.mul_le_mul_left _ (Nat.div_le_div_left (large d hd) gp))
  _ = _ := by simp [Nat.mul_left_comm]

private theorem budget {G K L : ℕ} (gp : 0<G) (M : Finset ℕ) (large : ∀ d∈M,G≤d)
    (count : M.card≤K) (paid : 2*L*(K*(X/G))<5*2^1009) :
    L*(covered M).card<(pairs upperPrimes).card := by
  apply PrimeFactors.SumResiduePrimePairs.fraction_upper (by have := supply; omega)
    (pairs_card _) ((covered_bound gp M large).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ count)))
  exact paid.trans_le (by have := supply; omega)

/-- Any selection from up to 2⁴⁰ large moduli, including one that inspects
every bit of the input first, succeeds on fewer than one in 2⁴⁵⁷ pairs
if success requires the factors to agree at the selected modulus. -/
theorem full_gain_menu (M : Finset ℕ) (size : M.card≤2^40) (large : ∀ m∈M,2^510≤m) :
    2^457*(covered M).card<(pairs upperPrimes).card :=
  budget (by decide +kernel) M large size (by decide +kernel)

/-- Dividing a menu entry by a short cofactor lists every sufficiently large
divisor. Extra candidates can only increase the union count. -/
noncomputable def largeDivisors (M : Finset ℕ) (G K : ℕ) :=
  M.biUnion (fun m => ((Icc 1 K).image (fun u => m/u)).filter (fun d => G≤d))

theorem largeDivisors_card (M : Finset ℕ) (G K : ℕ) :
    (largeDivisors M G K).card≤M.card*K := calc
  _ ≤ ∑ m∈M,(((Icc 1 K).image (fun u => m/u)).filter (fun d => G≤d)).card := card_biUnion_le
  _ ≤ ∑ _m∈M,K := sum_le_sum fun m _ => calc
    _ ≤ ((Icc 1 K).image (fun u => m/u)).card := card_filter_le ..
    _ ≤ (Icc 1 K).card := card_image_le
    _ = _ := by simp
  _ = _ := by simp

theorem listed {M : Finset ℕ} {G K m g : ℕ} (mem : m∈M) (gp : 0<G) (mg : G≤g)
    (mp : 0<m) (fits : m≤G*K) (div : g∣m) : g∈largeDivisors M G K := by
  have gpos := gp.trans_le mg
  have pos := Nat.div_pos (Nat.le_of_dvd mp div) gpos
  have cap := (Nat.div_le_div_left mg gp : m/g≤m/G).trans
    ((Nat.div_le_div_right fits).trans_eq (Nat.mul_div_cancel_left K gp))
  exact mem_biUnion.mpr ⟨m,mem,mem_filter.mpr ⟨mem_image.mpr
    ⟨m/g,mem_Icc.mpr ⟨pos,cap⟩,Nat.div_div_self div mp.ne'⟩,mg⟩⟩

/-- Every genuinely observed large gain, even a proper divisor of a composite
modulus, puts the actual prime pair in the counted union. -/
theorem observed_mem {M : Finset ℕ} {m p q G K : ℕ} {s : ℤ}
    (hp : p∈upperPrimes) (hq : q∈upperPrimes) (lt : p<q)
    (mem : m∈M) (gp : 0<G) (mp : 0<m) (fits : m≤G*K) (sf : Squarefree m)
    (obs : (p:ℤ)+q≡s [ZMOD (m:ℤ)]) (enough : G≤RamifiedSumResidue.gain (p*q) m s) :
    (p,q)∈covered (largeDivisors M G K) := by
  let g := RamifiedSumResidue.gain (p*q) m s
  have div := RamifiedSumResidue.gain_dvd_modulus (p*q) m s
  have gap : (g:ℤ)∣(p:ℤ)-q := by
    apply Int.natCast_dvd.mpr
    dsimp only [g]
    rw [RamifiedSumResidue.gain_eq_gap_gcd sf obs]
    apply Nat.gcd_dvd_right
  exact mem_biUnion.mpr ⟨g,listed mem gp enough mp fits div,
    PrimeFactors.SumResiduePrimePairs.member.mpr ⟨hp,hq,lt,(Nat.modEq_iff_dvd.mpr gap).symm⟩⟩

/-- For every menu of up to 2⁴⁰ moduli at most 2⁵¹¹, choose even the most
favorable modulus separately for each product. Fewer than one in 2³⁹⁶ pairs
can obtain a multiplier of at least 2⁴⁸⁰ from the squarefree sum lift. -/
theorem partial_gain_menu (M : Finset ℕ) (size : M.card≤2^40) :
    2^396*(covered (largeDivisors M (2^480) (2^31))).card<(pairs upperPrimes).card := by
  let R := largeDivisors M (2^480) (2^31)
  have large (d : ℕ) (mem : d∈R) : 2^480≤d := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp mem
    exact (mem_filter.mp h).2
  have count : R.card≤2^71 := (largeDivisors_card M _ _).trans
    ((Nat.mul_le_mul_right (2^31) size).trans_eq (by decide +kernel))
  exact budget (by decide +kernel) R large count (by decide +kernel)

end PrimeFactors.PrimeGapMenuLimit
