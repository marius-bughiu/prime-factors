import PrimeFactors.QuotientStripPrimeWheel
import PrimeFactors.LeastPrimeBoundInterface

/-!
# A prime with the smaller weighted sum menu

For invertible weights, multiplication by the weights identifies the local
factor-pair sums with ordinary sums at the scaled product. The Legendre sign
therefore specifies the exact number of local residues.

The numerical transfer uses the real outside-subgroup conclusion of
Lamzouri, Li and Soundararajan, Theorem 1.1(1), as an explicit hypothesis.
Their modulus includes primes dividing the weights even to even order.
The analytic theorem and the identification of the quadratic character's
kernel using reciprocity are external to this module.
<https://arxiv.org/html/1309.3595v3#S1.SS1>
-/

namespace PrimeFactors.QuotientStripPrimeChoice
open Real Finset QuotientStripPrimeWheel

/-- Invertible weights scale both factor coordinates bijectively. -/
theorem exact_menu {m N a b : ℕ} [Fact m.Prime]
    (n0 : (N:ZMod m)≠0) (a0 : (a:ZMod m)≠0) (b0 : (b:ZMod m)≠0) :
    menu m N a b=factorSumResidues m ((a:ZMod m)*b*N) := by
  have prod0 := mul_ne_zero (mul_ne_zero a0 b0) n0
  ext z
  rw [mem_factorSumResidues_iff m prod0]
  constructor
  · intro hz
    obtain ⟨x,y,hp,hs⟩ := (mem_filter.mp hz).2
    refine ⟨a*x,b*y,?_,hs⟩
    rw [←hp]
    ring
  · rintro ⟨x,y,hp,hs⟩
    refine mem_filter.mpr ⟨mem_univ _,x/a,y/b,?_,?_⟩
    · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero a0 b0),hp]
      ring
    · simpa only [mul_div_cancel₀ _ a0,mul_div_cancel₀ _ b0] using hs

/-- A nonzero nonsquare has the smaller of the two possible menus. -/
theorem nonsquare {m N a b : ℕ} [Fact m.Prime]
    (n0 : (N:ZMod m)≠0) (a0 : (a:ZMod m)≠0) (b0 : (b:ZMod m)≠0)
    (neg : ¬IsSquare ((a:ZMod m)*b*N)) :
    (menu m N a b).card=(m-1)/2 := by
  rw [exact_menu n0 a0 b0]
  exact card_factorSumResidues_of_nonsquare m _ (mul_ne_zero (mul_ne_zero a0 b0) n0) neg


/-- The Legendre symbol of the public scaled product gives the exact menu
cardinality for either sign at an odd prime away from that product. -/
theorem sign_count {m N a b : ℕ} [Fact m.Prime] (odd : m≠2) (unit : ¬m∣a*b*N) :
    (legendreSym m (a*b*N:ℕ) = -1 → (menu m N a b).card=(m-1)/2) ∧
    (legendreSym m (a*b*N:ℕ) = 1 → (menu m N a b).card=(m+1)/2) := by
  have nonzero : ((a*b*N:ℕ):ZMod m)≠0 := mt (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp unit
  have prod0 := nonzero
  push_cast at prod0
  have ab0 := (mul_ne_zero_iff.mp prod0).1
  have a0 := (mul_ne_zero_iff.mp ab0).1
  have b0 := (mul_ne_zero_iff.mp ab0).2
  have n0 := (mul_ne_zero_iff.mp prod0).2
  rw [exact_menu n0 a0 b0]
  constructor
  · intro negative
    apply card_factorSumResidues_of_nonsquare m _ prod0
    simpa only [Nat.cast_mul] using (legendreSym.eq_neg_one_iff' m).mp negative
  · intro positive
    apply card_factorSumResidues_of_square m odd _ prod0
    simpa only [Nat.cast_mul] using (legendreSym.eq_one_iff' m nonzero).mp positive

/-- A prime occurring once in the input product still occurs to odd
multiplicity after scaling by smaller positive weights. -/
theorem input_nonsquare {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime) (distinct : p≠q)
    (ap : 0<a) (bp : 0<b) (a_small : a<p) (b_small : b<p) :
    ¬IsSquare (a*b*(p*q)) := by
  rintro ⟨t,eq⟩
  have divides : p∣t*t := eq ▸ (show p∣a*b*(p*q) from dvd_mul_of_dvd_right (dvd_mul_right p q) _)
  obtain ⟨s,rfl⟩ := (pp.dvd_mul.mp divides).elim id id
  have reduced : a*b*q=p*(s*s) := Nat.eq_of_mul_eq_mul_left pp.pos (by nlinarith only [eq])
  have again : p∣a*b*q := ⟨s*s,reduced⟩
  rcases pp.dvd_mul.mp again with weights|factor
  · rcases pp.dvd_mul.mp weights with small|small
    · exact (Nat.not_dvd_of_pos_of_lt ap a_small) small
    · exact (Nat.not_dvd_of_pos_of_lt bp b_small) small
  · exact distinct ((Nat.prime_dvd_prime_iff_eq pp qp).mp factor)

/-- The nonnegative correction in Theorem 1.1(1) with A supplied separately.
Its published definition makes A nonnegative. -/
noncomputable def correction (M : ℕ) (A : ℝ) : ℝ :=
  max 0 (2*log (log M)+3+2*(M.primeFactors.card:ℝ)*log (log M)^2/log M-2*A)

set_option exponentiation.threshold 4096

private theorem weight_primes {x : ℕ} (pos : 0<x) (size : x≤2^686) : x.primeFactors.card≤96 := by
  by_cases one : x=1
  · simp [one]
  let t := x.minFac
  have prime : t.Prime := Nat.minFac_prime one
  obtain ⟨y,eq⟩ := Nat.minFac_dvd x
  have yp : 0<y := by
    apply Nat.pos_of_ne_zero
    intro yz
    exact pos.ne' (by simpa only [yz,mul_zero] using eq)
  have cap : y≤2^685 := by
    have min := Nat.mul_le_mul_right y prime.two_le
    rw [←eq] at min
    omega
  have limit := QuotientStripCoverDiscriminants.distinct_primes_685 yp cap
  change x=t*y at eq
  rw [eq,Nat.primeFactors_mul prime.ne_zero yp.ne',prime.primeFactors]
  exact (card_union_le _ _).trans (by simp only [card_singleton]; omega)

private theorem input_data {a b p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ap : 0<a) (bp : 0<b) (ac : a≤2^343) (bc : b≤2^343)
    (low : 2^2046≤p*q) (high : p*q<2^2048) :
    let M := 8*(a*b)*(p*q)
    2^2049≤M ∧ M<2^2737 ∧ M.primeFactors.card≤99 := by
  have abpos := Nat.mul_pos ap bp
  have abcap : a*b≤2^686 := (Nat.mul_le_mul ac bc).trans (by decide +kernel)
  have lower := Nat.mul_le_mul (show 8≤8*(a*b) by omega) low
  have upper := Nat.mul_lt_mul_of_le_of_lt (Nat.mul_le_mul_left 8 abcap) high (by decide +kernel)
  refine ⟨(by decide +kernel : 2^2049≤8*2^2046).trans lower,
    upper.trans_le (by decide +kernel),?_⟩
  have eight : (8:ℕ).primeFactors.card=1 := by
    change ((2:ℕ)^3).primeFactors.card=1
    rw [Nat.primeFactors_pow _ (by decide),Nat.prime_two.primeFactors,card_singleton]
  have ab := weight_primes abpos abcap
  rw [Nat.primeFactors_mul (by positivity) (Nat.mul_pos pp.pos qp.pos).ne',
    Nat.primeFactors_mul (by decide) abpos.ne',Nat.primeFactors_mul pp.ne_zero qp.ne_zero,
    pp.primeFactors,qp.primeFactors]
  apply (card_union_le _ _).trans
  have left := card_union_le (8:ℕ).primeFactors (a*b).primeFactors
  have right := card_union_le ({p}:Finset ℕ) {q}
  simp only [card_singleton] at right
  omega

/-- On the full-size modulus, the LLS correction puts the real least-prime
bound below 3.7 million. Only the size and the prime divisor count enter. -/
theorem numeric {M : ℕ} (lo : 2^2049≤M) (hi : M<2^2737) (divisors : M.primeFactors.card≤99)
    {A : ℝ} (ap : 0≤A) : (log M+correction M A)^2<3700000 := by
  have mp : 0<M := (by positivity : 0<(2:ℕ)^2049).trans_le lo
  have bot := Real.log_le_log (by positivity : (0:ℝ)<2^2049) (by exact_mod_cast lo : (2:ℝ)^2049≤M)
  have top := Real.log_lt_log (by exact_mod_cast mp : 0<(M:ℝ)) (by exact_mod_cast hi : (M:ℝ)<2^2737)
  rw [Real.log_pow] at bot top
  norm_num only [Nat.cast_ofNat] at bot top
  have l : (1420:ℝ)<log M := by linarith only [bot,Real.log_two_gt_d9]
  have h : log M<(1897.15:ℝ) := by linarith only [top,Real.log_two_lt_d9]
  have d0 : 0≤log (log M) := Real.log_nonneg (by linarith)
  have t : log M<(2:ℝ)^11 := by linarith only [h]
  have d := Real.log_lt_log (by linarith only [l] : 0<log M) t
  rw [Real.log_pow] at d
  norm_num only [Nat.cast_ofNat] at d
  have du : log (log M)<7.626 := by linarith only [d,Real.log_two_lt_d9]
  have omega99 : (M.primeFactors.card:ℝ)≤99 := by exact_mod_cast divisors
  have sq := pow_le_pow_left₀ d0 du.le 2
  have num := mul_le_mul omega99 sq (sq_nonneg _) (by norm_num : (0:ℝ)≤99)
  have fraction : 2*(M.primeFactors.card:ℝ)*log (log M)^2/log M < 8.11 :=
    (div_lt_iff₀ (by linarith only [l])).mpr (by linarith only [num,l])
  have bounded : correction M A<26.37 := max_lt (by norm_num) (by linarith only [fraction,du,ap])
  have positive : 0≤log M+correction M A := add_nonneg (by linarith only [l]) (le_max_left _ _)
  exact (pow_lt_pow_left₀ (by linarith only [h,bounded] : log M+correction M A<1923.52)
    positive (by decide : (2:ℕ)≠0)).trans (by norm_num)

/-- Convert the analytic premise for the full modulus to an integer bound
valid for every proper subgroup of its units. The finite result returns
a prime coprime to the entire modulus. -/
theorem full_size {p q a b : ℕ} (pp : p.Prime) (qp : q.Prime)
    (ap : 0<a) (bp : 0<b) (ac : a≤2^343) (bc : b≤2^343)
    (low : 2^2046≤p*q) (high : p*q<2^2048) {A : ℝ} (a0 : 0≤A)
    (least : LeastPrimeBoundInterface.RealOutside (8*(a*b)*(p*q))
      ((log (8*(a*b)*(p*q):ℕ)+correction (8*(a*b)*(p*q)) A)^2)) :
    SmallPrimeOutside (8*(a*b)*(p*q)) 3699999 := by
  obtain ⟨lo,hi,divisors⟩ := input_data pp qp ap bp ac bc low high
  intro H proper
  obtain ⟨ℓ,prime,cop,miss,bound⟩ := least H proper
  have ceiling := bound.trans_lt (numeric lo hi divisors a0)
  have short : ℓ<3700000 := by exact_mod_cast ceiling
  exact ⟨ℓ,prime,by omega,cop,miss⟩

end PrimeFactors.QuotientStripPrimeChoice
