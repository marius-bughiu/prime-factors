import PrimeFactors.TiltedTraceScale
import PrimeFactors.SeparatedProthExample

/-! A deliberately constructed 2,048-bit input on whose true row all
directions in the tilted box share the same 32 selected prime divisors.
This concerns constraints on the weights, not the difficulty of factoring
the example by other means. -/
namespace PrimeFactors.TiltedDirection
open TiltedTraceBand

/-- Two public row constraints determine a single lattice. -/
theorem lane {a t j m N s : ℤ} (cop : IsCoprime 12 m) (unit : IsCoprime (12*m) N)
    (sm : m ∣ N*s-j^2) (st : 12 ∣ N*s+1)
    (tm : m ∣ t*N-a*j^2) (tt : 12 ∣ a+t*N) : 12*m ∣ t-a*s := by
  apply unit.dvd_of_dvd_mul_left
  apply cop.mul_dvd
  · obtain ⟨x,hx⟩ := tt
    obtain ⟨y,hy⟩ := st
    exact ⟨x-a*y, by linear_combination hx - a*hy⟩
  · obtain ⟨x,hx⟩ := tm
    obtain ⟨y,hy⟩ := sm
    exact ⟨x-a*y, by linear_combination hx - a*hy⟩

/-- If the slope equals 1+cR modulo Rd, the integer t-a is a multiple
of R. A box narrower than this spacing forces t=a, hence d divides a. -/
theorem rigid {a t P S A E D R d c : ℤ} (rp : 0 < R) (pp : 0 < P)
    (cop : IsCoprime d c) (low : 0 ≤ P-S) (gap : P-S ≤ D)
    (price : A*D+E < P*R) (ap : 0 < a) (ac : a ≤ A)
    (err : |P*t-S*a| ≤ E) (row : R*d ∣ t-a*(1+c*R)) :
    t=a ∧ d ∣ a := by
  obtain ⟨z,hz⟩ := row
  have id : t-a = R*(d*z+c*a) := by linear_combination hz
  have upper : |P*(t-a)| < P*R := by
    rw [show P*(t-a)=(P*t-S*a)-a*(P-S) by ring]
    apply lt_of_le_of_lt (abs_sub ..)
    rw [abs_mul, abs_of_pos ap, abs_of_nonneg low]
    have h := mul_le_mul ac gap low (ap.le.trans ac)
    linarith only [price,err,h]
  rw [abs_mul, abs_of_pos pp] at upper
  have small := lt_of_mul_lt_mul_left upper pp.le
  have eq : t-a = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show R ∣ t-a from ⟨_,id⟩)
    have cast : ((t-a).natAbs:ℤ) < (R.natAbs:ℤ) := by
      rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos rp]
      exact small
    exact_mod_cast cast
  rw [eq] at id
  have zero := (mul_eq_zero.mp id.symm).resolve_left rp.ne'
  exact ⟨sub_eq_zero.mp eq,cop.dvd_of_dvd_mul_left ⟨-z,by linear_combination zero⟩⟩

set_option exponentiation.threshold 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

abbrev p := SeparatedProthExample.p
def q : ℕ := 179769313486231590772930519064650214141406233558473767494713183074432452548672076698778524389783562216366569542136495758686874758503263960858701935822463890777277083760671238548809132873879759832827847262920037064758609825831250441638818663583968023362603321492103910284971291202624720478039402826611942512863
def N := p*q
def j := p%modulus
def d : ℕ := 1886245951569967144731633495722188457026148617277258183808277
def R : ℕ := 12*(modulus/d)
def slope : ℕ := 1+2*R
def cap : ℕ := 2^1024
def slack : ℕ := cap*(12*modulus)/(cutoff+1)
abbrev root := Nat.sqrt N

private def z : ℕ := 150350957056145965743219722928241263042644405339172461460027077203239499285122494497989000015175336619700266030059402359573568804622166433332565024021643990084706445021488241746110105185944618936201467482713256619583986593596638085316695349962282136258010260923777252173124037088453578440855653149562040703906
private def cube : ℕ := 95655758853100850266186525902137932534111558825670163308591955300946895496161047889028088343996341331694885865208801689130568643007755587750393882573125973384487541018220408200889113151100014926599101096778809853836499260420200827522661230813225593652299489199403447465804708027347518789118825490686180259430

/-- The chosen companion prime has a certified partial order 3^325. -/
theorem q_prime : q.Prime := by
  have third : (z : ZMod q)^(3^324 : ℕ) = (cube : ZMod q) := by
    unfold q z cube
    reduce_mod_char
  apply prime_of_partial_order_cover (z : ZMod q) (F:=3^325)
    (by decide +kernel) (by positivity) (by decide +kernel) (ps:=[3])
  · simpa only [mul_one] using Covers.cons (n:=1) 325 Nat.prime_three covers_one
  · rw [show (3:ℕ)^325 = 3^324*3 by decide +kernel, pow_mul, third]
    decide +kernel
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rw [show (3:ℕ)^325/3 = 3^324 by decide +kernel, third]
    decide +kernel

/-- Both primes are supplied when constructing the example. The slope
satisfies the actual pair of congruences on the true unit row j. -/
theorem example_row :
    p.Prime ∧ q.Prime ∧ 2^1023 ≤ p ∧ p < q ∧ q < cap ∧ 2^2047 ≤ N ∧ N < 2^2048 ∧
    N.Coprime (12*modulus) ∧ j.Coprime modulus ∧ j < modulus ∧
    N*slope ≡ j^2 [MOD modulus] ∧ 12 ∣ N*slope+1 := by
  exact ⟨SeparatedProthExample.p_prime,q_prime,by decide +kernel⟩

private theorem root_bounds : 0 ≤ (cap:ℤ)-root ∧ (cap:ℤ)-root ≤ cap-(4*cap/5:ℕ) := by
  have lower : 4*cap/5 ≤ root := Nat.le_sqrt.mpr (by decide +kernel)
  have upper : root < cap := Nat.sqrt_lt.mpr (by decide +kernel)
  omega

/-- All directions satisfying the two required congruences, even in a box
enlarged by a factor of 46 in each coordinate, have the same slope and
carry every prime in d. No choice of convergent is assumed. -/
theorem forced {a t : ℤ} (ap : 0 < a) (ac : a ≤ 46*(cutoff:ℤ))
    (err : |(cap:ℤ)*t-root*a| ≤ 46*(slack:ℤ))
    (tm : (modulus:ℤ) ∣ t*N-a*(j:ℤ)^2) (tt : 12 ∣ a+t*(N:ℤ)) :
    t=a ∧ (d:ℤ) ∣ a := by
  have cop : IsCoprime 12 (modulus:ℤ) := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (by decide +kernel : Nat.Coprime 12 modulus))
  have unit : IsCoprime (12*(modulus:ℤ)) N := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (by decide +kernel : Nat.Coprime (12*modulus) N))
  have cd : IsCoprime (d:ℤ) 2 := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr (by decide +kernel : Nat.Coprime d 2))
  have line := lane (s:=(slope:ℤ)) cop unit (by decide +kernel) (by decide +kernel) tm tt
  rw [show 12*(modulus:ℤ)=R*(d:ℤ) by decide +kernel,
      show (slope:ℤ)=1+2*(R:ℤ) by decide +kernel] at line
  exact rigid (by decide +kernel) (by decide +kernel) cd root_bounds.1 root_bounds.2
    (by decide +kernel) ap ac err line

/-- The box is nonempty even at the original size. The specific pair d,d
also meets the exact continued-fraction residual bound. -/
theorem attained :
    0 < d ∧ d ≤ cutoff ∧
    ((cutoff:ℤ)+1)*|(cap:ℤ)*d-root*(d:ℤ)| ≤ (cap:ℤ)*(12*(modulus:ℤ)) ∧
    (modulus:ℤ) ∣ (d:ℤ)*N-d*(j:ℤ)^2 ∧ 12 ∣ (d:ℤ)+d*(N:ℤ) := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg root_bounds.1, abs_of_nonneg (Int.natCast_nonneg d)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right root_bounds.2
    (Int.natCast_nonneg d)) (show (0:ℤ) ≤ cutoff+1 by positivity)).trans (by decide +kernel)

noncomputable def selected (b : ℕ) := (Finset.range (b+1)).filter (fun l => l.Prime ∧ 19 ≤ l)

/-- Exactly 32 selected primes occur in the forced divisor. -/
theorem support : (selected 167).card = 32 ∧ (∏ l ∈ selected 167, l) = d := by
  decide +kernel

/-- This upper bound applies to any positive coefficient in the original
box. Replacing omitted small primes by larger ones only raises the product. -/
theorem at_most_32 {a : ℕ} (pos : 0 < a) (small : a ≤ cutoff) (T : Finset ℕ)
    (pr : ∀ l ∈ T, l.Prime ∧ 19 ≤ l) (div : ∀ l ∈ T, l ∣ a) :
    T.card ≤ 32 := by
  let B := selected 173
  have data : B.card = 33 ∧ cutoff < ∏ l ∈ B, l := by decide +kernel
  by_contra! many
  have cards : (B \ T).card ≤ (T \ B).card := by
    have e := Finset.card_sdiff_add_card_inter B T
    have f := Finset.card_sdiff_add_card_inter T B
    rw [Finset.inter_comm T B] at f
    omega
  have lo : ∀ l ∈ B \ T, l ≤ 173 := by
    intro l hl
    have le := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hl).1).1
    omega
  have hi : ∀ l ∈ T \ B, 173 ≤ l := by
    intro l hl
    obtain ⟨mem,miss⟩ := Finset.mem_sdiff.mp hl
    by_contra! short
    exact miss (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),pr l mem⟩)
  have le : (∏ l ∈ B \ T, l) ≤ ∏ l ∈ T \ B, l := calc
    _ ≤ ∏ _l ∈ B \ T, (173:ℕ) := Finset.prod_le_prod' lo
    _ = 173^(B \ T).card := Finset.prod_const _
    _ ≤ 173^(T \ B).card := Nat.pow_le_pow_right (by decide) cards
    _ = ∏ _l ∈ T \ B, (173:ℕ) := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod' hi
  have split (U V : Finset ℕ) :
      (∏ l ∈ U \ V, l)*(∏ l ∈ U ∩ V, l) = ∏ l ∈ U, l := by
    simpa only [Finset.sdiff_inter_self_left] using
      (Finset.prod_sdiff (f := id) (Finset.inter_subset_left (s₁ := U) (s₂ := V)))
  have total : (∏ l ∈ B, l) ≤ ∏ l ∈ T, l := by
    rw [← split B T, ← split T B, Finset.inter_comm T B]
    exact Nat.mul_le_mul_right _ le
  have covered := Finset.prod_primes_dvd a (fun l h => Nat.prime_iff.mp (pr l h).1) div
  exact (not_le_of_gt data.2) (total.trans ((Nat.le_of_dvd pos covered).trans small))

def altA : ℕ := 12685947147283814031892601075479578467729362525498199915202566963
def altT : ℕ := 8991153809757033583135475264188411196113900474702484383643027663

/-- At scale 47 an explicit direction is primitive and its first
coefficient is a unit at every selected prime. -/
theorem primitive_at_47 :
    0 < altA ∧ altA ≤ 47*cutoff ∧ altA.Coprime altT ∧ altA.Coprime (12*modulus) ∧
    (modulus:ℤ) ∣ (altT:ℤ)*N-altA*(j:ℤ)^2 ∧ 12 ∣ (altA:ℤ)+altT*(N:ℤ) ∧
    |(cap:ℤ)*altT-root*(altA:ℤ)| ≤ 47*(slack:ℤ) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,?_⟩
  have lower : 4*cap/5 ≤ root := Nat.le_sqrt.mpr (by decide +kernel)
  have upper : root < 802*cap/1000 := Nat.sqrt_lt.mpr (by decide +kernel)
  have lo : (((4*cap/5:ℕ):ℤ))*(altA:ℤ) ≤ root*(altA:ℤ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (Int.natCast_nonneg altA)
  have hi : (root:ℤ)*altA ≤ ((802*cap/1000:ℕ):ℤ)*altA :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast upper.le) (Int.natCast_nonneg altA)
  rw [abs_le]
  exact ⟨le_trans (by decide +kernel) (sub_le_sub_left hi ((cap:ℤ)*altT)),
    le_trans (sub_le_sub_left lo ((cap:ℤ)*altT)) (by decide +kernel)⟩

end PrimeFactors.TiltedDirection
