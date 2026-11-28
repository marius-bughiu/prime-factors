import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.DivisorAliasInterval
import PrimeFactors.FactorSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Dist

/-!
# Nearby semiprimes in the same Fourier bin

Restrict the support to products of two distinct primes of the required bit
width, and even to a short interval about each target. Count the targets for
which some choice of period still leaves few other such products in its bin.
The period may depend on all digits of the target. The finite counting lemma
also applies to an arbitrary population in an interval.
-/

namespace PrimeFactors.PrimeGridWindowPopulation

open Finset MixedPrefixSample
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible sample ordered primes

/-- Other members of the population within strict distance w and in the same bin. -/
noncomputable def neighbors (E : Finset ℕ) (w m n : ℕ) : Finset ℕ :=
  E.filter fun v => v≠n ∧ Nat.dist v n<w ∧ v%m=n%m

/-- There is a positive period through B with fewer than K other members. -/
noncomputable def exceptional (E : Finset ℕ) (w B K : ℕ) : Finset ℕ :=
  E.filter fun n => ∃ m∈Icc 1 B, (neighbors E w m n).card<K

theorem mem_exceptional {E : Finset ℕ} {w B K n : ℕ} : n∈exceptional E w B K ↔
    n∈E ∧ ∃ m∈Icc 1 B, (neighbors E w m n).card<K := by simp only [exceptional,mem_filter]

private theorem shared_block {x y A w : ℕ} (ax : A≤x) (ay : A≤y) (wp : 0<w)
    (eq : (x-A)/w=(y-A)/w) : Nat.dist x y<w := by
  have u := Nat.mod_add_div (x-A) w
  have v := Nat.mod_add_div (y-A) w
  rw [eq] at u
  have xw := Nat.mod_lt (x-A) wp
  have yw := Nat.mod_lt (y-A) wp
  unfold Nat.dist
  omega

/-- Each block contributes at most mK targets with fewer than K neighbors
for this period. The neighbors themselves use the full centered interval. -/
theorem fixed_period (E : Finset ℕ) {A w blocks m K : ℕ} (wp : 0<w) (mp : 0<m)
    (inside : ∀ n∈E, A≤n ∧ n<A+blocks*w) :
    (E.filter fun n => (neighbors E w m n).card<K).card ≤ blocks*m*K := by
  let key := fun n : ℕ => ((n-A)/w,n%m)
  let cells := range blocks ×ˢ range m
  let bad := E.filter fun n => (neighbors E w m n).card<K
  have map : Set.MapsTo key (↑bad) (↑cells) := by
    intro n hn
    obtain ⟨lo,hi⟩ := inside n (mem_filter.mp hn).1
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul wp).mpr (by omega)),mem_range.mpr (Nat.mod_lt _ mp)⟩
  have capacity (c : ℕ×ℕ) : (bad.filter fun n => key n=c).card≤K := by
    let s := bad.filter fun n => key n=c
    rcases s.eq_empty_or_nonempty with h|⟨n,hn⟩
    · change s.card≤K
      simp [h]
    obtain ⟨bn,kn⟩ := mem_filter.mp hn
    obtain ⟨en,small⟩ := mem_filter.mp bn
    have subset : s⊆insert n (neighbors E w m n) := by
      intro v hv
      obtain ⟨bv,kv⟩ := mem_filter.mp hv
      have ev := (mem_filter.mp bv).1
      by_cases eq : v=n
      · exact mem_insert.mpr (Or.inl eq)
      have same := kv.trans kn.symm
      exact mem_insert_of_mem (mem_filter.mpr ⟨ev,eq,shared_block (inside v ev).1 (inside n en).1 wp
        (congrArg Prod.fst same),congrArg Prod.snd same⟩)
    exact (card_le_card subset).trans ((card_insert_le ..).trans (by omega))
  calc
    bad.card = ∑ c∈cells, (bad.filter fun n => key n=c).card := card_eq_sum_card_fiberwise map
    _ ≤ ∑ _c∈cells,K := sum_le_sum (fun c _ => capacity c)
    _ = _ := by simp [cells]

/-- Union over all periods, including when the period is chosen after seeing N. -/
theorem count (E : Finset ℕ) {A w blocks B K : ℕ} (wp : 0<w)
    (inside : ∀ n∈E, A≤n ∧ n<A+blocks*w) :
    (exceptional E w B K).card ≤ (B*(B+1)/2)*(blocks*K) := by
  let f := fun m : ℕ => E.filter fun n => (neighbors E w m n).card<K
  have eq : exceptional E w B K=(Icc 1 B).biUnion f := by
    ext n
    simp only [exceptional,f,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨en,m,hm,hn⟩
      exact ⟨m,hm,en,hn⟩
    · rintro ⟨m,hm,en,hn⟩
      exact ⟨en,m,hm,hn⟩
  have series : ∑ m∈Icc 1 B,m = B*(B+1)/2 := by
    have same : insert 0 (Icc 1 B)=range (B+1) := by ext m; simp; omega
    have z : 0∉Icc 1 B := by simp
    have h := Finset.sum_range_id (B+1)
    rw [←same,sum_insert z] at h
    simpa [Nat.mul_comm] using h
  calc
    _ = ((Icc 1 B).biUnion f).card := by rw [eq]
    _ ≤ ∑ m∈Icc 1 B,(f m).card := card_biUnion_le
    _ ≤ ∑ m∈Icc 1 B,m*(blocks*K) := sum_le_sum fun m hm => by
      simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using fixed_period E wp (mem_Icc.mp hm).1 inside (K:=K)
    _ = _ := by rw [←sum_mul,series]

private def product (z : ℕ×ℕ) := z.1*z.2
noncomputable def products := eligible.image product

theorem pair_spec {p q : ℕ} (h : (p,q)∈eligible) :
    p.Prime ∧ q.Prime ∧ p<q ∧ X≤p ∧ q<2*X ∧ 2*X^2≤p*q := by
  rw [eligible,sample,mem_filter] at h
  obtain ⟨h,ord⟩ := h
  obtain ⟨pm,qm,_,size,_⟩ := mem_ordered.mp h
  rw [primes,mem_filter,mem_Ico] at pm qm
  exact ⟨pm.2,qm.2,ord,pm.1.1,qm.1.2,size⟩

private theorem pair_injective (T : Finset (ℕ×ℕ))
    (spec : ∀ z∈T, z.1.Prime ∧ z.2.Prime ∧ z.1<z.2) :
    (T.image product).card=T.card := by
  apply card_image_of_injOn
  intro u um v vm same
  obtain ⟨up,uq,uo⟩ := spec u um
  obtain ⟨vp,_,vo⟩ := spec v vm
  obtain ⟨a,b⟩ := ordered_semiprime_pair_unique up uq uo.le vo.le vp.one_lt same.symm
  exact Prod.ext a.symm b.symm

theorem population : products.card=eligible.card := by
  apply pair_injective eligible
  intro z hz
  have h := pair_spec (p:=z.1) (q:=z.2) hz
  exact ⟨h.1,h.2.1,h.2.2.1⟩

private theorem bounds {n : ℕ} (h : n∈products) : 2^2047≤n ∧ n<2^2048 := by
  obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,ord,_,qu,size⟩ := pair_spec hm
  change 2^2047≤p*q ∧ p*q<2^2048
  constructor
  · exact size
  · have upper : p*q < (2*X)*(2*X) := Nat.mul_lt_mul_of_lt_of_le (ord.trans qu) qu.le (by decide : 0<2*X)
    exact upper

private theorem fraction {S : Finset ℕ} {C k : ℕ} (cap : S.card≤C)
    (limit : 21000000*(2^k*C)≤2^2046) : 2^k*S.card < products.card := by
  rw [population]
  have fact := ChebyshevPrimeSample.eligible_count
  exact Nat.lt_of_mul_lt_mul_left (((Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^k) cap)).trans limit).trans_lt fact)

private theorem fit_window (w blocks : ℕ) (eq : blocks*w=2^2047) :
    ∀ n∈products, 2^2047≤n ∧ n<2^2047+blocks*w := by
  intro n hn
  rw [eq]
  exact bounds hn

/-- With a window of radius 2^128 and any adaptive period through 2^40,
fewer than one in 128 targets can have fewer than 65,536 genuine neighbors. -/
theorem narrow_fraction :
    2^7*(exceptional products (2^128) (2^40) (2^16)).card<products.card :=
  fraction (count products (by decide) (fit_window (2^128) (2^1919) (by decide +kernel))) (by decide +kernel)

/-- Over the full product interval, most targets retain exponentially many
other prime products for every allowed period, even with perfect prime filtering. -/
theorem full_fractions :
    2^38*(exceptional products (2^2047) (2^512) (2^960)).card<products.card ∧
    2^42*(exceptional products (2^2047) (2^40) (2^1900)).card<products.card := by
  have whole := fit_window (2^2047) 1 (by decide +kernel)
  exact ⟨fraction (count products (by decide) whole) (by decide +kernel),
    fraction (count products (by decide) whole) (by decide +kernel)⟩

/-- In the same near window, even one competing product prevents isolation. -/
theorem isolation_fraction :
    2^23*(exceptional products (2^128) (2^40) 1).card<products.card :=
  fraction (count products (by decide) (fit_window (2^128) (2^1919) (by decide +kernel))) (by decide +kernel)

/-- Coefficients of genuine alternatives have the same positive scale as
the target. Each is exactly the sum of its two 1,024-bit primes. -/
theorem coefficient_range {n : ℕ} (hn : n∈products) :
    (2:ℤ)^1024≤DivisorAliasInterval.coeff n ∧ DivisorAliasInterval.coeff n<2^1025 := by
  obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp hn
  obtain ⟨hp,hq,ord,lo,hi,_⟩ := pair_spec hm
  change X≤p at lo
  have lower : 2^1024≤p+q := by
    have v : 2*X=2^1024 := by decide +kernel
    omega
  have upper : p+q<2^1025 := by
    have v : 2*(2*X)=2^1025 := by decide +kernel
    omega
  change (2:ℤ)^1024 ≤ (ArithmeticFunction.sigma 1 (p*q):ℤ)-(p*q:ℕ)-1 ∧
    (ArithmeticFunction.sigma 1 (p*q):ℤ)-(p*q:ℕ)-1 < 2^1025
  rw [PrimeFactors.sigma_semiprime hp hq ord.ne]
  push_cast
  constructor <;> omega

/-- Even an ideal support filter retaining just nearby, genuine balanced
semiprimes contributes this other mass to the phase-bin mean. -/
theorem near_mass {n : ℕ} (hn : n∈products)
    (typical : n∉exceptional products (2^128) (2^40) (2^16))
    {m : ℕ} (mp : 0<m) (mb : m≤2^40) :
    32768*DivisorAliasInterval.coeff n <
      ∑ v∈neighbors products (2^128) m n, DivisorAliasInterval.coeff v := by
  let C := neighbors products (2^128) m n
  have many : 2^16≤C.card := by
    by_contra! few
    exact typical (mem_exceptional.mpr ⟨hn,m,mem_Icc.mpr ⟨mp,mb⟩,few⟩)
  have mass : (C.card:ℤ)*2^1024≤∑ v∈C, DivisorAliasInterval.coeff v := by
    calc
      _ = ∑ _v∈C, (2:ℤ)^1024 := by simp
      _ ≤ _ := sum_le_sum (fun _ h => (coefficient_range (mem_filter.mp h).1).1)
  have total : (2:ℤ)^16*2^1024≤_ := mul_le_mul_of_nonneg_right
    (show (2:ℤ)^16≤C.card by exact_mod_cast many) (by positivity : 0≤(2:ℤ)^1024)
  have target := (coefficient_range hn).2
  have compare : 32768*(2:ℤ)^1025=2^16*2^1024 := by decide +kernel
  exact ((mul_lt_mul_of_pos_left target (by decide : (0:ℤ)<32768)).trans_le
    (compare.le.trans total)).trans_le mass

end PrimeFactors.PrimeGridWindowPopulation
