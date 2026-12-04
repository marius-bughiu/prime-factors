import PrimeFactors.PrimeGridWindowPopulation
import PrimeFactors.ThetaResidues
import PrimeFactors.SignedMaskEncoding

/-! # Population covered by masks of a product's signed digits

A proper gcd gives a 1024-bit divisor of the selected sum. At a fixed code
there are at most two such primes, and the short interval for the product
allows at most four multiples of either prime. -/
namespace PrimeFactors.SignedMaskPopulation
open Finset MixedPrefixSample PrimeGridWindowPopulation SignedMaskEncoding
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
open private PrimeFactors.PrimeGridWindowPopulation.bounds PrimeFactors.PrimeGridWindowPopulation.product
  PrimeFactors.PrimeGridWindowPopulation.pair_injective from PrimeFactors.PrimeGridWindowPopulation

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
open scoped Classical
attribute [local irreducible] products eligible sample ordered primes

def Proper (n : ℕ) (s : ℤ) : Prop := 1<Int.gcd n s ∧ Int.gcd n s<n

/-- A mask and its complement have the same gcd, including zero and saturation. -/
theorem gcd_complement (n : ℕ) (s : ℤ) : Int.gcd n ((n:ℤ)-s)=Int.gcd n s := by
  apply Nat.dvd_antisymm <;> apply Int.ofNat_dvd.mp
  · apply Int.dvd_coe_gcd Int.gcd_dvd_left
    have d := dvd_sub (Int.gcd_dvd_left (a:=(n:ℤ)) (b:=n-s))
      (Int.gcd_dvd_right (a:=(n:ℤ)) (b:=n-s))
    simpa using d
  · exact Int.dvd_coe_gcd Int.gcd_dvd_left (dvd_sub Int.gcd_dvd_left Int.gcd_dvd_right)

private noncomputable def divisors (s : ℤ) := s.natAbs.primeFactors.filter (X≤·)

private theorem divisor_count {s : ℤ} (small : |s|<(2:ℤ)^2049) : (divisors s).card≤2 := by
  by_cases zero : s.natAbs=0
  · simp [divisors,zero]
  let S := divisors s
  have sub : S⊆s.natAbs.primeFactors := filter_subset ..
  have divides := (prod_dvd_prod_of_subset S s.natAbs.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd s.natAbs)
  have lower : X^S.card ≤ ∏ p∈S,p := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => X) fun p hp => (mem_filter.mp hp).2
  have small' : s.natAbs<2^2049 := by exact_mod_cast (Int.natCast_natAbs s ▸ small)
  have le : (2:ℕ)^(1023*S.card)<2^2049 := by
    rw [pow_mul]
    exact (lower.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) divides)).trans_lt small'
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp le
  change S.card≤2
  omega

private theorem factor_of_proper {n : ℕ} (hn : n∈products) {s : ℤ} (hit : Proper n s) :
    Int.gcd n s ∈ divisors s ∧ Int.gcd n s ∣ n := by
  rw [products] at hn
  obtain ⟨⟨p,q⟩,hpq,prod⟩ := mem_image.mp hn
  change p*q=n at prod
  obtain ⟨pp,qp,ord,lo,_,_⟩ := pair_spec hpq
  let g := Int.gcd n s
  have dn : g∣n := Int.ofNat_dvd.mp Int.gcd_dvd_left
  have ds : g∣s.natAbs := by simpa [g,Int.gcd] using Nat.gcd_dvd_right n s.natAbs
  have nz : s.natAbs≠0 := by
    intro hs
    have eq : g=n := by simp [g,Int.gcd,hs]
    exact (Nat.ne_of_lt hit.2) eq
  have mem := (PrimeFactors.mem_semiprime_divisors pp qp).mp (Nat.mem_divisors.mpr
    ⟨prod ▸ dn,(Nat.mul_pos pp.pos qp.pos).ne'⟩)
  have eq : g=p ∨ g=q := by
    obtain ⟨large,proper⟩ := hit
    change 1<g at large
    change g<n at proper
    omega
  change g∈divisors s ∧ g∣n
  refine ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨?_,ds,nz⟩,?_⟩,dn⟩
  · rcases eq with h|h
    · rwa [h]
    · rwa [h]
  · rcases eq with h|h
    · rwa [h]
    · exact h ▸ lo.trans ord.le

/-- Equal cofactors modulo four distinguish all multiples of a 1024-bit
prime in a common open interval of radius 2^1024. -/
private theorem window_unique {p n m : ℕ} {a : ℤ} (lo : X≤p) (dn : p∣n) (dm : p∣m)
    (nearN : |(n:ℤ)-a|<2^1024) (nearM : |(m:ℤ)-a|<2^1024)
    (modEq : n/p%4=m/p%4) : n=m := by
  have nrep := Nat.div_mul_cancel dn
  have mrep := Nat.div_mul_cancel dm
  have ns := abs_lt.mp nearN
  have ms := abs_lt.mp nearM
  have big : 2^1025≤4*p := by
    exact (show 2^1025=4*X by decide +kernel) ▸ Nat.mul_le_mul_left 4 lo
  have fwd : n<m+2^1025 := by omega
  have rev : m<n+2^1025 := by omega
  rcases lt_trichotomy (n/p) (m/p) with lt|eq|gt
  · have far : n/p+4≤m/p := by omega
    have h := Nat.mul_le_mul_right p far
    rw [Nat.add_mul,nrep,mrep] at h
    omega
  · exact nrep.symm.trans ((congrArg (·*p) eq).trans mrep)
  · have far : m/p+4≤n/p := by omega
    have h := Nat.mul_le_mul_right p far
    rw [Nat.add_mul,nrep,mrep] at h
    omega

/-- Eight products per code, for any signed readout satisfying the indicated
size and interval bounds. The unresolved inputs may be any eligible subset. -/
theorem fiber (T : Finset ℕ) (s a : ℤ) (small : |s|<(2:ℤ)^2049)
    (spec : ∀ n∈T, n∈products ∧ Proper n s ∧ |(n:ℤ)-a|<2^1024) : T.card≤8 := by
  let key (n : ℕ) := (Int.gcd n s, n/(Int.gcd n s)%4)
  have inj : Set.InjOn key T := by
    intro n hn m hm same
    have eq : Int.gcd n s=Int.gcd m s := congrArg Prod.fst same
    have modEq := congrArg Prod.snd same
    change n/(Int.gcd n s)%4=m/(Int.gcd m s)%4 at modEq
    rw [←eq] at modEq
    obtain ⟨pn,properN,nearN⟩ := spec n hn
    obtain ⟨pm,properM,nearM⟩ := spec m hm
    obtain ⟨mem,dn⟩ := factor_of_proper pn properN
    exact window_unique (mem_filter.mp mem).2 dn (eq ▸ (factor_of_proper pm properM).2) nearN nearM modEq
  have count := card_le_card_of_injOn (t:=divisors s ×ˢ range 4) key (by
    intro n hn
    obtain ⟨pn,hit,_⟩ := spec n hn
    exact mem_product.mpr ⟨(factor_of_proper pn hit).1,mem_range.mpr (Nat.mod_lt _ (by decide))⟩) inj
  rw [card_product,card_range] at count
  exact count.trans (Nat.mul_le_mul_right 4 (divisor_count small))

/-- Charge one fixed finite family of codes; unused codes contribute zero. -/
theorem encoded {α : Type*} [Fintype α] (T : Finset ℕ) (code : ℕ→α) (decode center : α→ℤ)
    (spec : ∀ n∈T, n∈products ∧ Proper n (decode (code n)) ∧
      |decode (code n)|<(2:ℤ)^2049 ∧ |(n:ℤ)-center (code n)|<2^1024) :
    T.card ≤ 8*Fintype.card α := by
  classical
  apply card_le_mul_card_image_of_maps_to (t:=univ) (f:=code) (fun _ _=>mem_univ _) 8
  intro c _
  let F := T.filter (fun n => code n=c)
  rcases F.eq_empty_or_nonempty with empty|⟨m,hm⟩
  · change F.card≤8
    simp [empty]
  · have get {n} (hn : n∈F) : n∈products ∧ Proper n (decode c) ∧
        |decode c|<(2:ℤ)^2049 ∧ |(n:ℤ)-center c|<2^1024 := by
      obtain ⟨nt,eq⟩ := mem_filter.mp hn
      simpa only [eq] using spec n nt
    exact fiber F _ _ (get hm).2.2.1 (fun n hn=>⟨(get hn).1,(get hn).2.1,(get hn).2.2.2⟩)

noncomputable def hits (keep : ℕ→Bool) := products.filter (fun n => Proper n (selected keep n))

def capacity : ℕ := 8*((2^1024+1)*3^512)

theorem proper_complement (f : ℕ→Bool) (n : ℕ) :
    Proper n (selected (fun i => !f i) n) ↔ Proper n (selected f n) := by
  rw [selected_complement,Proper,Proper,gcd_complement]

private theorem small_mask (f : ℕ→Bool) (few : (lowPositions f).card≤512) :
    (hits f).card≤capacity := by
  have count := encoded (hits f) (code f) (decode f) (center f) (by
    intro n hn
    obtain ⟨prod,hit⟩ := mem_filter.mp hn
    have width := (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
    rw [←selected_eq_decode f width]
    exact ⟨prod,hit,selected_bound f width,near_center f width⟩)
  exact count.trans (Nat.mul_le_mul_left 8 (code_size f few))

theorem fixed (f : ℕ→Bool) : (hits f).card≤capacity := by
  rcases small_side f with few|few
  · exact small_mask f few
  · have eq : hits f=hits (fun i => !f i) := by
      ext n
      simp only [hits,mem_filter,proper_complement]
    rw [eq]
    exact small_mask _ few

/-- A fixed mask can be any digit indicator, with no shape or carry promise
on either prime. Products are in bijection with eligible smaller-first pairs. -/
theorem fixed_fraction (f : ℕ→Bool) : 2^183*(hits f).card<eligible.card := by
  have price : 21000000*(2^183*capacity)≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fixed f))).trans_lt
    (price.trans_lt ChebyshevPrimeSample.eligible_count))

noncomputable def library {ι : Type*} (K : Finset ι) (mask : ι→ℕ→Bool) :=
  K.biUnion (fun u => hits (mask u))

/-- The mask may be chosen after seeing the product from any predeclared
library. The bound also covers the existential event of any library hit. -/
theorem library_count {ι : Type*} (K : Finset ι) (mask : ι→ℕ→Bool) :
    (library K mask).card≤K.card*capacity :=
  card_biUnion_le_card_mul _ _ _ (fun u _ => fixed (mask u))

theorem library_fraction {ι : Type*} (K : Finset ι) (mask : ι→ℕ→Bool) {e : ℕ}
    (budget : 21000000*(2^e*(K.card*capacity))≤2^2046) :
    2^e*(library K mask).card<eligible.card :=
  Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (library_count K mask))).trans_lt
    (budget.trans_lt ChebyshevPrimeSample.eligible_count))

/-- Endpoints describe the half-open interval [a,b) of residues modulo d. -/
abbrev Param := ℕ × ℕ × ℕ
private def valid (t : ℕ) (u : Param) := u.1≤u.2.1 ∧ u.2.1≤u.2.2 ∧ u.2.2≤t

private noncomputable def parameters (t : ℕ) : Finset Param :=
  ((range (t+1)) ×ˢ ((range (t+1)) ×ˢ (range (t+1)))).filter (valid t)

private theorem param_mem {t : ℕ} {u : Param} : u∈parameters t ↔ valid t u := by
  simp only [parameters,mem_filter,mem_product,mem_range]
  unfold valid
  omega

private theorem triple_inj {a b d a' b' d' : ℕ} (h : a<b ∧ b<d) (h' : a'<b' ∧ b'<d')
    (eq : ({a,b,d}:Finset ℕ)={a',b',d'}) : a=a' ∧ b=b' ∧ d=d' := by
  have ab := (Finset.ext_iff.mp eq a).mp (by simp)
  have ba := (Finset.ext_iff.mp eq a').mpr (by simp)
  have bc := (Finset.ext_iff.mp eq b).mp (by simp)
  have cb := (Finset.ext_iff.mp eq b').mpr (by simp)
  have de := (Finset.ext_iff.mp eq d).mp (by simp)
  have ed := (Finset.ext_iff.mp eq d').mpr (by simp)
  simp only [mem_insert,mem_singleton] at *
  omega

private theorem parameters_size (t : ℕ) : (parameters t).card≤(t+3).choose 3 := by
  let tag (u : Param) : Finset ℕ := {u.1,u.2.1+1,u.2.2+2}
  have cap := card_le_card_of_injOn (s:=parameters t) (t:=(range (t+3)).powersetCard 3) tag (by
    intro u hu
    obtain ⟨le,mid,top⟩ := param_mem.mp hu
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      simp only [tag,mem_insert,mem_singleton] at hi
      apply mem_range.mpr
      omega
    · simp [tag,show u.1≠u.2.1+1 by omega,show u.1≠u.2.2+2 by omega,
        card_pair (show u.2.1+1≠u.2.2+2 by omega)]) (by
    rintro ⟨a,b,d⟩ hu ⟨a',b',d'⟩ hv eq
    obtain ⟨le,mid,_⟩ := param_mem.mp hu
    obtain ⟨le',mid',_⟩ := param_mem.mp hv
    simp only at le mid le' mid'
    obtain ⟨aa,bb,dd⟩ := triple_inj (a:=a) (b:=b+1) (d:=d+2) (a':=a') (b':=b'+1) (d':=d'+2)
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ eq
    simp_all)
  simpa only [card_powersetCard,card_range] using cap

def interval (d a b i : ℕ) : Bool := decide (a ≤ i % d ∧ i % d < b)

/-- Cyclic intervals include the case wrapping past the last residue, with
ordinary half-open endpoints. Empty and full masks can also be represented. -/
def cyclic (d a b i : ℕ) : Bool :=
  if a≤b then interval d a b i else !interval d b a i

private theorem clamp {d a b i : ℕ} (width : i<2049) :
    interval (min d 2049) (min a 2049) (min b 2049) i=interval d a b i := by
  have modEq : i%min d 2049=i%d := by
    rcases le_total d 2049 with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h,Nat.mod_eq_of_lt width,Nat.mod_eq_of_lt (width.trans_le h)]
  have bound : i%d<2049 := (Nat.mod_le ..).trans_lt width
  simp only [interval,modEq,decide_eq_decide]
  omega

/-- The mask endpoints and stride may all depend on the particular product.
A full turn of a cyclic block contributes the product itself to the sum and
has no effect on a gcd. Here intervals specify one turn by two endpoints. -/
noncomputable def cyclicHits := products.filter (fun n =>
  ∃ d a b : ℕ, 0<d ∧ a≤d ∧ b≤d ∧ Proper n (selected (cyclic d a b) n))

private def fromParam (u : Param) := interval u.2.2 u.1 u.2.1

attribute [local irreducible] parameters library cyclicHits hits

private theorem clamp_hit {n d a b : ℕ} (prod : n∈products) (ab : a≤b) (bd : b≤d)
    (hit : Proper n (selected (interval d a b) n)) :
    n∈library (parameters 2049) fromParam := by
  let u : Param := (min a 2049,min b 2049,min d 2049)
  have ok : u∈parameters 2049 := (param_mem (u:=u) (t:=2049)).mpr
    ⟨min_le_min_right _ ab,min_le_min_right _ bd,min_le_right ..⟩
  have eq : selected (fromParam u) n=selected (interval d a b) n :=
    selected_congr (PrimeFactors.PrimeGridWindowPopulation.bounds prod).2
      (fun _ within => clamp (Nat.lt_succ_of_le within))
  rw [library,mem_biUnion]
  refine ⟨u,ok,?_⟩
  rw [hits,mem_filter,eq]
  exact ⟨prod,hit⟩

theorem cyclic_subset : cyclicHits ⊆ library (parameters 2049) fromParam := by
  intro n hn
  rw [cyclicHits,mem_filter] at hn
  obtain ⟨prod,d,a,b,_,ad,bd,hit⟩ := hn
  by_cases ab : a≤b
  · have shape : cyclic d a b = interval d a b := funext fun _ => if_pos ab
    rw [shape] at hit
    exact clamp_hit prod ab bd hit
  · have shape : cyclic d a b = fun i => !interval d b a i := funext fun _ => if_neg ab
    rw [shape] at hit
    exact clamp_hit prod (Nat.le_of_not_ge ab) ad ((proper_complement _ _).mp hit)

/-- Across every positive stride, every start/end and wrapping orientation,
fewer than one in 2^152 eligible products can give a proper gcd. On the
occupied positions, strides over 2048 are ordinary intervals or complements. -/
theorem cyclic_fraction : 2^152*cyclicHits.card<eligible.card := by
  have bound : (parameters 2049).card≤1437956100 := (parameters_size 2049).trans_eq (by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel)
  have budget : 21000000*(2^152*(1437956100*capacity))≤2^2046 := by decide +kernel
  have lib := library_fraction (parameters 2049) fromParam ((Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right capacity bound))).trans budget)
  exact (Nat.mul_le_mul_left _ (card_le_card cyclic_subset)).trans_lt lib

/-- The uniform product and smaller-prime-first models give identical
numerators for every eligible event, as well as identical denominators. -/
theorem pair_count (E : Finset ℕ) (sub : E⊆products) :
    (eligible.filter (fun z => z.1*z.2∈E)).card=E.card := by
  let T := eligible.filter (fun z => z.1*z.2∈E)
  have size := PrimeFactors.PrimeGridWindowPopulation.pair_injective T (by
    intro z hz
    obtain ⟨pp,qp,ord,_⟩ := pair_spec (mem_filter.mp hz).1
    exact ⟨pp,qp,ord⟩)
  have image : T.image PrimeFactors.PrimeGridWindowPopulation.product=E := by
    ext n
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hz).2
    · intro hn
      have prod := sub hn
      rw [products] at prod
      obtain ⟨z,hz,eq⟩ := mem_image.mp prod
      change z.1*z.2=n at eq
      exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,eq ▸ hn⟩,eq⟩
  exact size.symm.trans (congrArg Finset.card image)

end PrimeFactors.SignedMaskPopulation
