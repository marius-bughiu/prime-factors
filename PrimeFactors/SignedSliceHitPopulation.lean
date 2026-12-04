import PrimeFactors.SignedDigitResidueRead
import PrimeFactors.SignedGridPrimePopulation
import PrimeFactors.CubicFormulaMenuPopulation

/-! # All proper singleton-slice gcds at strides at least four

Remove the lowest power of two in any occupied slice of the product's public
signed binary word. Reflect both signs if necessary, leaving constant term +1.
Only positions d, 2d, ..., floor(2048/d)d can contribute to the remaining
integer. The global pool counts large prime divisors of these normalized words
before any product has been selected. -/
namespace PrimeFactors.SignedSliceHitPopulation
open Finset SignedBinaryWeight SignedDigitResidueRead MixedPrefixSample
open CubicFormulaMenuPopulation (largeFactors factor_cap)
open private PrimeFactors.SignedGridPrimePopulation.interiors
  PrimeFactors.SignedGridPrimePopulation.interiors_size
  PrimeFactors.SignedGridPrimePopulation.interiors_complete
  PrimeFactors.SignedGridPrimePopulation.neg_mem from PrimeFactors.SignedGridPrimePopulation
open private PrimeFactors.SingleBasePopulation.prime_props
  PrimeFactors.SingleBasePopulation.eligible_props from PrimeFactors.SingleBasePopulation
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- At most one extra leading position is needed by the canonical signed word. -/
theorem target_top {N h : ℕ} (width : N<2^h) (a : Digit) (ha : a∈target N) : a.1≤h := by
  obtain nil|⟨ys,⟨E,s⟩,eq⟩ := (target N).eq_nil_or_concat'
  · simp [nil] at ha
  have rep := (target_spec N).1
  have apart := (target_spec N).2.2.1
  rw [eq] at ha rep apart
  obtain ⟨ord,_,gap⟩ := List.pairwise_append.mp apart
  have rem : |value ys|<(2:ℤ)^(E-1) := SignedFourDigitWindow.abs_value_lt
    (ord.imp (by intro a b h; omega)) (by
      intro b hb
      have := gap b hb (E,s) (by simp)
      dsimp at this
      omega)
  have last : E≤h := by
    by_contra! big
    have cap := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show h≤E-1 by omega)
    have dbl : (2:ℤ)^E=2^(E-1)*2 := by
      conv_lhs => rw [show E=E-1+1 by omega,pow_succ]
    have hi : (N:ℤ)<2^h := by exact_mod_cast width
    have val : value ys+sign s*2^E=N := by simpa [value,term] using rep
    have ⟨lo,up⟩ := abs_lt.mp rem
    have pos : 0<(2:ℤ)^(E-1) := by positivity
    cases s <;> simp only [sign,Bool.false_eq_true,if_false,if_true] at val <;> omega
  rcases List.mem_append.mp ha with inside|single
  · have := gap a inside (E,s) (by simp)
    dsimp at this
    omega
  · rw [List.mem_singleton.mp single]
    exact last

/-- Above the top position a slice is empty or consists of one signed power.
Thus on any odd product a nonempty slice at this stride has gcd one. -/
theorem wide_slice {N H d r : ℕ} (width : N<2^H) (large : H<d) :
    (slice d r (target N)).natAbs=0 ∨ (slice d r (target N)).natAbs=2^r := by
  rw [filtered]
  let xs := (target N).filter fun a=>a.1%d=r
  have order : xs.Pairwise (fun i j=>i.1<j.1) :=
    ((target_spec N).2.2.1.filter _).imp (by intro i j h; omega)
  have every (a) (ha : a∈xs) : a.1=r := by
    obtain ⟨inside,same⟩ := List.mem_filter.mp ha
    have low := (target_top width a inside).trans_lt large
    simpa [Nat.mod_eq_of_lt low] using same
  change (value xs).natAbs=0 ∨ (value xs).natAbs=2^r
  cases h : xs with
  | nil => simp [value]
  | cons a ys =>
    rw [h] at order every
    have start := every a List.mem_cons_self
    have nil : ys=[] := List.eq_nil_iff_forall_not_mem.mpr fun b hb=>by
      have := (List.pairwise_cons.mp order).1 b hb
      have := every b (List.mem_cons_of_mem _ hb)
      omega
    right
    rw [nil]
    cases s : a.2 <;> simp [value,term,sign,s,start,Int.natAbs_pow]

private def lowerBy (e : ℕ) (b : Digit) : Digit := (b.1-e,b.2)
private theorem lower_value (e : ℕ) (xs : List Digit) (lo : ∀ b∈xs, e≤b.1) :
    value xs=2^e*value (xs.map (lowerBy e)) := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih =>
    change term a+value xs=2^e*(term (lowerBy e a)+value (xs.map (lowerBy e)))
    rw [ih (fun b hb=>lo b (by simp [hb])),mul_add]
    apply congrArg₂ (·+·) _ rfl
    have split : (2:ℤ)^a.1=2^e*2^(a.1-e) := by rw [←pow_add,Nat.add_sub_of_le (lo a (by simp))]
    simp only [term,lowerBy]
    rw [split]
    ring

private theorem normalize {H d : ℕ} (dp : 0<d) (a : Digit) (xs : List Digit)
    (ord : (a::xs).Pairwise (fun i j=>i.1<j.1))
    (top : ∀ b∈xs, b.1≤H) (same : ∀ b∈xs, a.1%d=b.1%d) :
    ∃ t∈PrimeFactors.SignedGridPrimePopulation.interiors d (H/d),
      (value (a::xs)).natAbs=2^a.1*(1+t).natAbs := by
  let ys := xs.map (lowerBy a.1)
  have ⟨lower,ascending⟩ := List.pairwise_cons.mp ord
  have rep := lower_value a.1 xs (fun b hb=>(lower b hb).le)
  have mag : value (a::xs)=2^a.1*(sign a.2+value ys) := by
    change sign a.2*2^a.1+value xs=_
    rw [rep]
    dsimp only [ys]
    ring
  have ordered : ys.Pairwise (fun i j=>i.1<j.1) := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ascending
    intro i j hi hj lt
    have := lower i hi
    dsimp [lowerBy]; omega
  have member : value ys∈PrimeFactors.SignedGridPrimePopulation.interiors d (H/d) := by
    apply PrimeFactors.SignedGridPrimePopulation.interiors_complete _ _ ordered
    intro z hz
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hz
    have lt := lower b hb
    have hi := top b hb
    have dvd := (Nat.modEq_iff_dvd' lt.le).mp (same b hb)
    obtain ⟨u,eu⟩ := dvd
    have bound : u≤H/d := (Nat.le_div_iff_mul_le dp).mpr (by rw [Nat.mul_comm,←eu]; omega)
    exact ⟨Nat.sub_pos_of_lt lt,by change b.1-a.1≤_; rw [eu]; exact Nat.mul_le_mul_left d bound,⟨u,eu⟩⟩
  rw [mag,Int.natAbs_mul,Int.natAbs_pow]
  cases s : a.2
  · refine ⟨-value ys,PrimeFactors.SignedGridPrimePopulation.neg_mem _ _ member,?_⟩
    simp only [sign,s,Bool.false_eq_true,if_false]
    rw [show (-1:ℤ)+value ys= -(1+ -value ys) by ring,Int.natAbs_neg]
    rfl
  · exact ⟨value ys,member,by simp [sign,s]⟩

/-- Magnitudes are filtered to the size of an actual normalized slice. -/
private noncomputable def words (d : ℕ) : Finset ℕ :=
  ((PrimeFactors.SignedGridPrimePopulation.interiors d (2048/d)).image fun t=>(1+t).natAbs).filter
    (fun n=>0<n ∧ n<2^2049)

private noncomputable def localPool (d : ℕ) : Finset ℕ := (words d).biUnion largeFactors
private noncomputable def tailStrides := Icc 5 2048
noncomputable def pool := localPool 4 ∪ tailStrides.biUnion localPool
def capacity : ℕ := 2*(3^512+2044*3^409)

private theorem local_size (d : ℕ) : (localPool d).card≤2*3^(2048/d) := by
  have count : (words d).card≤3^(2048/d) :=
    (card_filter_le ..).trans (card_image_le.trans (PrimeFactors.SignedGridPrimePopulation.interiors_size ..))
  calc
    _ ≤ ∑ t∈words d,(largeFactors t).card := card_biUnion_le
    _ ≤ ∑ _∈words d,2 := sum_le_sum (by
      intro t ht
      obtain ⟨_,pos,small⟩ := mem_filter.mp ht
      exact factor_cap (k:=2) pos (small.trans (by decide +kernel)))
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left 2 count

theorem pool_size : pool.card≤capacity := by
  have tail : (tailStrides.biUnion localPool).card≤2044*(2*3^409) := by
    refine card_biUnion_le.trans ((sum_le_sum (g:=fun _=>2*3^409) (fun d hd=>?_)).trans ?_)
    · have lo := (mem_Icc.mp hd).1
      have le : 2048/d≤409 := Nat.div_le_div_left lo (by decide : 0<5)
      exact (local_size d).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) le))
    · simp [tailStrides,Nat.card_Icc]
  exact (card_union_le ..).trans ((Nat.add_le_add (local_size 4) tail).trans_eq (by
    change 2*3^512+2044*(2*3^409)=2*(3^512+2044*3^409)
    ring))

attribute [local irreducible] eligible ordered primes pool localPool words

/-- Every sample prime divisor of a nonzero canonical slice lies in the same
product-independent pool. The selected residue and stride can depend on N. -/
theorem covers {N d r p : ℕ} (width : N<2^2048) (stride : 4≤d) (samplePrime : p∈primes)
    (nz : (slice d r (target N)).natAbs≠0) (dvd : p∣(slice d r (target N)).natAbs) : p∈pool := by
  rw [primes,mem_filter,mem_Ico] at samplePrime
  obtain ⟨⟨pl,_⟩,prime⟩ := samplePrime
  have two : 2<X := by decide +kernel
  have odd := prime.odd_of_ne_two (by omega)
  let ys := (target N).filter fun a=>a.1%d=r
  have same : slice d r (target N)=value ys := filtered ..
  rw [same] at nz dvd
  have ordered : ys.Pairwise (fun i j=>i.1<j.1) :=
    ((target_spec N).2.2.1.filter _).imp (by intro i j h; omega)
  have bound (b) (hb : b∈ys) : b.1≤2048 := target_top width b (List.mem_filter.mp hb).1
  have residue (b) (hb : b∈ys) : b.1%d=r := by simpa using (List.mem_filter.mp hb).2
  have nonempty : ∃ a xs, ys=a::xs := by
    cases h : ys with
    | nil => simp [h,value] at nz
    | cons a xs => exact ⟨a,xs,rfl⟩
  obtain ⟨a,xs,h⟩ := nonempty
  rw [h] at ordered dvd nz bound residue
  obtain ⟨t,member,mag⟩ := normalize (H:=2048) (d:=d) (by omega) a xs ordered
    (fun b hb=>bound b (List.mem_cons_of_mem _ hb))
    (fun b hb=>(residue a List.mem_cons_self).trans (residue b (List.mem_cons_of_mem _ hb)).symm)
  rw [mag] at nz dvd
  have factor : p∣(1+t).natAbs := (odd.coprime_two_right.pow_right a.1).dvd_of_dvd_mul_left dvd
  have window : d≤2048 := by
    by_contra! big
    simp [Nat.div_eq_of_lt big,PrimeFactors.SignedGridPrimePopulation.interiors] at member
    rw [member] at factor
    have := Nat.le_of_dvd (by decide : 0<(1+(0:ℤ)).natAbs) factor
    change p≤1 at this
    omega
  have pos : 0<(1+t).natAbs := Nat.pos_of_ne_zero (fun eq=>nz (by simp [eq]))
  have original : (value (a::xs)).natAbs<2^2049 := by
    have lim : |value (a::xs)|<(2:ℤ)^2049 := SignedFourDigitWindow.abs_value_lt ordered
      (fun b hb=>Nat.lt_succ_of_le (bound b hb))
    rw [←Int.natCast_natAbs] at lim
    exact_mod_cast lim
  have below : (1+t).natAbs<2^2049 := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a.1)).trans_lt
    (mag ▸ original)
  have localMem : p∈localPool d := by
    rw [localPool,mem_biUnion]
    rw [words]
    refine ⟨(1+t).natAbs,mem_filter.mpr ⟨mem_image_of_mem _ member,pos,below⟩,?_⟩
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,factor,pos.ne'⟩,pl⟩
  rw [pool]
  rcases eq_or_lt_of_le stride with eq|lt
  · exact mem_union_left _ (eq ▸ localMem)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨lt,window⟩,localMem⟩)

/-- The event allows any singleton residue at any stride at least four. -/
def Splits (N : ℕ) : Prop := ∃ d r : ℕ, 4≤d ∧
  1<N.gcd (slice d r (target N)).natAbs ∧ N.gcd (slice d r (target N)).natAbs<N

noncomputable def hits := eligible.filter fun z=>Splits (z.1*z.2)

attribute [local irreducible] hits

/-- Only one orientation of each equal-width prime pair is sampled. -/
theorem count : hits.card≤capacity*primes.card := by
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have sub : hits⊆(pool ×ˢ primes).image sort := by
    rintro ⟨p,q⟩ hz
    rw [hits,mem_filter] at hz
    obtain ⟨pair,d,r,stride,low,high⟩ := hz
    obtain ⟨pm,qm,lt⟩ := PrimeFactors.SingleBasePopulation.eligible_props pair
    have props {a : ℕ} (h : a∈primes) : (X≤a ∧ a<2*X) ∧ a.Prime := by simpa [primes] using h
    obtain ⟨pr,hp⟩ := props pm
    obtain ⟨qr,hq⟩ := props qm
    have wide : p*q<2^2048 := by
      have pu := pr.2
      have qu := qr.2
      have eq : (2*X)*(2*X)=2^2048 := by decide +kernel
      exact eq ▸ Nat.mul_lt_mul_of_lt_of_le pu qu.le (by decide +kernel : 0<2*X)
    let m := (slice d r (target (p*q))).natAbs
    change 1<(p*q).gcd m at low
    change (p*q).gcd m<p*q at high
    have nz : m≠0 := by intro eq; simp [eq] at high
    have cases := (PrimeFactors.mem_semiprime_divisors (p:=p) (q:=q) hp hq).mp
      (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left (p*q) m,(Nat.mul_pos hp.pos hq.pos).ne'⟩)
    have divisor := Nat.gcd_dvd_right (p*q) m
    rcases cases with eq|eq|eq|eq
    · omega
    · exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨covers (p:=p) wide stride pm nz (by rwa [eq] at divisor),qm⟩,
        by simp [sort,min_eq_left lt.le,max_eq_right lt.le]⟩
    · exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨covers (p:=q) wide stride qm nz (by rwa [eq] at divisor),pm⟩,
        by simp [sort,min_eq_right lt.le,max_eq_left lt.le]⟩
    · omega
  exact (card_le_card sub).trans (card_image_le.trans (by
    rw [card_product]; exact Nat.mul_le_mul_right _ pool_size))

/-- Uniform distinct balanced prime products, conditioned on an actual
2048-bit product. No grid hypothesis or restriction on the companion is used. -/
theorem fraction : 2^195*hits.card<eligible.card := by
  have numerical : 41056*(2^195*capacity)≤X := by decide +kernel
  have bound := ((Nat.mul_le_mul_right primes.card numerical).trans_lt
    SquareRootPhasePopulation.marginal)
  rw [Nat.mul_assoc] at bound
  have reduced := Nat.lt_of_mul_lt_mul_left bound
  rw [Nat.mul_assoc] at reduced
  exact (Nat.mul_le_mul_left _ count).trans_lt reduced

end PrimeFactors.SignedSliceHitPopulation
