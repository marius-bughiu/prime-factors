import PrimeFactors.SignedSliceHitPopulation
import PrimeFactors.SignedCrossedDigitGroups
import PrimeFactors.PrimeGridWindowPopulation

/-! # Frequency of factors assembled from crossed signed groups

A factor is the positive odd magnitude of one signed residue group plus a
signed power of two drawn from another. Reducing the resulting integer modulo
2^1024 discards all higher grid positions, regardless of carries. The known
top bit determines the orientation of a residue up to sign. -/
namespace PrimeFactors.SignedCrossedGroupPopulation
open Finset SignedBinaryWeight SignedDigitResidueRead MixedPrefixSample
open private PrimeFactors.SignedGridPrimePopulation.interiors PrimeFactors.SignedGridPrimePopulation.interiors_size
  from PrimeFactors.SignedGridPrimePopulation
open private PrimeFactors.SignedSliceHitPopulation.normalize from PrimeFactors.SignedSliceHitPopulation
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] eligible ordered sample primes

private noncomputable abbrev grid := PrimeFactors.SignedGridPrimePopulation.interiors
private abbrev M : ℤ := 2^1024

/-- At every width only the grid positions strictly below 1024 survive. -/
private theorem truncate {d : ℕ} (dp : 0<d) (J : ℕ) {t : ℤ} (mem : t∈grid d J) :
    ∃ x∈grid d (1023/d), t ≡ x [ZMOD M] := by
  have mono {a b : ℕ} (le : a≤b) : grid d a⊆grid d b := by
    induction b,le using Nat.le_induction with
    | base => exact Subset.rfl
    | succ b _ ih => exact fun y hy => mem_union_left _ (mem_union_left _ (ih hy))
  induction J generalizing t with
  | zero => exact ⟨t,mono (Nat.zero_le _) mem,Int.ModEq.rfl⟩
  | succ J ih =>
    by_cases small : J+1≤1023/d
    · exact ⟨t,mono small mem,Int.ModEq.rfl⟩
    have top : 1024≤d*(J+1) := by
      have := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_of_not_ge small)
      rwa [Nat.mul_comm] at this
    have zero : (2:ℤ)^(d*(J+1)) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ top)
    simp only [grid,PrimeFactors.SignedGridPrimePopulation.interiors,mem_union,mem_image] at mem
    rcases mem with (h|⟨y,h,rfl⟩)|⟨y,h,rfl⟩
    · exact ih h
    · obtain ⟨x,hx,eq⟩ := ih h
      exact ⟨x,hx,by simpa using eq.add zero⟩
    · obtain ⟨x,hx,eq⟩ := ih h
      exact ⟨x,hx,by simpa using eq.sub zero⟩

private noncomputable def corrections : Finset ℤ :=
  insert 0 (((range 1024) ×ˢ (univ : Finset Bool)).image fun z => sign z.2*(2:ℤ)^z.1)

private theorem corrections_size : corrections.card≤2049 := by
  refine (card_insert_le ..).trans ((Nat.add_le_add_right card_image_le 1).trans_eq ?_)
  rw [card_product,card_range,card_univ,Fintype.card_bool]

private theorem correction (s : Bool) (v : ℕ) :
    ∃ z∈corrections,sign s*(2:ℤ)^v ≡ z [ZMOD M] := by
  unfold corrections
  by_cases small : v<1024
  · refine ⟨sign s*(2:ℤ)^v,?_,Int.ModEq.rfl⟩
    rw [mem_insert,mem_image]
    refine Or.inr ⟨(v,s),?_,rfl⟩
    simpa only [mem_product,mem_range,mem_univ,and_true] using small
  · refine ⟨0,?_,Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
      (pow_dvd_pow _ (Nat.le_of_not_gt small)) _)⟩
    rw [mem_insert]
    exact Or.inl rfl

/-- Only one of two opposite residues can represent an odd number of exactly
1024 bits. Taking the upper representative also handles zero and the midpoint. -/
private def upper (z : ℤ) := (max (z%M) ((-z)%M)).toNat

private theorem upper_neg (z : ℤ) : upper (-z)=upper z := by simp [upper,max_comm]

private theorem upper_congr {a b : ℤ} (eq : a ≡ b [ZMOD M]) : upper a=upper b := by
  have en : (-a)%M=(-b)%M := eq.neg
  change a%M=b%M at eq
  simp only [upper,eq,en]

private theorem upper_nat {p : ℕ} (width : 2^1023≤p ∧ p<2^1024) : upper p=p := by
  have lo : (2:ℤ)^1023≤p := by exact_mod_cast width.1
  have hi : (p:ℤ)<M := by change (p:ℤ)<2^1024; exact_mod_cast width.2
  have twice : M=(2:ℤ)^1023+2^1023 := by decide +kernel
  have ppos : (0:ℤ)<p := by omega
  rw [upper,Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt ppos.le hi,
    Int.emod_eq_of_lt (by omega) (by omega),max_eq_left (by omega),Int.toNat_natCast]

/-- An arithmetic superset of every successful output: an arbitrarily high
signed grid with units coefficient +1, reflected to get its absolute
magnitude, followed by one signed power at an unrestricted exponent. -/
def Shape (d p : ℕ) : Prop := ∃ J t, t∈grid d J ∧ ∃ s v, (p:ℤ)=|1+t|+sign s*2^v

private noncomputable def pool (d : ℕ) : Finset ℕ :=
  (grid d (1023/d) ×ˢ corrections).image fun z => upper (1+z.1+z.2)

def slots (d : ℕ) := 2049*3^(1023/d)

private theorem pool_size (d : ℕ) : (pool d).card≤slots d := by
  refine card_image_le.trans ?_
  rw [card_product,slots,Nat.mul_comm 2049]
  exact Nat.mul_le_mul (PrimeFactors.SignedGridPrimePopulation.interiors_size ..) corrections_size

attribute [local irreducible] pool corrections

private theorem covers {p d : ℕ} (width : 2^1023≤p ∧ p<2^1024) (dp : 0<d) (shape : Shape d p) :
    p∈pool d := by
  unfold pool
  obtain ⟨J,t,ht,s,v,eq⟩ := shape
  obtain ⟨x,hx,modEq⟩ := truncate dp J ht
  have first := modEq.add_left (1:ℤ)
  by_cases positive : 0≤1+t
  · obtain ⟨z,hz,step⟩ := correction s v
    refine mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,?_⟩
    rw [abs_of_nonneg positive] at eq
    exact (upper_congr (first.add step)).symm.trans ((congrArg upper eq.symm).trans (upper_nat width))
  · obtain ⟨z,hz,step⟩ := correction (!s) v
    have flip : sign (!s)= -sign s := by cases s <;> decide
    rw [abs_of_neg (lt_of_not_ge positive)] at eq
    have neg : -(p:ℤ)=(1+t)+sign (!s)*2^v := by rw [eq,flip]; ring
    refine mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,?_⟩
    calc upper (1+x+z) = upper (1+t+sign (!s)*2^v) := (upper_congr (first.add step)).symm
         _ = upper (-(p:ℤ)) := congrArg upper neg.symm
         _ = p := (upper_neg _).trans (upper_nat width)

private theorem even_grid {d : ℕ} (dp : 0<d) (J : ℕ) {t : ℤ} (mem : t∈grid d J) : Even t := by
  induction J generalizing t with
  | zero =>
    have zero : t=0 := by simpa [grid,PrimeFactors.SignedGridPrimePopulation.interiors] using mem
    rw [zero]; exact Even.zero
  | succ J ih =>
    have ev := Even.pow_of_ne_zero (show Even (2:ℤ) by decide)
      ((Nat.mul_pos dp (Nat.succ_pos J)).ne')
    simp only [grid,PrimeFactors.SignedGridPrimePopulation.interiors,mem_union,mem_image] at mem
    rcases mem with (h|⟨y,h,rfl⟩)|⟨y,h,rfl⟩
    · exact ih h
    · exact (ih h).add ev
    · exact (ih h).sub ev

open SignedCrossedDigitGroups (group factor signedScale oddMagnitude)

private theorem odd_core {N d r : ℕ} (width : N<2^2048) (dp : 0<d) (nz : group N d r≠0) :
    ∃ t∈grid d (2048/d), (oddMagnitude (group N d r):ℤ)=|1+t| := by
  let ys := (target N).filter fun a=>a.1%d=r
  have eq : group N d r=value ys := filtered ..
  have order : ys.Pairwise (fun i j=>i.1<j.1) :=
    ((target_spec N).2.2.1.filter _).imp (by intro a b gap; omega)
  have bound (z : Digit) (hz : z∈ys) := SignedSliceHitPopulation.target_top width z (List.mem_filter.mp hz).1
  have residue (z : Digit) (hz : z∈ys) : z.1%d=r := by simpa using (List.mem_filter.mp hz).2
  obtain ⟨a,xs,cons⟩ : ∃ a xs, ys=a::xs := by
    cases cons : ys with
    | nil => exact False.elim (nz (by simp [eq,cons,value]))
    | cons a xs => exact ⟨_,_,rfl⟩
  rw [cons] at bound residue order eq
  obtain ⟨t,member,mag⟩ := PrimeFactors.SignedSliceHitPopulation.normalize dp a xs order
    (fun z hz => bound z (List.mem_cons_of_mem _ hz))
    (fun z hz => (residue a List.mem_cons_self).trans (residue z (List.mem_cons_of_mem _ hz)).symm)
  obtain ⟨u,eu⟩ := even_grid dp _ member
  have odd : Odd (1+t:ℤ) := ⟨u,by omega⟩
  refine ⟨t,member,?_⟩
  rw [oddMagnitude,eq,mag,Nat.mul_comm,FloorSquareShift.twoPart_odd_mul _ odd.natAbs,
    Nat.mul_div_cancel _ (Nat.two_pow_pos _),Int.natCast_natAbs]

private theorem scale_power (S : ℤ) : ∃ s v,signedScale S=sign s*2^v := by
  obtain ⟨v,_,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.gcd_dvd_right S.natAbs (2^S.natAbs.log2))
  change FloorSquareShift.twoPart S.natAbs=2^v at eq
  by_cases neg : S<0
  · exact ⟨false,v,by simp [signedScale,neg,sign,eq]⟩
  · exact ⟨true,v,by simp [signedScale,neg,sign,eq]⟩

/-- This covers an actual returned prime, even if the factor words and
their carries did not satisfy the hypotheses used to predict the split. -/
theorem actual_shape {N d r t p : ℕ} (width : N<2^2048) (dp : 0<d) (pp : p.Prime)
    (large : 2<p) (found : factor N d r t=p) : Shape d p := by
  obtain ⟨s,v,power⟩ := scale_power (group N d r)
  have eq : (p:ℤ)=oddMagnitude (group N d t)+sign s*(2:ℤ)^v := by
    simpa only [factor,power] using found.symm
  have nz : group N d t≠0 := by
    intro zero
    have mag := congrArg Int.natAbs eq
    have eqp : p=2^v := by
      cases s <;> simpa [zero,oddMagnitude,sign,Int.natAbs_pow] using mag
    have div : p∣2^v := eqp ▸ dvd_refl _
    exact large.ne' (Nat.prime_eq_prime_of_dvd_pow pp Nat.prime_two div)
  obtain ⟨u,member,mag⟩ := odd_core width dp nz
  exact ⟨_,u,member,s,v,by rwa [←mag]⟩

private noncomputable def allPool := pool 2 ∪ (Icc 3 1024).biUnion pool
def allSlots := slots 2+1022*slots 3

private theorem pool_capped {d : ℕ} (stride : 2≤d) : pool d⊆allPool := by
  rw [allPool]
  rcases eq_or_lt_of_le stride with eq|lt
  · exact eq ▸ subset_union_left
  · by_cases cap : d≤1024
    · exact (subset_biUnion_of_mem pool (mem_Icc.mpr ⟨lt,cap⟩)).trans subset_union_right
    · have eq : pool d=pool 1024 := by
        simp only [pool,Nat.div_eq_of_lt (show 1023<d by omega),show 1023/1024=0 by decide]
        rfl
      rw [eq]
      exact (subset_biUnion_of_mem pool (mem_Icc.mpr ⟨by decide,le_rfl⟩)).trans subset_union_right

private theorem allPool_size : allPool.card≤allSlots := by
  have tail := card_biUnion_le_card_mul (Icc 3 1024) pool (slots 3) (by
    intro d hd
    have quotient : 1023/d≤1023/3 := Nat.div_le_div_left (mem_Icc.mp hd).1 (by decide : 0<3)
    exact (pool_size _).trans (Nat.mul_le_mul_left 2049 (Nat.pow_le_pow_right (by decide) quotient)))
  rw [Nat.card_Icc] at tail
  exact (card_union_le ..).trans (Nat.add_le_add (pool_size 2) tail)

/-- Store the unordered pair of primes as a two-element subset. The
smaller-prime-first convention uniquely recovers the original labelled pair. -/
private theorem pairs_size (T : Finset (ℕ×ℕ)) (P : Finset ℕ) (n : ℕ) (cap : P.card≤n)
    (inside : ∀ z∈T,z.1∈P ∧ z.2∈P ∧ z.1<z.2) : T.card≤n.choose 2 := by
  let tag (z : ℕ×ℕ) : Finset ℕ := {z.1,z.2}
  have count := card_le_card_of_injOn (s:=T) (t:=P.powersetCard 2) tag (by
    intro z hz
    obtain ⟨p,q,lt⟩ := inside z hz
    refine mem_powersetCard.mpr ⟨?_,card_pair lt.ne⟩
    intro i hi
    rcases (show i=z.1 ∨ i=z.2 by simpa only [tag,mem_insert,mem_singleton] using hi) with rfl|rfl
    · exact p
    · exact q) (by
    intro u hu v hv eq
    have lt := (inside u hu).2.2
    have lt' := (inside v hv).2.2
    have first := (Finset.ext_iff.mp eq u.1).mp (by simp [tag])
    have last := (Finset.ext_iff.mp eq u.2).mp (by simp [tag])
    simp only [tag,mem_insert,mem_singleton] at first last
    exact Prod.ext (by omega) (by omega))
  rw [card_powersetCard] at count
  exact count.trans (Nat.choose_le_choose 2 cap)

noncomputable def shaped (d : ℕ) := eligible.filter fun z => Shape d z.1 ∧ Shape d z.2
noncomputable def allShapes := eligible.filter fun z =>
  (∃ d, 2≤d ∧ Shape d z.1) ∧ (∃ e, 2≤e ∧ Shape e z.2)

attribute [local irreducible] allPool allShapes shaped

private theorem widths {z : ℕ×ℕ} (hz : z∈eligible) :
    (2^1023≤z.1 ∧ z.1<2^1024) ∧ (2^1023≤z.2 ∧ z.2<2^1024) ∧ z.1<z.2 := by
  obtain ⟨_,_,lt,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec hz
  have qhi : z.2<2^1024 := hi.trans_eq (by decide +kernel)
  exact ⟨⟨lo,lt.trans qhi⟩,⟨lo.trans lt.le,qhi⟩,lt⟩

theorem fixed_count {d : ℕ} (dp : 0<d) : (shaped d).card≤(slots d).choose 2 := by
  apply pairs_size _ _ _ (pool_size d)
  intro z hz
  rw [shaped,mem_filter] at hz
  obtain ⟨pair,P,Q⟩ := hz
  obtain ⟨wp,wq,lt⟩ := widths pair
  exact ⟨covers wp dp P,covers wq dp Q,lt⟩

theorem union_count : allShapes.card≤allSlots.choose 2 := by
  apply pairs_size _ _ _ allPool_size
  intro z hz
  rw [allShapes,mem_filter] at hz
  obtain ⟨pair,⟨d,hd,P⟩,e,he,Q⟩ := hz
  obtain ⟨wp,wq,lt⟩ := widths pair
  exact ⟨pool_capped hd (covers wp (by omega) P),pool_capped he (covers wq (by omega) Q),lt⟩

/-- The factor-pair event is defined on the evaluated formula itself. Label
interchange accounts for the two possible assignments to the sorted primes. -/
def Returns (d p q : ℕ) : Prop := ∃ r t,
  factor (p*q) d r t=p ∧ factor (p*q) d t r=q

noncomputable def hits (d : ℕ) := eligible.filter fun z => Returns d z.1 z.2
noncomputable def anyHits := eligible.filter fun z => ∃ d, 2≤d ∧ Returns d z.1 z.2

private theorem actual_both {p q d : ℕ} (pair : (p,q)∈eligible) (dp : 0<d) (hit : Returns d p q) :
    Shape d p ∧ Shape d q := by
  obtain ⟨pp,qp,lt,_,_,_⟩ := PrimeGridWindowPopulation.pair_spec pair
  obtain ⟨wp,wq,_⟩ := widths pair
  have large : 2<2^1023 := by decide +kernel
  have width : p*q<2^2048 := by
    exact (Nat.mul_lt_mul_of_lt_of_le wp.2 wq.2.le (by positivity)).trans_eq (by decide +kernel)
  obtain ⟨r,t,one,two⟩ := hit
  exact ⟨actual_shape width dp pp (large.trans_le wp.1) one,
    actual_shape width dp qp (large.trans_le wq.1) two⟩

theorem fixed_hits {d : ℕ} (dp : 0<d) : hits d⊆shaped d := by
  rintro ⟨p,q⟩ h
  rw [hits,mem_filter] at h
  rw [shaped,mem_filter]
  exact ⟨h.1,actual_both h.1 dp h.2⟩

theorem any_hits : anyHits⊆allShapes := by
  rintro ⟨p,q⟩ h
  rw [anyHits,mem_filter] at h
  obtain ⟨pair,d,hd,hit⟩ := h
  obtain ⟨P,Q⟩ := actual_both pair (by omega) hit
  rw [allShapes,mem_filter]
  exact ⟨pair,⟨d,hd,P⟩,d,hd,Q⟩

/-- All positive-odd-core/correction explanations, even at independently
chosen strides on the two primes, occupy less than this fraction. -/
theorem shape_fraction : 2^380*allShapes.card<eligible.card := by
  have price : 21000000*(2^380*allSlots.choose 2)≤2^2046 := by
    rw [Nat.choose_two_right]; decide +kernel
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ union_count)).trans_lt
    (price.trans_lt ChebyshevPrimeSample.eligible_count))

theorem any_fraction : 2^380*anyHits.card<eligible.card :=
  (Nat.mul_le_mul_left _ (card_le_card any_hits)).trans_lt shape_fraction

theorem sixteen : 2^1800*(hits 16).card<eligible.card := by
  have price : 21000000*(2^1800*(slots 16).choose 2)≤2^2046 := by
    rw [Nat.choose_two_right]; decide +kernel
  have count := (card_le_card (fixed_hits (by decide : 0<16))).trans (fixed_count (by decide))
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ count)).trans_lt
    (price.trans_lt ChebyshevPrimeSample.eligible_count))

/-- A single formula output may already split the input by divisibility;
the companion can then be computed by division. This weaker event needs a
one-factor count and does not receive the squared two-output bound. -/
noncomputable def oneHit := eligible.filter fun z => ∃ d r t, 2≤d ∧
  (factor (z.1*z.2) d r t=z.1 ∨ factor (z.1*z.2) d r t=z.2)

theorem one_fraction : 2^186*oneHit.card<eligible.card := by
  let sort (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)
  have subset : oneHit⊆(allPool ×ˢ primes).image sort := by
    rintro ⟨p,q⟩ hit
    rw [oneHit,mem_filter] at hit
    obtain ⟨pair,d,r,t,hd,either⟩ := hit
    obtain ⟨pp,qp,lt,_⟩ := PrimeGridWindowPopulation.pair_spec pair
    obtain ⟨wp,wq,_⟩ := widths pair
    have width : p*q<2^2048 :=
      (Nat.mul_lt_mul_of_lt_of_le wp.2 wq.2.le (by positivity)).trans_eq (by decide +kernel)
    have large : 2<2^1023 := by decide +kernel
    have orderedPair : (p,q)∈ordered (fun _=>True) := by
      rw [eligible,sample,mem_filter] at pair
      exact pair.1
    obtain ⟨pm,qm,_⟩ := MixedPrefixSample.mem_ordered.mp orderedPair
    rcases either with eq|eq
    · have hp := pool_capped hd (covers wp (by omega) (actual_shape width (by omega) pp (large.trans_le wp.1) eq))
      exact mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,qm⟩,by simp [sort,lt.le]⟩
    · have hq := pool_capped hd (covers wq (by omega) (actual_shape width (by omega) qp (large.trans_le wq.1) eq))
      exact mem_image.mpr ⟨(q,p),mem_product.mpr ⟨hq,pm⟩,by simp [sort,min_eq_right lt.le,max_eq_left lt.le]⟩
  have count := (card_le_card subset).trans card_image_le
  rw [card_product] at count
  have cap := count.trans (Nat.mul_le_mul_right _ allPool_size)
  have low : 41056*(2^186*allSlots)≤X := by decide +kernel
  have num := (Nat.mul_le_mul_right primes.card low).trans_lt SquareRootPhasePopulation.marginal
  rw [Nat.mul_assoc] at num
  have h := Nat.lt_of_mul_lt_mul_left num
  rw [Nat.mul_assoc] at h
  exact (Nat.mul_le_mul_left _ cap).trans_lt h

/-- Sums of h correction residues, with zero padding for shorter words. -/
private noncomputable def sums : ℕ→Finset ℤ
  | 0 => {0}
  | h+1 => (corrections ×ˢ sums h).image (fun z=>z.1+z.2)

private theorem sums_size (h : ℕ) : (sums h).card≤2049^h := by
  induction h with
  | zero => simp [sums]
  | succ h ih =>
    refine card_image_le.trans ?_
    rw [card_product,pow_succ,Nat.mul_comm (2049^h)]
    exact Nat.mul_le_mul corrections_size ih

private theorem zero_sum (h : ℕ) : (0:ℤ)∈sums h := by
  induction h with
  | zero => simp [sums]
  | succ h ih =>
    rw [sums,mem_image]
    exact ⟨(0,0),mem_product.mpr ⟨by rw [corrections,mem_insert];exact Or.inl rfl,ih⟩,by simp⟩

private theorem many_corrections (s : Bool) (h : ℕ) (xs : List Digit) (len : xs.length≤h) :
    ∃ z∈sums h,sign s*value xs ≡ z [ZMOD M] := by
  induction h generalizing xs with
  | zero =>
    have nil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0,zero_sum _,by simp [nil,value]⟩
  | succ h ih =>
    cases xs with
    | nil => exact ⟨0,zero_sum _,by simp [value]⟩
    | cons x xs =>
      obtain ⟨b,hb,rest⟩ := ih xs (by simpa using len)
      obtain ⟨a,ha,first⟩ := correction (s==x.2) x.1
      have prod : sign (s==x.2)=sign s*sign x.2 := by cases s <;> cases x.2 <;> decide
      rw [prod] at first
      have bit : sign s*term x ≡ a [ZMOD M] := by simpa only [term,mul_assoc] using first
      refine ⟨a+b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
      change sign s*(term x+value xs) ≡ _ [ZMOD M]
      rw [mul_add]
      exact bit.add rest

/-- A signed correction word can have arbitrary sign, positions and
repeated exponents. The bound counts only its length. -/
def MultiShape (d h p : ℕ) : Prop := ∃ J t, t∈grid d J ∧ ∃ xs : List Digit,
  xs.length≤h ∧ (p:ℤ)=|1+t|+value xs

noncomputable def multiHits (d h : ℕ) := eligible.filter fun z => MultiShape d h z.1 ∧ MultiShape d h z.2

theorem multi_count {d : ℕ} (dp : 0<d) (h : ℕ) :
    (multiHits d h).card≤(2049^h*3^(1023/d)).choose 2 := by
  let P := (grid d (1023/d) ×ˢ sums h).image fun z => upper (1+z.1+z.2)
  have size : P.card≤2049^h*3^(1023/d) := by
    refine card_image_le.trans ?_
    rw [card_product,Nat.mul_comm (2049^h)]
    exact Nat.mul_le_mul (PrimeFactors.SignedGridPrimePopulation.interiors_size ..) (sums_size h)
  have inside {p : ℕ} (width : 2^1023≤p ∧ p<2^1024) (hit : MultiShape d h p) : p∈P := by
    obtain ⟨J,t,ht,xs,len,eq⟩ := hit
    obtain ⟨x,hx,base⟩ := truncate dp J ht
    have first := base.add_left (1:ℤ)
    rcases le_or_gt 0 (1+t) with pos|neg
    · obtain ⟨z,hz,step⟩ := many_corrections true h xs len
      simp only [sign,if_true,one_mul] at step
      rw [abs_of_nonneg pos] at eq
      exact mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,
        (upper_congr (first.add step)).symm.trans ((congrArg upper eq.symm).trans (upper_nat width))⟩
    · obtain ⟨z,hz,step⟩ := many_corrections false h xs len
      simp only [sign,Bool.false_eq_true,if_false,neg_one_mul] at step
      rw [abs_of_neg neg] at eq
      have reflect : -(p:ℤ)=1+t+ -value xs := by rw [eq]; ring
      exact mem_image.mpr ⟨(x,z),mem_product.mpr ⟨hx,hz⟩,(upper_congr (first.add step)).symm.trans
        ((congrArg upper reflect.symm).trans ((upper_neg _).trans (upper_nat width)))⟩
  apply pairs_size _ P _ size
  intro z hz
  rw [multiHits,mem_filter] at hz
  obtain ⟨pair,P,Q⟩ := hz
  obtain ⟨wp,wq,lt⟩ := widths pair
  exact ⟨inside wp P,inside wq Q,lt⟩

end PrimeFactors.SignedCrossedGroupPopulation
