import PrimeFactors.SignedMaskPopulation
import PrimeFactors.SignedMaskRunCount
import Mathlib.Combinatorics.Pigeonhole

/-! # Integer weights on the signed binary digits of a product

Subtracting a constant multiple of the product preserves the gcd and
removes the low positions where that coefficient occurs. The remaining
low trits obey the nonadjacency constraint of the canonical word. -/
namespace PrimeFactors.SignedWeightedMaskPopulation
open Finset SignedBinaryWeight SignedMaskEncoding MixedPrefixSample PrimeGridWindowPopulation
open SignedMaskPopulation (Proper)
open private PrimeFactors.PrimeGridWindowPopulation.bounds from PrimeFactors.PrimeGridWindowPopulation
open private PrimeFactors.SignedMaskPopulation.divisors PrimeFactors.SignedMaskPopulation.window_unique
  PrimeFactors.SignedMaskPopulation.factor_of_proper from PrimeFactors.SignedMaskPopulation
open scoped Classical

set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] products eligible sample ordered primes

/-- Each position contributes its own integer weight times its signed power. -/
noncomputable def readWord (w : ℕ→ℤ) (xs : List Digit) : ℤ :=
  (xs.map (fun x => w x.1*term x)).sum

noncomputable def read (w : ℕ→ℤ) (n : ℕ) := readWord w (target n)
noncomputable def hits (w : ℕ→ℤ) := products.filter (fun n => Proper n (read w n))

private theorem shift_word (w : ℕ→ℤ) (c : ℤ) (xs : List Digit) :
    readWord (fun i => w i-c) xs=readWord w xs-c*value xs := by
  induction xs with
  | nil => simp [readWord,value]
  | cons x xs ih =>
    change (w x.1-c)*term x+readWord (fun i => w i-c) xs=w x.1*term x+readWord w xs-c*(term x+value xs)
    rw [ih]
    ring

theorem gcd_shift (n : ℕ) (s c : ℤ) : Int.gcd n (s-c*n)=Int.gcd n s := by
  apply Nat.dvd_antisymm <;> apply Int.ofNat_dvd.mp
  · apply Int.dvd_coe_gcd Int.gcd_dvd_left
    have d := dvd_add (Int.gcd_dvd_right (a:=(n:ℤ)) (b:=s-c*n))
      (dvd_mul_of_dvd_right (Int.gcd_dvd_left (a:=(n:ℤ)) (b:=s-c*n)) c)
    simpa using d
  · exact Int.dvd_coe_gcd Int.gcd_dvd_left
      (dvd_sub Int.gcd_dvd_right (dvd_mul_of_dvd_right Int.gcd_dvd_left c))

theorem shift (w : ℕ→ℤ) (c : ℤ) (n : ℕ) :
    Proper n (read (fun i => w i-c) n) ↔ Proper n (read w n) := by
  simp only [Proper,read,shift_word,(target_spec n).1,gcd_shift]

/-- At most two 1024-bit primes divide a nonzero readout below their triple
product. For a zero readout the proper-gcd event is empty. -/
private theorem divisor_count {s : ℤ} (small : |s|<(2:ℤ)^3069) :
    (PrimeFactors.SignedMaskPopulation.divisors s).card≤2 := by
  let S := PrimeFactors.SignedMaskPopulation.divisors s
  by_cases zero : s.natAbs=0
  · simp [PrimeFactors.SignedMaskPopulation.divisors,zero]
  have sub : S⊆s.natAbs.primeFactors := filter_subset ..
  have divides := (prod_dvd_prod_of_subset S s.natAbs.primeFactors id sub).trans
    (Nat.prod_primeFactors_dvd s.natAbs)
  have lower : X^S.card≤∏ p∈S,p := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => X) fun p hp => (mem_filter.mp hp).2
  have small' : s.natAbs<2^3069 := by exact_mod_cast (Int.natCast_natAbs s ▸ small)
  have le : (2:ℕ)^(1023*S.card)<2^3069 := by
    rw [pow_mul]
    exact (lower.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) divides)).trans_lt small'
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp le
  change S.card≤2
  omega

private theorem product_odd {n : ℕ} (hn : n∈products) : Odd n := by
  rw [products] at hn
  obtain ⟨⟨p,q⟩,hpq,eq⟩ := mem_image.mp hn
  change p*q=n at eq
  obtain ⟨pp,qp,ord,lo,_⟩ := pair_spec hpq
  have big : 2<X := by decide +kernel
  rw [←eq]
  exact (pp.odd_of_ne_two (big.trans_le lo).ne').mul
    (qp.odd_of_ne_two (((big.trans_le lo).trans ord).ne'))

/-- Each possible readout gives at most four products per upper-word
interval. The odd cofactor can occupy only two classes modulo four. -/
theorem wide_fiber (T : Finset ℕ) (s a : ℤ) (small : |s|<(2:ℤ)^3069)
    (spec : ∀ n∈T, n∈products ∧ Proper n s ∧ |(n:ℤ)-a|<2^1024) : T.card≤4 := by
  let key (n : ℕ) := (Int.gcd n s,n/(Int.gcd n s)%4)
  have get {n} (hn : n∈T) := PrimeFactors.SignedMaskPopulation.factor_of_proper
    (spec n hn).1 (spec n hn).2.1
  have inSet (n : ℕ) (hn : n∈T) : key n∈PrimeFactors.SignedMaskPopulation.divisors s ×ˢ ({1,3}:Finset ℕ) := by
    refine mem_product.mpr ⟨(get hn).1,?_⟩
    have odd := product_odd (spec n hn).1
    rw [←Nat.div_mul_cancel (get hn).2] at odd
    have cof := Nat.odd_mul.mp odd |>.1
    obtain ⟨w,eq⟩ := cof
    simp only [key,mem_insert,mem_singleton]
    omega
  have inj : Set.InjOn key T := by
    intro n hn m hm same
    have eq : Int.gcd n s=Int.gcd m s := congrArg Prod.fst same
    have modEq := congrArg Prod.snd same
    change n/(Int.gcd n s)%4=m/(Int.gcd m s)%4 at modEq
    rw [←eq] at modEq
    exact PrimeFactors.SignedMaskPopulation.window_unique (mem_filter.mp (get hn).1).2
      (get hn).2 (eq ▸ (get hm).2) (spec _ hn).2.2 (spec _ hm).2.2 modEq
  have count := card_le_card_of_injOn key inSet inj
  rw [card_product,card_pair (by decide : (1:ℕ)≠3)] at count
  exact count.trans (Nat.mul_le_mul_right 2 (divisor_count small))

def keep (w : ℕ→ℤ) (c : ℤ) (i : ℕ) : Bool := decide (w i≠c)
private def color (w : ℕ→ℤ) (v : ℤ) (i : ℕ) : Bool := decide (w i=v)

/-- Group a weighted readout by its finite coefficient alphabet. -/
private theorem grouped (w : ℕ→ℤ) (A : Finset ℤ) (xs : List Digit) (all : ∀ i,w i∈A) :
    readWord w xs=∑ v∈A,v*value (xs.filter fun x => color w v x.1) := by
  induction xs with
  | nil => simp [readWord,value]
  | cons x xs ih =>
    have step (v : ℤ) :
        v*value ((x::xs).filter fun z => color w v z.1)=
          (if v=w x.1 then w x.1*term x else 0)+v*value (xs.filter fun z => color w v z.1) := by
      by_cases h : w x.1=v
      · subst v
        simp [List.filter_cons,color,value,mul_add]
      · simp [List.filter_cons,color,h,Ne.symm h]
    simp_rw [step]
    simp only [sum_add_distrib,sum_ite_eq',all,if_true]
    exact congrArg (w x.1*term x+·) ih

/-- The nonzero coefficient classes each restrict the same recorded low
digits. The upper component of each code is independent of the mask. -/
private theorem code_restrict {f g : ℕ→Bool} (sub : ∀ i,g i=true → f i=true)
    {n m : ℕ} (eq : code f n=code f m) : code g n=code g m := by
  apply Prod.ext
  · have same : (code f n).1=(code f m).1 := congrArg Prod.fst eq
    exact same
  · funext i
    have hi := mem_filter.mp i.property
    let j : ↥(lowPositions f) := ⟨i.val,mem_filter.mpr ⟨hi.1,sub i.val hi.2⟩⟩
    exact congrFun (congrArg Prod.snd eq) j

private theorem decomposition (w : ℕ→ℤ) (c : ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (n : ℕ) :
    read (fun i => w i-c) n=∑ v∈A,(v-c)*selected (color w v) n := by
  have weights := grouped w A (target n) all
  have total : ∑ v∈A,selected (color w v) n=value (target n) := by
    unfold selected
    generalize target n=xs
    induction xs with
    | nil => simp [value]
    | cons x xs ih =>
      have step (v : ℤ) : value ((x::xs).filter fun z => color w v z.1)=
          (if v=w x.1 then term x else 0)+value (xs.filter fun z => color w v z.1) := by
        by_cases h : w x.1=v
        · subst v; simp [List.filter_cons,color,value]
        · simp [List.filter_cons,color,h,Ne.symm h]
      simp_rw [step]
      rw [sum_add_distrib,ih]
      simp [all,value]
  simp only [read,shift_word,weights,sub_mul,sum_sub_distrib,←mul_sum,total]
  rfl

theorem same_read {w : ℕ→ℤ} {c : ℤ} {A : Finset ℤ} (all : ∀ i,w i∈A)
    {n m : ℕ} (wn : n<2^2048) (wm : m<2^2048) (eq : code (keep w c) n=code (keep w c) m) :
    read (fun i => w i-c) n=read (fun i => w i-c) m := by
  rw [decomposition _ _ _ all,decomposition _ _ _ all]
  apply sum_congr rfl
  intro v _
  by_cases h : v=c
  · simp [h]
  · have ec := code_restrict (g:=color w v) (f:=keep w c) (by
      intro i pick; simpa [keep,color] using (show w i≠c from (of_decide_eq_true pick) ▸ h)) eq
    rw [selected_eq_decode _ wn,selected_eq_decode _ wm,ec]

private noncomputable def positiveWord (xs : List Digit) := xs.map fun x => (x.1,true)

private theorem mass_bound (w : ℕ→ℤ) (D : ℕ) (bound : ∀ i, |w i|≤D) (xs : List Digit) :
    |readWord w xs|≤D*value (positiveWord xs) := by
  induction xs with
  | nil => simp [readWord,positiveWord,value]
  | cons x xs ih =>
    have mag : |term x|=(2:ℤ)^x.1 := by
      cases h : x.2 <;> simp [term,sign,h,abs_of_nonneg (show (0:ℤ)≤2^x.1 by positivity)]
    change |w x.1*term x+readWord w xs|≤D*(term (x.1,true)+value (positiveWord xs))
    rw [mul_add]
    refine (abs_add_le ..).trans (add_le_add ?_ ih)
    rw [abs_mul,mag]
    simpa [term,sign] using mul_le_mul_of_nonneg_right (bound x.1) (show (0:ℤ)≤2^x.1 by positivity)

/-- The absolute readout is bounded uniformly across every possible
canonical sign pattern. Taking D=2 gives at most 2^2050. -/
theorem magnitude (w : ℕ→ℤ) (D : ℕ) (bound : ∀ i, |w i|≤D) {n : ℕ} (width : n<2^2048) :
    |read w n|≤D*(2:ℤ)^2049 := by
  have top := SignedDigitResidueRead.coefficient_height (target_spec n).2.2.1 (w:=2048)
    (show |value (target n)|≤2^2048 by
      rw [(target_spec n).1,abs_of_nonneg (Int.natCast_nonneg n)];exact_mod_cast width.le)
  have room : |value (positiveWord (target n))|<(2:ℤ)^2049 := by
    apply SignedFourDigitWindow.abs_value_lt
    · apply List.pairwise_map.mpr
      exact (target_spec n).2.2.1.imp (by intro a b gap; dsimp; omega)
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact Nat.lt_succ_of_le (top x hx)
  exact (mass_bound w D bound _).trans (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans room.le) (Int.natCast_nonneg _))

private noncomputable def heads := (univ : Finset (Fin (2^1024+1))).filter (fun h => 2^1023≤h.val)

private theorem head_in {n : ℕ} (hn : n∈products) (f : ℕ→Bool) : (code f n).1∈heads := by
  obtain ⟨lower,width⟩ := PrimeFactors.PrimeGridWindowPopulation.bounds hn
  have near := (abs_lt.mp (near_center f width)).2
  have lo : (2:ℤ)^2047≤n := by exact_mod_cast lower
  have split : (2:ℤ)^2047=2^1024*2^1023 := by rw [←pow_add]
  rw [split] at lo
  change (n:ℤ)-2^1024*((code f n).1.val:ℤ)<2^1024 at near
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

private theorem heads_size : heads.card≤2^1023+1 := by
  have count := card_le_card_of_injOn (s:=heads) (t:=Icc (2^1023) (2^1024)) Fin.val
    (by intro h hh; exact mem_Icc.mpr ⟨(mem_filter.mp hh).2,Nat.le_of_lt_succ h.isLt⟩)
    (fun _ _ _ _ eq => Fin.ext eq)
  exact count.trans_eq (by rw [Nat.card_Icc];decide +kernel)

noncomputable def observed (w : ℕ→ℤ) (c : ℤ) := (hits w).image fun n => (code (keep w c) n).2

private theorem hits_mem {w : ℕ→ℤ} {n : ℕ} (hn : n∈hits w) :
    n∈products ∧ Proper n (read w n) := mem_filter.mp hn

private theorem obs_mem {w : ℕ→ℤ} {c : ℤ} {n : ℕ} (hn : n∈hits w) :
    (code (keep w c) n).2∈observed w c := mem_image_of_mem _ hn

attribute [local irreducible] heads hits observed

/-- Count by upper integer and the actual partial trit words on the low
positions whose coefficients survive subtraction of c. -/
theorem count (w : ℕ→ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (c : ℤ)
    (size : ∀ n∈products, |read (fun i => w i-c) n|<(2:ℤ)^3069) :
    (hits w).card ≤ 4*((2^1023+1)*(observed w c).card) := by
  let f := keep w c
  have bounded := card_le_mul_card_image_of_maps_to (s:=hits w) (t:=heads ×ˢ observed w c)
    (f:=code f) (by intro n hn; exact mem_product.mpr ⟨head_in (hits_mem hn).1 f,
        obs_mem (c:=c) hn⟩) 4 (by
      intro b _
      let F := (hits w).filter fun n => code f n=b
      rcases F.eq_empty_or_nonempty with empty|⟨m,hm⟩
      · change F.card≤4; simp [empty]
      · obtain ⟨mhit,meq⟩ := mem_filter.mp hm
        have mp := (hits_mem mhit).1
        apply wide_fiber F (read (fun i => w i-c) m) (center f b) (size m mp)
        intro n hn
        obtain ⟨nhit,neq⟩ := mem_filter.mp hn
        obtain ⟨np,nok⟩ := hits_mem nhit
        have nw := (PrimeFactors.PrimeGridWindowPopulation.bounds np).2
        have mw := (PrimeFactors.PrimeGridWindowPopulation.bounds mp).2
        have rEq := same_read all nw mw (neq.trans meq.symm)
        exact ⟨np,rEq ▸ (shift w c n).mpr nok,neq ▸ near_center f nw⟩)
  rw [card_product] at bounded
  exact bounded.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ heads_size))

/-- If the alphabet cannot cover 1024 positions with at most h copies of
each coefficient, some shift leaves at most 1023−h nonzero low coefficients. -/
theorem frequent (w : ℕ→ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (h : ℕ)
    (alphabet : A.card*h<1024) : ∃ c∈A,(lowPositions (keep w c)).card≤1023-h := by
  obtain ⟨c,hc,many⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s:=range 1024)
    (f:=w) (fun i _ => all i) (by simpa using alphabet)
  have total := filter_card_add_filter_neg_card_eq_card (s:=range 1024) (fun i => w i=c)
  simp only [card_range] at total
  refine ⟨c,hc,?_⟩
  have eq : lowPositions (keep w c)=(range 1024).filter (fun a => ¬w a=c) := by
    ext i; simp [lowPositions, keep]
  rw [eq]
  omega

/-- Upper bound on the number of eligible products when at least h+1
low coefficients can be removed. L further positions may be recorded and
there are at most 1025−L runs separated by the removed positions. -/
def capacityFor (h : ℕ) : ℕ :=
  let L := 1023-h
  let r := 1024-L+1
  4*((2^1023+1)*((2^L*3^r)/2^r))

/-- The alphabet cardinality controls the number of low positions remaining
after subtraction. Its diameter controls the size of the shifted readout.
Nonadjacency is included for every alphabet. -/
theorem alphabet_count (w : ℕ→ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (D h : ℕ)
    (spread : ∀ u∈A, ∀ v∈A, |u-v|≤D)
    (height : D<2^1020) (few : A.card*h<1024) : (hits w).card ≤ capacityFor h := by
  obtain ⟨c,hc,small⟩ := frequent w A all h few
  have above : (D:ℤ)*2^2049<2^3069 := by
    have grow := mul_lt_mul_of_pos_right (show (D:ℤ)<2^1020 by exact_mod_cast height) (by positivity : 0<(2:ℤ)^2049)
    simpa only [←pow_add] using grow
  have cap := count w A all c (by
    intro n hn
    exact (magnitude _ D (fun i => spread _ (all i) c hc)
      (PrimeFactors.PrimeGridWindowPopulation.bounds hn).2).trans_lt above)
  have size := SignedMaskRunCount.padded_bound (P:=lowPositions (keep w c))
    (filter_subset ..) small (by omega) (observed w c) (by
      intro v hv
      rw [observed] at hv
      obtain ⟨n,_,rfl⟩ := mem_image.mp hv
      exact SignedMaskRunCount.code_separated _ _)
  exact cap.trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _
    ((Nat.le_div_iff_mul_le (by positivity)).mpr size)))

/-- The full ternary coefficient class includes zero on arbitrary positions. -/
def Ternary (w : ℕ→ℤ) : Prop := ∀ i, |w i|≤1

abbrev ternaryCapacity : ℕ := capacityFor 341

theorem ternary_count (w : ℕ→ℤ) (ternary : Ternary w) : (hits w).card≤ternaryCapacity := by
  let A : Finset ℤ := {-1,0,1}
  have all (i : ℕ) : w i∈A := by
    have := abs_le.mp (ternary i)
    simp only [A,mem_insert,mem_singleton]
    omega
  apply alphabet_count w A all 2 341 _ (by decide +kernel) (by decide)
  intro u hu v hv
  simp only [A,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> decide

private theorem fraction {w : ℕ→ℤ} {h e : ℕ} (size : (hits w).card≤capacityFor h)
    (numerical : 21000000*(2^e*capacityFor h)≤2^2046) : 2^e*(hits w).card<eligible.card :=
  Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt
    (numerical.trans_lt ChebyshevPrimeSample.eligible_count))

/-- A fixed ternary weighted sum yields a proper gcd for fewer than one in
2^114 eligible products. Digits outside the common coefficient class have
at most 682 active low positions and at most 343 runs after padding. -/
theorem ternary_fraction (w : ℕ→ℤ) (ternary : Ternary w) :
    2^114*(hits w).card<eligible.card :=
  fraction (ternary_count w ternary) (by decide +kernel)

/-- Four arbitrary integer values, subject to the same diameter limit. -/
theorem four_values (w : ℕ→ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (D : ℕ)
    (spread : ∀ u∈A, ∀ v∈A, |u-v|≤D) (height : D<2^1020) (four : A.card≤4) :
    2^78*(hits w).card<eligible.card :=
  fraction (alphabet_count w A all D 255 spread height (by omega)) (by decide +kernel)

/-- Eight arbitrary integer values, subject to the same diameter limit. -/
theorem eight_values (w : ℕ→ℤ) (A : Finset ℤ) (all : ∀ i,w i∈A) (D : ℕ)
    (spread : ∀ u∈A, ∀ v∈A, |u-v|≤D) (height : D<2^1020) (eight : A.card≤8) :
    2^25*(hits w).card<eligible.card :=
  fraction (alphabet_count w A all D 127 spread height (by omega)) (by decide +kernel)

theorem library_count {ι : Type*} (K : Finset ι) (w : ι→ℕ→ℤ)
    (all : ∀ i∈K, Ternary (w i)) :
    (K.biUnion (fun i => hits (w i))).card ≤ K.card*ternaryCapacity :=
  card_biUnion_le_card_mul _ _ _ (fun i hi => ternary_count _ (all i hi))

end PrimeFactors.SignedWeightedMaskPopulation
