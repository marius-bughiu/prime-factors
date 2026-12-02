import PrimeFactors.EarlyOddGridPopulation
import PrimeFactors.OddPrefixWindowCompetitors
import Mathlib.NumberTheory.ArithmeticFunction

/-! # Divisors give indistinguishable signed pairs in an early odd-grid window -/

namespace PrimeFactors.OddPrefixDivisorObstruction

open Finset OddPrefixShiftKernel OddPrefixWindowCompetitors
open scoped Classical
open private PrimeFactors.OddGridProfileMultiplicity.signed_word
  from PrimeFactors.OddGridProfileMultiplicity

abbrev U (d : ℕ) := (ZMod d)ˣ

/-- Only coprime inputs are used. A total map keeps the finite images simple. -/
noncomputable def ending (d a : ℕ) : U d :=
  if h : a.Coprime d then ZMod.unitOfCoprime a h else 1

private theorem cop {d a : ℕ} [hp : Fact d.Prime] (pos : 0<a) (small : a<d) :
    a.Coprime d :=
  (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm

private theorem val_ending {d a : ℕ} [Fact d.Prime] (pos : 0<a) (small : a<d) :
    (ending d a).val=(a:ZMod d) := by
  rw [ending,dif_pos (cop pos small),ZMod.coe_unitOfCoprime]

private theorem split {R a : ℕ} (h : a∈R.divisors) :
    R/a∈R.divisors ∧ a*(R/a)=R ∧ R/(R/a)=a := by
  obtain ⟨dvd,nz⟩:=Nat.mem_divisors.mp h
  have prod:=Nat.mul_div_cancel' dvd
  exact ⟨Nat.mem_divisors.mpr ⟨⟨a,by rw [mul_comm,prod]⟩,nz⟩,prod,Nat.div_div_self dvd nz⟩

private theorem below_modulus {d j x : ℕ} [hp : Fact d.Prime] (jp : j<d)
    (xp : 0<x) (small : x<d) (le : j*x≤d) : j*x<d := by
  by_contra! h
  have eq : j*x=d:=by omega
  rcases hp.out.dvd_mul.mp (show d∣j*x by rw [eq]) with hj|hx
  · rcases Nat.eq_zero_or_pos j with rfl|jp'
    · simp at eq; omega
    · exact Nat.not_dvd_of_pos_of_lt jp' jp hj
  · exact Nat.not_dvd_of_pos_of_lt xp small hx

private theorem zero_columns {d H a b : ℕ} [hp : Fact d.Prime]
    (wide : 2*H<d) (ao : Odd a) (bo : Odd b) (ah : a≤H) (bh : b≤H)
    {j : ℕ} (stop : j≤d/H) :
    column (ending d a) (j:ZMod d)+column (ending d b) (j:ZMod d)=0 := by
  have ap : 0<a:=Nat.pos_of_ne_zero (fun e=>by simp [e] at ao)
  have bp : 0<b:=Nat.pos_of_ne_zero (fun e=>by simp [e] at bo)
  have jh : j*H≤d:=le_trans (Nat.mul_le_mul_right H stop) (Nat.div_mul_le_self ..)
  by_cases atEnd : j=d
  · simp [atEnd,column]
  have jp : j≤d:=by simpa using le_trans (Nat.mul_le_mul_left j (show 1≤H by omega)) jh
  have val (x : ℕ) (xp : 0<x) (xh : x≤H) (xo : Odd x) :
      column (ending d x) (j:ZMod d)=(j:ZMod 2) := by
    have le:=le_trans (Nat.mul_le_mul_left j xh) jh
    have strict:=below_modulus (by omega : j<d) xp (by omega) le
    rw [column,val_ending xp (by omega),←Nat.cast_mul,ZMod.val_natCast,Nat.mod_eq_of_lt strict,
      Nat.cast_mul,show (x:ZMod 2)=1 from (ZMod.natCast_eq_natCast_iff x 1 2).mpr
        (Nat.odd_iff.mp xo),mul_one]
  rw [val a ap ah ao,val b bp bh bo,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

private theorem product {d H R a : ℕ} [Fact d.Prime] (wide : 2*H<d) (small : R≤H)
    (divisor : a∈R.divisors) :
    ending d a*ending d (R/a)=ending d R := by
  obtain ⟨hb,prod,_⟩:=split divisor
  have ap:=Nat.pos_of_mem_divisors divisor
  have bp:=Nat.pos_of_mem_divisors hb
  have al:=Nat.divisor_le divisor
  have bl:=Nat.divisor_le hb
  apply Units.ext
  rw [Units.val_mul,val_ending ap (by omega),val_ending bp (by omega),
    val_ending (by omega) (by omega),←Nat.cast_mul,prod]

/-- Every divisor pair and its simultaneous negative give the zero factor column. -/
theorem divisor_columns {d H R a : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 2*H<d)
    (ro : Odd R) (small : R≤H) (divisor : a∈R.divisors) {j : ℕ} (stop : j≤d/H) :
    column (ending d a) (j:ZMod d)+column (ending d (R/a)) (j:ZMod d)=0 ∧
    column (-ending d a) (j:ZMod d)+column (-ending d (R/a)) (j:ZMod d)=0 := by
  obtain ⟨hb,prod,_⟩:=split divisor
  have odds:=Nat.odd_mul.mp (prod.symm ▸ ro : Odd (a*(R/a)))
  have eq:=zero_columns wide odds.1 odds.2 ((Nat.divisor_le divisor).trans small)
    ((Nat.divisor_le hb).trans small) stop
  exact ⟨eq,(congrFun (PrimeFactors.OddGridProfileMultiplicity.signed_word odd _ _) (j:ZMod d)).trans eq⟩

/-- The two signs of every positive divisor, as ordered first endings. -/
noncomputable def signed (d R : ℕ) : Finset (ZMod d) :=
  R.divisors.image (fun a : ℕ=>(a:ZMod d)) ∪ R.divisors.image (fun a : ℕ=>-(a:ZMod d))

private theorem cast_inj {d a b : ℕ} (ha : a<d) (hb : b<d) (eq : (a:ZMod d)=(b:ZMod d)) : a=b :=
  ((ZMod.natCast_eq_natCast_iff ..).mp eq).eq_of_lt_of_lt ha hb

private theorem not_opposite {d H a b : ℕ} [NeZero d] (wide : 2*H<d) (ap : 0<a)
    (ah : a≤H) (bh : b≤H) : (a:ZMod d)≠-(b:ZMod d) := by
  intro eq
  have sum : ((a+b:ℕ):ZMod d)=0:=by simp [Nat.cast_add,eq]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp sum)

/-- Opposite signs never intersect when all divisors lie below half the modulus. -/
theorem signed_card {d H R : ℕ} [NeZero d] (wide : 2*H<d) (small : R≤H) :
    (signed d R).card=2*R.divisors.card := by
  have bounds {a : ℕ} (h : a∈R.divisors) := (Nat.divisor_le h).trans small
  have inj : Set.InjOn (fun a : ℕ=>(a:ZMod d)) (R.divisors: Set ℕ) :=
    fun a ha b hb eq=>cast_inj (by have:=bounds ha; omega) (by have:=bounds hb; omega) eq
  have dis : Disjoint (R.divisors.image (fun a : ℕ=>(a:ZMod d)))
      (R.divisors.image (fun a : ℕ=>-(a:ZMod d))) := by
    refine disjoint_left.mpr ?_
    rintro x ha hb
    obtain ⟨a,divA,rfl⟩:=mem_image.mp ha
    obtain ⟨b,divB,eq⟩:=mem_image.mp hb
    exact not_opposite wide (Nat.pos_of_mem_divisors divA) (bounds divA) (bounds divB) eq.symm
  rw [signed,card_union_of_disjoint dis,card_image_of_injOn inj,card_image_of_injOn
    (show Set.InjOn (fun a : ℕ=>-(a:ZMod d)) (R.divisors: Set ℕ) from
      fun _ ha _ hb eq=>inj ha hb (neg_injective eq)),two_mul]

/-- The signed divisors lie in one concrete measurement class. -/
theorem signed_subset {d H R : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 2*H<d)
    (ro : Odd R) (small : R≤H) :
    signed d R⊆competitors (d/H) (ending d 1) (ending d R) := by
  have nz : R≠0:=fun e=>by simp [e] at ro
  have one : 1∈R.divisors:=Nat.one_mem_divisors.mpr nz
  have base {j : ℕ} (stop : j≤d/H) : column (ending d 1) (j:ZMod d)+column (ending d R) (j:ZMod d)=0 :=
    by simpa using (divisor_columns odd wide ro small one stop).1
  have ref : ending d 1*ending d R=ending d R:=by simpa using product wide small one
  intro x hx
  simp only [competitors,mem_filter,mem_univ,true_and]
  rcases mem_union.mp hx with hp|hn
  · obtain ⟨a,ha,rfl⟩:=mem_image.mp hp
    refine ⟨ending d a,ending d (R/a),val_ending (Nat.pos_of_mem_divisors ha)
      (by have:=Nat.divisor_le ha; omega),(product wide small ha).trans ref.symm,?_⟩
    exact fun j _ stop=>(base stop).trans (divisor_columns odd wide ro small ha stop).1.symm
  · obtain ⟨a,ha,rfl⟩:=mem_image.mp hn
    refine ⟨-ending d a,-ending d (R/a),?_,?_,?_⟩
    · simp [val_ending (Nat.pos_of_mem_divisors ha) (by have:=Nat.divisor_le ha; omega : a<d)]
    · calc
        _ = ending d a*ending d (R/a) := by apply Units.ext; simp
        _ = _ := (product wide small ha).trans ref.symm
    · exact fun j _ stop=>(base stop).trans (divisor_columns odd wide ro small ha stop).2.symm

/-- Lower bound for the same competitor set as the upper bound for a fractional scan. -/
theorem ordered_lower {d H R : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 2*H<d)
    (ro : Odd R) (small : R≤H) :
    2*R.divisors.card≤(competitors (d/H) (ending d 1) (ending d R)).card := by
  rw [←signed_card wide small]
  exact card_le_card (signed_subset odd wide ro small)

/-- One positive representative per swap, with the smaller divisor first. -/
noncomputable def representatives (R : ℕ) := R.divisors.filter fun a=>a≤R/a

theorem representatives_lower (R : ℕ) :
    R.divisors.card≤2*(representatives R).card := by
  have cover : R.divisors⊆representatives R ∪ (representatives R).image (R/·) := by
    intro a ha
    obtain ⟨hb,_,back⟩:=split ha
    by_cases small : a≤R/a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,small⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨R/a,mem_filter.mpr ⟨hb,by omega⟩,back⟩
  exact (card_le_card cover).trans ((card_union_le ..).trans (by
    have := card_image_le (s:=representatives R) (f:=fun a=>R/a)
    omega))

/-- Different smaller coordinates are inequivalent even after allowing both
swap and simultaneous negation. -/
theorem representatives_distinct {d H R a c : ℕ} [Fact d.Prime]
    (wide : 2*H<d) (small : R≤H) (ha : a∈representatives R) (hc : c∈representatives R)
    (same : Equivalent (ending d a) (ending d (R/a)) (ending d c) (ending d (R/c))) :
    a=c := by
  obtain ⟨ha,asort⟩:=mem_filter.mp ha
  obtain ⟨hc,csort⟩:=mem_filter.mp hc
  have cast {x : ℕ} (h : x∈R.divisors) :=
    val_ending (d:=d) (Nat.pos_of_mem_divisors h) (by have:=Nat.divisor_le h; omega)
  have agree {x y : ℕ} (hx : x∈R.divisors) (hy : y∈R.divisors)
      (eq : ending d x=ending d y) : x=y := by
    have e:=congrArg Units.val eq
    rw [cast hx,cast hy] at e
    exact cast_inj (by have:=Nat.divisor_le hx; omega) (by have:=Nat.divisor_le hy; omega) e
  have differ {x y : ℕ} (hx : x∈R.divisors) (hy : y∈R.divisors)
      (eq : ending d x= -ending d y) : False := by
    have e:=congrArg Units.val eq
    rw [cast hx,Units.val_neg,cast hy] at e
    exact not_opposite wide (Nat.pos_of_mem_divisors hx) ((Nat.divisor_le hx).trans small)
      ((Nat.divisor_le hy).trans small) e
  rcases same with eq|swap|neg|negSwap
  · exact agree ha hc eq.1
  · have := agree ha (split hc).1 swap.1
    have := agree (split ha).1 hc swap.2
    omega
  · exact (differ ha hc neg.1).elim
  · exact (differ ha (split hc).1 negSwap.1).elim

/-- For this small positive public residue, the common raw word itself is zero. -/
theorem public_word_zero {d H R : ℕ} [Fact d.Prime] (wide : 2*H<d)
    (rp : 0<R) (small : R≤H) : EarlyOddGridPopulation.addPublic d (d/H) R 0=0 := by
  funext i
  let j:=i.val+1
  have jh : j*H≤d:=le_trans (Nat.mul_le_mul_right H (Nat.succ_le_of_lt i.isLt))
    (Nat.div_mul_le_self ..)
  have jr : j*R≤d:=le_trans (Nat.mul_le_mul_left j small) jh
  have jle : j≤d:=by simpa using le_trans (Nat.mul_le_mul_left j (show 1≤H by omega)) jh
  change (0:ZMod 2)+((j*R/d:ℕ):ZMod 2)+((j/d:ℕ):ZMod 2)=0
  by_cases atEnd : j=d
  · have eq : R=1:=by
      by_contra! h
      have mul:=Nat.mul_le_mul_left j (show 2≤R by omega)
      omega
    rw [eq,mul_one,zero_add,←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]
  · have jp : j<d:=by omega
    simp [Nat.div_eq_of_lt jp,Nat.div_eq_of_lt (below_modulus jp rp (by omega) jr)]

/-- The measured word vanishes for every prime product whose factor residues
are the given positive divisor pair. The primes themselves need not be small. -/
theorem measured_divisor {d H R a p q : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 2*H<d)
    (ro : Odd R) (small : R≤H) (ha : a∈R.divisors)
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) (po : Odd p) (qo : Odd q)
    (pa : (p:ZMod d)=(a:ZMod d)) (qb : (q:ZMod d)=((R/a:ℕ):ZMod d))
    (res : p*q≡R [MOD d*2]) : EarlyOddGridPopulation.measurements d (d/H) (p*q)=0 := by
  have rep {n c : ℕ} (hc : c∈R.divisors) (eq : (n:ZMod d)=(c:ZMod d)) :
      ∃ h : n.Coprime d, ZMod.unitOfCoprime n h = ending d c := by
    have cast:=val_ending (d:=d) (Nat.pos_of_mem_divisors hc) (by have:=Nat.divisor_le hc; omega)
    have h:=(ZMod.isUnit_iff_coprime n d).mp ((eq.trans cast.symm) ▸ (ending d c).isUnit)
    exact ⟨h,Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using eq.trans cast.symm)⟩
  obtain ⟨pc,ep⟩:=rep ha pa
  obtain ⟨qc,eq⟩:=rep (split ha).1 qb
  have measured:=EarlyOddGridPopulation.actual (K:=d/H) odd pp qp ne po qo pc qc res
  dsimp only at measured
  rw [ep,eq] at measured
  have pos:=Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2
  rw [measured,←public_word_zero wide pos small]
  apply congrArg (EarlyOddGridPopulation.addPublic d (d/H) R)
  funext i
  exact (by simpa only [EarlyOddGridPopulation.word,mul_div_cancel_left,Pi.zero_apply] using
    (divisor_columns odd wide ro small ha (Nat.succ_le_of_lt i.isLt)).1)

/-- Every compatible ordered first ending has an actual product of arbitrarily
large distinct primes with this very same supplied inclusive parity word. -/
theorem actual_products {d H R : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 2*H<d)
    (ro : Odd R) (small : R≤H) {x : ZMod d}
    (hx : x∈competitors (d/H) (ending d 1) (ending d R)) (B : ℕ) :
    ∃p q : ℕ, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ (p:ZMod d)=x ∧ p*q≡R [MOD d*2] ∧
      EarlyOddGridPopulation.measurements d (d/H) (p*q)=0 := by
  obtain ⟨a,b,ax,hprod,read⟩:=
    (show ∃ a b : U d, a.val=x ∧ a*b=ending d 1*ending d R ∧ _ from (mem_filter.mp hx).2)
  have nz : R≠0:=fun e=>by simp [e] at ro
  have one : 1∈R.divisors:=Nat.one_mem_divisors.mpr nz
  have pub : (a*b).val=(R:ZMod d):=by
    rw [hprod,show ending d 1*ending d R=ending d R by simpa using product wide small one,
      val_ending (Nat.pos_of_ne_zero nz) (by omega)]
  obtain ⟨p,q,pB,pq,pp,qp,po,qo,pa,qb,res⟩:=
    EarlyOddGridPopulation.realize odd (a*b) a ro pub.symm B
  rw [mul_div_cancel_left] at qb
  have coprime {n : ℕ} {u : U d} (eq : (n:ZMod d)=u.val) : n.Coprime d :=
    (ZMod.isUnit_iff_coprime ..).mp (eq ▸ u.isUnit)
  have pc:=coprime pa
  have qc:=coprime qb
  have ep : ZMod.unitOfCoprime p pc=a:=Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using pa)
  have eq : ZMod.unitOfCoprime q qc=b:=Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using qb)
  refine ⟨p,q,pB,pq,pp,qp,pa.trans ax,res,?_⟩
  have measured:=EarlyOddGridPopulation.actual (K:=d/H) odd pp qp pq.ne po qo pc qc res
  dsimp only at measured
  rw [ep,eq] at measured
  rw [measured,←public_word_zero wide (Nat.pos_of_ne_zero nz) small]
  apply congrArg (EarlyOddGridPopulation.addPublic d (d/H) R)
  funext i
  have stop:=Nat.succ_le_of_lt i.isLt
  have base:= (divisor_columns odd wide ro small one stop).1
  simpa only [EarlyOddGridPopulation.word,mul_div_cancel_left,Pi.zero_apply,Nat.div_one] using
    (read (i.val+1) (by omega) stop).symm.trans (by simpa only [Nat.div_one] using base)

/-- The number of divisors of an arbitrary squarefree positive integer. -/
theorem squarefree_divisor_count {R : ℕ} (sf : Squarefree R) :
    R.divisors.card=2^R.primeFactors.card := by
  rw [Nat.card_divisors sf.ne_zero]
  calc
    _ = ∏ _ ∈ R.primeFactors, 2 := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

/-- There are odd squarefree products with arbitrarily many different
prime divisors. Taking H=R makes every divisor pair survive. -/
theorem arbitrarily_many (k : ℕ) : ∃R : ℕ, Odd R ∧ Squarefree R ∧ R.primeFactors.card=k := by
  induction k with
  | zero => exact ⟨1,by decide,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨R,ro,sf,card⟩:=ih
    obtain ⟨p,big,pp⟩:=Nat.exists_infinite_primes (max R 2+1)
    have rp : R<p:=by omega
    have pos:=Nat.pos_of_ne_zero sf.ne_zero
    have copr:=(pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos rp)).symm
    have fresh : p∉R.primeFactors:=fun h=>Nat.not_dvd_of_pos_of_lt pos rp (Nat.dvd_of_mem_primeFactors h)
    refine ⟨R*p,ro.mul (pp.odd_of_ne_two (by omega)),(Nat.squarefree_mul copr).mpr ⟨sf,pp.squarefree⟩,?_⟩
    rw [Nat.primeFactors_mul sf.ne_zero pp.ne_zero,pp.primeFactors]
    simp [fresh,card]

/-- A single fixed H witnesses exponential growth in its number of prime
divisors for every sufficiently large prime denominator. -/
theorem growing_family (k : ℕ) :
    ∃H : ℕ, Odd H ∧ Squarefree H ∧ H.primeFactors.card=k ∧
      2^k≤2*(representatives H).card ∧
      ∀d : ℕ, ∀ [Fact d.Prime], Odd d → 2*H<d →
        2^(k+1)≤(competitors (d/H) (ending d 1) (ending d H)).card := by
  obtain ⟨H,ho,sf,count⟩:=arbitrarily_many k
  have size:=(squarefree_divisor_count sf).trans (congrArg (2^·) count)
  refine ⟨H,ho,sf,count,by simpa only [size] using representatives_lower H,?_⟩
  intro d _ odd wide
  simpa only [size,pow_succ,mul_comm 2] using ordered_lower odd wide ho (le_refl H)

/-- The window has 624 observed positions and four unordered positive divisor
pairs. The signed lower bound counts sixteen distinct ordered first endings. -/
theorem example_65537 :
    65537/105=624 ∧ representatives 105={1,3,5,7} ∧
      16≤(competitors (65537/105) (ending 65537 1) (ending 65537 105)).card := by
  haveI : Fact (Nat.Prime 65537):=⟨by norm_num⟩
  refine ⟨by decide,by decide +kernel,?_⟩
  convert ordered_lower (d:=65537) (H:=105) (R:=105) (by decide) (by decide)
    (by decide) (by decide) using 1

/-- Two distinct supplied prime products in the same public class, with 624
identical actual parity readings and inequivalent positive factor residues. -/
theorem measured_controls :
    1703963*1704067=2903667117521 ∧ 4194371*4194403=17592882305513 ∧
    EarlyOddGridPopulation.measurements 65537 624 2903667117521=0 ∧
    EarlyOddGridPopulation.measurements 65537 624 17592882305513=0 := by
  haveI : Fact (Nat.Prime 65537):=⟨by norm_num⟩
  have read {a p q : ℕ} (ha : a∈(105:ℕ).divisors) (pp : p.Prime) (qp : q.Prime)
      (ne : p≠q) (po : Odd p) (qo : Odd q) (pa : p≡a [MOD 65537])
      (qb : q≡105/a [MOD 65537]) (res : p*q≡105 [MOD 131074]) :=
    measured_divisor (H:=105) (d:=65537) (by decide) (by decide) (by decide) (by decide)
      ha pp qp ne po qo ((ZMod.natCast_eq_natCast_iff ..).mpr pa)
      ((ZMod.natCast_eq_natCast_iff ..).mpr qb) res
  refine ⟨by decide,by decide,?_,?_⟩
  · exact read (a:=1) (p:=1703963) (q:=1704067) (by decide +kernel) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact read (a:=3) (p:=4194371) (q:=4194403) (by decide +kernel) (by norm_num) (by norm_num)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PrimeFactors.OddPrefixDivisorObstruction
