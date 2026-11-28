import PrimeFactors.QuotientStripDistinctTraces
import PrimeFactors.QuotientStripOddRootPairs
import PrimeFactors.UniformDivisorCount
import PrimeFactors.QuotientBudget

/-!
# Reusing discriminants in a finite cover by primitive weighted traces

Every live label has a real witness on its ratio arc. Bounded weight products
and the square-root classes of an odd semiprime limit the number of distinct
live triples that can represent one discriminant.
-/

namespace PrimeFactors.QuotientStripCoverDiscriminants
open Finset QuotientStripTraceWidth QuotientStripTraceWitnesses
abbrev Triple := QuotientStripDistinctTraces.Triple
def multiplier (t : Triple) : ℕ := t.1*t.2.1
def disc (n : ℕ) (t : Triple) : ℤ := t.2.2^2-4*(multiplier t:ℤ)*n

theorem collision {n : ℕ} {s t : Triple} (same : disc n s=disc n t) :
    (s.2.2-t.2.2)*(s.2.2+t.2.2)=4*(n:ℤ)*((multiplier s:ℤ)-multiplier t) := by
  unfold disc at same
  nlinarith only [same]

/-- Every live label has a real witness, and its discriminant is exactly the
square of that witness's real coordinate gap. -/
theorem live_nonneg {n a b : ℕ} {lo hi : ℝ} {z : ℤ} (np : 0<n)
    (one : 1≤lo) (order : lo≤hi) (w : 0<a+b)
    (live : z∈liveLabels (Real.sqrt n) lo hi a b) :
    0<z ∧ 0≤disc n (a,b,z) := by
  let K := Real.sqrt (n:ℝ)
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  have sq : K^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨x,_,xp,eq,_⟩ := realizes_live kp one order live
  change (a:ℝ)*x+(b:ℝ)*K^2/x=z at eq
  have positive : 0<(z:ℝ) := by
    rw [←eq]
    rcases Nat.eq_zero_or_pos a with rfl|ap
    · have bp : 0<b := by omega
      positivity
    · positivity
  have identity : (z:ℝ)^2-4*((a:ℝ)*b)*n=((a:ℝ)*x-(b:ℝ)*K^2/x)^2 := by
    rw [←eq,←sq]
    field_simp
    ring
  refine ⟨by exact_mod_cast positive,?_⟩
  change 0≤z^2-4*((a*b:ℕ):ℤ)*n
  exact_mod_cast (identity.symm ▸ sq_nonneg ((a:ℝ)*x-(b:ℝ)*K^2/x))

/-- For one fixed row, distinct live labels have distinct integer
discriminants, including when exactly one weight vanishes. -/
theorem injOn_live {n a b : ℕ} {lo hi : ℝ} (np : 0<n) (one : 1≤lo) (order : lo≤hi)
    (w : 0<a+b) : Set.InjOn (fun z : ℤ => disc n (a,b,z))
      (liveLabels (Real.sqrt n) lo hi a b : Set ℤ) := by
  intro z hz y hy eq
  have zp := (live_nonneg np one order w hz).1
  have yp := (live_nonneg np one order w hy).1
  apply (sq_eq_sq₀ zp.le yp.le).mp
  simpa only [disc,multiplier,sub_left_inj] using eq

/-- A cap on the weights also bounds the actual integer label. -/
theorem live_cap {n a b : ℕ} {lo hi : ℝ} {z : ℤ} (np : 0<n) (one : 1≤lo)
    (ord : lo≤hi) (two : hi≤2) (live : z∈liveLabels (Real.sqrt n) lo hi a b) :
    (z:ℝ)≤((a:ℝ)+2*b)*Real.sqrt n := by
  let K := Real.sqrt (n:ℝ)
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  obtain ⟨x,dom,xp,eq,ratio⟩ := realizes_live kp one ord live
  have xl : x^2≤K^2 := by
    have rel := (le_div_iff₀ (sq_pos_of_pos xp)).mp (one.trans ratio.1)
    simpa using rel
  have xK := (sq_le_sq₀ xp.le kp.le).mp xl
  have twice : K≤2*x := by
    apply (sq_le_sq₀ kp.le (by positivity)).mp
    have rel := (div_le_iff₀ (sq_pos_of_pos xp)).mp (ratio.2.trans two)
    nlinarith only [rel,sq_nonneg x]
  have yK : K^2/x≤2*K := (div_le_iff₀ xp).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left twice kp.le])
  change (a:ℝ)*x+(b:ℝ)*K^2/x=z at eq
  change (z:ℝ)≤((a:ℝ)+2*b)*K
  rw [←eq,mul_div_assoc]
  calc
    _ ≤ (a:ℝ)*K+b*(2*K) := add_le_add (mul_le_mul_of_nonneg_left xK (Nat.cast_nonneg a))
      (mul_le_mul_of_nonneg_left yK (Nat.cast_nonneg b))
    _ = _ := by ring

private theorem two_products {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (odd : Odd (p*q)) (F : Finset Triple) (D : ℤ)
    (info : ∀ t∈F, 0<t.2.2 ∧ t.2.2<(p*q:ℕ) ∧ disc (p*q) t=D) :
    (F.image multiplier).card≤2 := by
  classical
  let M := F.image multiplier
  let rows := M.image fun k => (k,1)
  have chooseZ (k : ℕ) (h : k∈M) : ∃ z : ℤ, 0<z ∧ z<(p*q:ℕ) ∧ z^2-4*(k:ℤ)*(p*q:ℕ)=D := by
    obtain ⟨t,tm,rfl⟩ := mem_image.mp h
    exact ⟨t.2.2,info t tm⟩
  let lab (s : ℕ×ℕ) := if h : s.1∈M then (chooseZ _ h).choose else 0
  have spec (k : ℕ) (h : k∈M) : 0<lab (k,1) ∧ lab (k,1)<(p*q:ℕ) ∧
      QuotientStripDiscriminantMultiplicity.discriminant (p*q) lab (k,1)=D := by
    simpa only [lab,h,dif_pos,QuotientStripDiscriminantMultiplicity.discriminant,
      QuotientStripDiscriminantMultiplicity.weight,mul_one] using (chooseZ k h).choose_spec
  have bounds : ∀ s∈rows, 0<lab s ∧ lab s<(p*q:ℕ) := by
    rintro _ hm
    obtain ⟨k,h,rfl⟩ := mem_image.mp hm
    exact ⟨(spec k h).1,(spec k h).2.1⟩
  have old := QuotientStripOddRootPairs.two_per_discriminant hp hq neq odd rows lab bounds D
  apply (card_le_card _).trans old
  intro k hm
  exact mem_image.mpr ⟨(k,1),mem_filter.mpr ⟨mem_image_of_mem _ hm,(spec k hm).2.2⟩,by
    simp [QuotientStripDiscriminantMultiplicity.weight]⟩

/-- Bound the number of distinct positive triples giving a single radicand. -/
theorem fiber_menu {p q cap : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (odd : Odd (p*q)) (F : Finset Triple) (D : ℤ)
    (info : ∀ t∈F, 0<t.2.2 ∧ t.2.2<(p*q:ℕ) ∧ disc (p*q) t=D)
    (menu : ℕ → Finset (ℕ×ℕ))
    (allocated : ∀ t∈F, (t.1,t.2.1)∈menu (multiplier t) ∧ (menu (multiplier t)).card≤cap) :
    F.card≤2*cap := by
  classical
  let M := F.image multiplier
  have fibers (k : ℕ) (h : k∈M) : (F.filter fun t => multiplier t=k).card≤cap := by
    obtain ⟨s,sh,rfl⟩ := mem_image.mp h
    apply le_trans _ (allocated s sh).2
    apply card_le_card_of_injOn (fun t : Triple => (t.1,t.2.1))
    · intro t tm
      rw [←(mem_filter.mp tm).2]
      exact (allocated t (mem_filter.mp tm).1).1
    · rintro ⟨a,b,z⟩ h₁ ⟨c,e,w⟩ h₂ eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have l := info _ (mem_filter.mp h₁).1
      have r := info _ (mem_filter.mp h₂).1
      have sq : z^2=w^2 := by
        have same := l.2.2.trans r.2.2.symm
        simpa only [disc,multiplier,sub_left_inj] using same
      have eqz : z=w := (sq_eq_sq₀ l.1.le r.1.le).mp sq
      exact by simp [eqz]
  calc
    F.card = ∑ k∈M, (F.filter fun t => multiplier t=k).card := card_eq_sum_card_image ..
    _ ≤ ∑ _k∈M, cap := sum_le_sum fibers
    _ = M.card*cap := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (two_products hp hq neq odd F D info)

set_option exponentiation.threshold 40000 in
theorem divisor_685 {k : ℕ} (pos : 0<k) (upper : k≤2^685) : k.divisors.card<2^110 := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 336≠0)).mp
  have bound := UniformDivisorCount.power_bound pos
  calc
    _ ≤ _ := bound
    _ ≤ (2:ℕ)^14882*(2^685)^32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper _)
    _ < (2^110)^336 := by
      rw [←pow_mul,←pow_add,←pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by decide)

set_option exponentiation.threshold 4096 in
/-- Without coprimality, positive weight products still bound the number of
triples through the ordinary divisor count. -/
theorem positive_fiber {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (odd : Odd (p*q)) (F : Finset Triple) (D : ℤ)
    (info : ∀ t∈F, 0<t.2.2 ∧ t.2.2<(p*q:ℕ) ∧ disc (p*q) t=D)
    (bounded : ∀ t∈F, 0<multiplier t ∧ multiplier t≤2^685) : F.card<2^111 := by
  have cap := fiber_menu (cap:=2^110-1) hp hq neq odd F D info Nat.divisorsAntidiagonal (by
    intro t tm
    obtain ⟨pos,small⟩ := bounded t tm
    refine ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,pos.ne'⟩,?_⟩
    rw [←Nat.map_div_right_divisors,card_map]
    have := divisor_685 pos small
    omega)
  omega

/-- Each coprime allocation of k is uniquely determined by which prime
factors are assigned to its first coordinate. -/
theorem unitary_allocations {k : ℕ} (pos : 0<k) :
    (k.divisorsAntidiagonal.filter fun s => s.1.Coprime s.2).card≤2^k.primeFactors.card := by
  classical
  have decode (x y : ℕ) (xy : x*y=k) (co : x.Coprime y) :
      ∏ p∈x.primeFactors, p^(k.factorization p)=x := by
    have xp : x≠0 := left_ne_zero_of_mul (xy ▸ pos.ne')
    calc
      _ = ∏ p∈x.primeFactors, p^(x.factorization p) := by
        apply prod_congr rfl
        intro p hp
        rw [←xy,Nat.factorization_eq_of_coprime_left co (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
      _ = x := Nat.factorization_prod_pow_eq_self xp
  rw [←card_powerset]
  apply card_le_card_of_injOn (fun s : ℕ×ℕ => s.1.primeFactors)
  · intro s hm
    obtain ⟨prod,_⟩ := Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp hm).1
    apply mem_powerset.mpr (Nat.primeFactors_mono _ pos.ne')
    exact prod ▸ dvd_mul_right s.1 s.2
  · rintro ⟨x,y⟩ xm ⟨u,v⟩ um same
    obtain ⟨xp,xc⟩ := mem_filter.mp xm
    obtain ⟨up,uc⟩ := mem_filter.mp um
    have xy := (Nat.mem_divisorsAntidiagonal.mp xp).1
    have uv := (Nat.mem_divisorsAntidiagonal.mp up).1
    change x*y=k at xy
    change u*v=k at uv
    change x.primeFactors=u.primeFactors at same
    have eq : x=u := by rw [←decode x y xy xc,same,decode u v uv uc]
    subst u
    have xpos : 0<x := Nat.pos_of_ne_zero (left_ne_zero_of_mul (xy ▸ pos.ne'))
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left xpos (xy.trans uv.symm))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
set_option exponentiation.threshold 4096 in
theorem distinct_primes_685 {k : ℕ} (pos : 0<k) (cap : k≤2^685) : k.primeFactors.card≤95 := by
  have rank : (quotientBudgetPrimes 503).card=96 := by decide +kernel
  have bound : 2^685<quotientBudgetWheel 503 := by decide +kernel
  have upper := quotientBudget_primeFactors_below pos (by decide : 1≤503) (cap.trans_lt bound)
  omega

set_option exponentiation.threshold 4096 in
theorem primitive_fiber {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q)
    (odd : Odd (p*q)) (F : Finset Triple) (D : ℤ)
    (info : ∀ t∈F, 0<t.2.2 ∧ t.2.2<(p*q:ℕ) ∧ disc (p*q) t=D)
    (al : ∀ t∈F, multiplier t≤2^685 ∧ t.1.Coprime t.2.1) :
    F.card≤2^96 := by
  rw [show (2:ℕ)^96=2*2^95 by decide +kernel]
  let allocated (k : ℕ) : Finset (ℕ×ℕ) := if k=0 then {(0,1),(1,0)} else
    k.divisorsAntidiagonal.filter fun s => s.1.Coprime s.2
  apply fiber_menu hp hq neq odd F D info allocated
  intro t tm
  obtain ⟨cap,co⟩ := al t tm
  by_cases zero : multiplier t=0
  · rw [zero]
    simp only [allocated,if_pos rfl]
    have same : t.1=0 ∧ t.2.1=1 ∨ t.1=1 ∧ t.2.1=0 := by
      obtain l|r := Nat.mul_eq_zero.mp zero
      · exact Or.inl ⟨l,by simpa [l] using co⟩
      · exact Or.inr ⟨by simpa [r] using co,r⟩
    exact ⟨by simpa only [mem_insert,mem_singleton,Prod.mk.injEq] using same,
      Finset.card_le_two.trans (by decide)⟩
  · have pos := Nat.pos_of_ne_zero zero
    simp only [allocated,if_neg zero]
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,zero⟩,co⟩,
      (unitary_allocations pos).trans (Nat.pow_le_pow_right (by decide) (distinct_primes_685 pos cap))⟩



open QuotientStripDistinctTraces

theorem nonzero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q) {t : Triple}
    (zp : 0<t.2.2) (cap : t.2.2<(p*q:ℕ)) : disc (p*q) t≠0 := by
  intro zero
  have dvd : ((p*q:ℕ):ℤ) ∣ t.2.2^2 := by
    refine ⟨4*(multiplier t:ℤ),?_⟩
    unfold disc at zero
    nlinarith only [zero]
  have square : p*q∣t.2.2.natAbs^2 := by
    simpa only [Int.natAbs_natCast,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr dvd
  have first := hp.dvd_of_dvd_pow ((dvd_mul_right p q).trans square)
  have second := hq.dvd_of_dvd_pow ((dvd_mul_left q p).trans square)
  have both := ((Nat.coprime_primes hp hq).mpr neq).mul_dvd_of_dvd_of_dvd first second
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr zp.ne') both
  have abs := Int.natAbs_of_nonneg zp.le
  omega

set_option exponentiation.threshold 4096
/-- Count distinct strictly positive radicands after deduplication over the
whole cover, with bounded nonnegative primitive weights and an odd semiprime.
Works for any such ratio cover without a promise on the actual ratio. -/
theorem full_cover {ι : Type*} (bins : Finset ι) (lo hi : ι→ℝ) (a b : ι→ℕ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (neq : p≠q) (odd : Odd (p*q))
    (width : 2^2047≤p*q)
    (valid : ∀ i∈bins, 1≤lo i ∧ lo i≤hi i ∧ hi i≤2)
    (weights : ∀ i∈bins, 0<a i+b i ∧ a i≤2^343 ∧ b i≤2^342 ∧ (a i).Coprime (b i))
    (covers : ∀ ρ∈Set.Icc (1:ℝ) 2, ∃ i∈bins, ρ∈Set.Icc (lo i) (hi i)) :
    let F := distinct bins (Real.sqrt (p*q:ℕ)) lo hi a b
    let Ds := F.image (disc (p*q))
    (∀ D∈Ds, 0<D) ∧ 2^577<bins.card+Ds.card := by
  classical
  let N := p*q
  let K := Real.sqrt (N:ℝ)
  let F := distinct bins K lo hi a b
  let Ds := F.image (disc N)
  change (∀ D∈Ds,0<D) ∧ 2^577<bins.card+Ds.card
  have np : 0<N := Nat.mul_pos hp.pos hq.pos
  have kp : 0<K := Real.sqrt_pos.mpr (by exact_mod_cast np)
  have big : (2:ℝ)^1023≤K := Real.le_sqrt_of_sq_le
    ((by norm_num : ((2:ℝ)^1023)^2≤2^2047).trans (by exact_mod_cast width))
  have inputs {t : Triple} (h : t∈F) :
      0<t.2.2 ∧ t.2.2<(N:ℤ) ∧ 0<disc N t ∧
      multiplier t≤2^685 ∧ t.1.Coprime t.2.1 := by
    obtain ⟨i,im,row⟩ := mem_biUnion.mp h
    obtain ⟨z,live,rfl⟩ := mem_image.mp row
    obtain ⟨one,ord,two⟩ := valid i im
    obtain ⟨w,ac,bc,co⟩ := weights i im
    have up := live_cap np one ord two live
    obtain ⟨zp,dn⟩ := live_nonneg np one ord w live
    have bc' : (b i:ℝ)≤2^342 := by exact_mod_cast bc
    have ac' : (a i:ℝ)≤2^343 := by exact_mod_cast ac
    have weightCap : (a i:ℝ)+2*b i<K := by linarith only [ac',bc',big]
    have upper : (z:ℝ)<(N:ℝ) := calc
      _ ≤ _ := up
      _ < K*K := mul_lt_mul_of_pos_right weightCap kp
      _ = (N:ℝ) := by rw [←sq,Real.sq_sqrt (Nat.cast_nonneg _)]
    have zu : z<(N:ℤ) := by exact_mod_cast upper
    have nz := nonzero (t:=(a i,b i,z)) hp hq neq zp zu
    exact ⟨zp,zu,lt_of_le_of_ne dn (Ne.symm nz),
      (Nat.mul_le_mul ac bc).trans (by decide +kernel),co⟩
  constructor
  · intro D dm
    obtain ⟨t,tm,rfl⟩ := mem_image.mp dm
    exact (inputs tm).2.2.1
  · have work := weighted_full_width bins lo hi a b width valid
      (fun i im => (weights i im).1) covers
    change 2^675<bins.card+4*F.card at work
    have sum : F.card≤ Ds.card*2^96 := calc
      _ = ∑ D∈Ds, (F.filter fun t => disc N t=D).card := card_eq_sum_card_image ..
      _ ≤ ∑ _D∈Ds, (2:ℕ)^96 := by
        apply sum_le_sum
        intro D _
        apply primitive_fiber hp hq neq odd _ D
        · intro t h
          obtain ⟨tm,eq⟩ := mem_filter.mp h
          exact ⟨(inputs tm).1,(inputs tm).2.1,eq⟩
        · intro t h
          exact (inputs (mem_filter.mp h).1).2.2.2
      _ = _ := by simp
    omega

end PrimeFactors.QuotientStripCoverDiscriminants
