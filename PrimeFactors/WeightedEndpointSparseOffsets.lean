import PrimeFactors.WeightedEndpointAllProducts
import PrimeFactors.FixedRatioPublicEdgeBounds
import PrimeFactors.PrimeSumOrderReversals
import PrimeFactors.FixedRatioEdgeDenominator

/-!
# Fixed menus of signed offsets in the narrow public product window

At fixed product n and larger coordinate q, the genuine trace has deviation
3n/q + 2q − (2U + 3n/U) from the endpoint. The product may change between
pairs. Even so, restricting that deviation to any translated unit interval
limits the ratio of the largest and smallest possible q. The reciprocal
bound on the smaller partners cancels this ratio when counting prime pairs.

A menu may contain arbitrarily large positive or negative integers. Each
listed offset pays for one such interval. The unconditional count records
agreement with the genuine 3:2 sum. Other allocations of the multiplier six
can also have square discriminants.
-/

namespace PrimeFactors.WeightedEndpointSparseOffsets
open Finset MixedPrefixSample
open FixedRatioPublicEdge (U Edge lower delta)
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
attribute [local irreducible] eligible primes sample ordered

/-- Difference between the weighted trace at the larger coordinate q and
the trace at the public cap u, on a fixed real product n. -/
noncomputable def deviation (a b u n q : ℝ) := a*n/q+b*q-(b*u+a*n/u)

/-- Uniform relative width for any translated unit interval of allowed
deviations. The products may differ within the common public slab. -/
theorem relative_width {a b u n m x y L E H : ℝ}
    (ap : 0≤a) (bp : 0≤b) (up : 0<u) (xp : 0<x) (xy : x≤y) (yu : y≤u)
    (low : L≤n) (spread : m-n≤E) (hp : 0<H)
    (base : 1≤H*(a*L/u^2-b)) (drift : a*E/u≤b*H)
    (same : deviation a b u n x-deviation a b u m y≤1) : y-x≤H*(x/u) := by
  have yp : 0<y := xp.trans_le xy
  have xu := xy.trans yu
  let t := (u-y)/y
  let k := a*L/u^2-b
  let c := a*n/(x*y)-b
  have tn : 0≤t := div_nonneg (sub_nonneg.mpr yu) yp.le
  have kp : 0<k := by
    by_contra! nn
    have no := mul_nonpos_of_nonneg_of_nonpos hp.le nn
    change 1≤H*k at base
    linarith only [no,base]
  have id : (y-x)*c=deviation a b u n x-deviation a b u m y+(a*(m-n)/u)*t := by
    dsimp only [c,t,deviation]
    field_simp
    ring
  have scale : (x/u)*c = a*n/(u*y)-b*(x/u) := by
    dsimp only [c]
    field_simp
    ring
  have lower : (k+b)*(1+t)=a*L/(u*y) := by
    dsimp only [k,t]
    field_simp
    ring
  have ex : x/u≤1 := (div_le_one up).mpr xu
  have incr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left low ap) (mul_nonneg up.le yp.le)
  have bc := mul_le_mul_of_nonneg_left ex bp
  have cge : k+b*t≤(x/u)*c := by
    rw [scale]
    calc k+b*t ≤ (k+b)*(1+t)-b := by
           have nn : 0≤k*t := mul_nonneg kp.le tn
           linarith only [show (k+b)*(1+t)-b=k+b*t+k*t by ring,nn]
         _ = a*L/(u*y)-b := by rw [lower]
         _ ≤ _ := sub_le_sub incr (by simpa only [mul_one] using bc)
  have psc : 0<(x/u)*c := (add_pos_of_pos_of_nonneg kp (mul_nonneg bp tn)).trans_le cge
  have cp : 0<c := pos_of_mul_pos_right psc (div_nonneg xp.le up.le)
  have ch := mul_le_mul_of_nonneg_left cge hp.le
  have et := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left spread ap) up.le) tn
  have dt := mul_le_mul_of_nonneg_right drift tn
  apply (mul_le_mul_iff_of_pos_right cp).mp
  change 1≤H*k at base
  calc (y-x)*c = _ := id
       _ ≤ 1+b*H*t := add_le_add same (et.trans dt)
       _ ≤ H*k+b*H*t := add_le_add_right base _
       _ = H*(k+b*t) := by ring
       _ ≤ _ := ch
       _ = _ := by ring

private noncomputable abbrev bottom : ℝ := (U:ℝ)^2/(lower+delta)
private noncomputable abbrev top : ℝ := (U:ℝ)^2/lower
private abbrev H : ℕ := 13*2^497

/-- t may be anywhere on the real line. Every offset class uses the same
full-width prime population and public product window. -/
noncomputable def slice (t : ℝ) := eligible.filter fun w =>
  Edge (w.1*w.2) ∧ lower*(w.1:ℝ)*w.2<(U:ℝ)^2 ∧
  deviation 3 2 U ((w.1:ℝ)*w.2) w.2 ∈Set.Icc t (t+1)

private theorem data {p q : ℕ} {t : ℝ} (h : (p,q)∈slice t) :
    p∈primes ∧ q∈primes ∧ (U:ℝ)/2≤q ∧ (q:ℝ)<U ∧
      bottom≤(p:ℝ)*q ∧ (p:ℝ)*q≤top ∧ deviation 3 2 U ((p:ℝ)*q) q∈Set.Icc t (t+1) := by
  obtain ⟨el,ed,cut,m⟩ := mem_filter.mp h
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_⟩
  rw [primes,mem_filter,mem_Ico] at qm
  have pl : (U:ℝ)/2≤q := by
    have qn : U≤2*q := (by decide +kernel : U=2*X) ▸ Nat.mul_le_mul_left 2 qm.1.1
    exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (show U≤q*2 by omega))
  have lp : 0<lower := by norm_num [lower,QuotientStripFixedRationalPrimeBand.radius]
  have ep : 0<lower+delta := by norm_num [lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  have er : (U:ℝ)^2≤(lower+delta)*((p:ℝ)*q) := by simpa only [Edge,Nat.cast_mul] using ed
  refine ⟨pl,by exact_mod_cast (show q<U by simpa only [U,X] using qm.1.2),
    (div_le_iff₀ ep).mpr (by nlinarith only [er]),(le_div_iff₀ lp).mpr ?_,m⟩
  change lower*(p:ℝ)*q<(U:ℝ)^2 at cut
  nlinarith only [cut]

theorem diameter {p q r s : ℕ} {t : ℝ} (h : (p,q)∈slice t) (k : (r,s)∈slice t) (ord : q≤s) :
    (s:ℝ)-q≤(H:ℝ)*(q/U) := by
  obtain ⟨_,_,q0,_,nl,_,f⟩ := data h
  obtain ⟨_,_,_,su,_,nh,g⟩ := data k
  apply relative_width (a:=3) (b:=2) (L:=bottom) (E:=top-bottom) (n:=(p:ℝ)*q) (m:=(r:ℝ)*s)
    (by norm_num) (by norm_num) (by norm_num [U])
    ((by norm_num [U] : 0<(U:ℝ)/2).trans_le q0) (by exact_mod_cast ord) su.le nl
    (by linarith only [nh,nl]) (by norm_num [H]) _ _ (by linarith only [f.2,g.1])
  · norm_num [H,U,bottom,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
  · norm_num [H,U,bottom,top,lower,delta,QuotientStripFixedRationalPrimeBand.radius]


/-- Uniform absolute cap for each real unit interval of genuine-sum deviations. -/
theorem slice_cap (t : ℝ) : (slice t).card≤(19*2^493)*(21*2^491) := by
  let Q := (slice t).image Prod.snd
  let P q := primes.filter fun p : ℕ => (p,q)∈slice t
  by_cases ne : Q.Nonempty
  · let m := Q.min' ne
    have hm : m∈Q := min'_mem _ _
    obtain ⟨⟨mp,mq⟩,mh,mE⟩ := mem_image.mp hm
    change mq=m at mE
    subst mq
    have mdat := data mh
    let x := (m:ℝ)/U
    have up : 0<(U:ℝ) := by norm_num [U]
    have mx : 1/2≤x := (le_div_iff₀ up).mpr (by linarith only [mdat.2.2.1])
    have xp : 0<x := lt_of_lt_of_le (by norm_num) mx
    have xu : x≤1 := (div_le_one up).mpr mdat.2.2.2.1.le
    have mpos : 0<(m:ℝ) := (by norm_num [U] : 0<(U:ℝ)/2).trans_le mdat.2.2.1
    have wQ : (m:ℝ)≤m+H*x := by linarith only [mul_nonneg (Nat.cast_nonneg H) xp.le]
    have q0 := FixedRatioFamilySieve.single (p:=1) (by decide) wQ Q (by
      intro q qm
      obtain ⟨⟨p,q⟩,mem,rfl⟩ := mem_image.mp qm
      have ord : m≤q := min'_le _ _ qm
      have d := diameter mh mem ord
      refine ⟨(data mem).2.1,?_⟩
      rw [Nat.cast_one,div_one,Set.mem_Icc]
      exact ⟨by exact_mod_cast ord,by dsimp only [x]; linarith only [d]⟩)
    have qcap : (Q.card:ℝ)≤(19*2^493)*x := by
      simp only [Nat.cast_one,one_mul,add_sub_cancel_left] at q0
      dsimp only [H] at q0
      push_cast at q0
      linarith only [q0,mx]
    have pcap : ∀ q∈Q,((P q).card:ℝ)≤(21*2^491)/x := by
      intro q qm
      have ord : m≤q := min'_le _ _ qm
      have qr : 0<(q:ℝ) := mpos.trans_le (by exact_mod_cast ord)
      have span : bottom/q≤top/q := div_le_div_of_nonneg_right
        (by norm_num [bottom,top,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]) qr.le
      have ct := FixedRatioFamilySieve.single (p:=1) (by decide) span (P q) (by
        intro p pm
        obtain ⟨pr,mem⟩ := mem_filter.mp pm
        have info := data mem
        refine ⟨pr,?_⟩
        rw [Nat.cast_one,div_one,Set.mem_Icc]
        exact ⟨(div_le_iff₀ qr).mpr info.2.2.2.2.1,(le_div_iff₀ qr).mpr info.2.2.2.2.2.1⟩)
      simp only [Nat.cast_one,one_mul] at ct
      have ident : (top/q-bottom/q)*x=(top-bottom)/U*((m:ℝ)/q) := by
        dsimp only [x]
        ring
      have non : 0≤(top-bottom)/(U:ℝ) := by
        norm_num [bottom,top,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
      have width := mul_le_mul_of_nonneg_left ((div_le_one qr).mpr (show (m:ℝ)≤q by exact_mod_cast ord)) non
      rw [←ident,mul_one] at width
      have lim : (top-bottom)/(U:ℝ)≤57*2^493 := by
        norm_num [bottom,top,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius]
      apply (le_div_iff₀ xp).mpr
      have price := mul_le_mul_of_nonneg_right ct xp.le
      have close := width.trans lim
      linarith only [price,close,xu,
        show ((top/q-bottom/q+1)/11+2^323)*x=(top/q-bottom/q)*x/11+x/11+2^323*x by ring,
        mul_le_mul_of_nonneg_left xu (by norm_num : 0≤(2:ℝ)^323)]
    let pairs (q : ℕ) := (P q).image fun p => (p,q)
    have sub : slice t⊆Q.biUnion pairs := by
      rintro ⟨p,q⟩ mem
      exact mem_biUnion.mpr ⟨q,mem_image_of_mem Prod.snd mem,
        mem_image_of_mem _ (mem_filter.mpr ⟨(data mem).1,mem⟩ : p∈P q)⟩
    have nit := (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum (fun q (_ : q∈Q) => card_image_le (s:=P q) (f:=fun p => (p,q)))))
    have total : ((slice t).card:ℝ)≤(19*2^493)*(21*2^491) := calc
      _ ≤ ∑ q∈Q,((P q).card:ℝ) := by exact_mod_cast nit
      _ ≤ ∑ _q∈Q,(21*2^491)/x := sum_le_sum pcap
      _ = (Q.card:ℝ)*((21*2^491)/x) := by simp
      _ ≤ ((19*2^493)*x)*((21*2^491)/x) := mul_le_mul_of_nonneg_right qcap (by positivity)
      _ = _ := by field_simp; ring
    exact_mod_cast total
  · have empty : slice t=∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro z mem
      exact ne ⟨z.2,mem_image_of_mem Prod.snd mem⟩
    rw [empty,card_empty]
    exact Nat.zero_le _

theorem slice_rare (t : ℝ) : 2^1029*(slice t).card<eligible.card := by
  apply Nat.lt_of_mul_lt_mul_left (a:=21000000)
  exact (Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^1029) (slice_cap t))).trans_lt
    ((by decide +kernel : 21000000*(2^1029*((19*2^493)*(21*2^491)))≤2^2046).trans_lt
      ChebyshevPrimeSample.eligible_count)

/-- A common signed menu can be sparse or widely separated. An input belongs
to the event when one listed offset gives its genuine 3:2 sum. -/
noncomputable def offsetHits (choose : ℕ→ℤ) (J : Finset ℤ) :=
  FixedRatioEdgeDenominator.inputs.filter fun z => ∃ j∈J,choose (z.1*z.2)+j=((3*z.1+2*z.2:ℕ):ℤ)

private theorem offset_sub {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1)) :
    offsetHits choose J⊆J.biUnion (fun j => slice (r+(j:ℝ))) := by
  rintro ⟨p,q⟩ mem
  obtain ⟨win,j,jm,lab⟩ := mem_filter.mp mem
  obtain ⟨el,ed,cut⟩ := mem_filter.mp win
  rw [←mul_assoc] at cut
  refine mem_biUnion.mpr ⟨j,jm,mem_filter.mpr ⟨el,ed,cut,?_⟩⟩
  rw [eligible,sample,mem_filter] at el
  obtain ⟨_,qm,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter] at qm
  have pos : (q:ℝ)≠0 := by exact_mod_cast qm.2.pos.ne'
  have dev : deviation 3 2 U ((p:ℝ)*q) q =
      (choose (p*q):ℝ)+j-WeightedEndpointAllProducts.endpoint 3 2 (p*q) := by
    have z : (choose (p*q):ℝ)+j=3*(p:ℝ)+2*q := by exact_mod_cast lab
    dsimp only [deviation,WeightedEndpointAllProducts.endpoint]
    rw [z,Nat.cast_mul]
    push_cast
    field_simp
    ring
  have eq := rounds (p*q)
  rw [dev]
  exact ⟨by linarith only [eq.1],by linarith only [eq.2]⟩

/-- The cost of all K preselected offsets is at most K times the uniform
single-offset cap. The one-sided rounding interval may be translated as well. -/
theorem menu_rare {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ) (ne : J.Nonempty)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1)) :
    2^1029*(offsetHits choose J).card<J.card*eligible.card := by
  have pool := (card_le_card (offset_sub J rounds)).trans card_biUnion_le
  have bound := Nat.mul_le_mul_left (2^1029) pool
  rw [mul_sum] at bound
  have strict := sum_lt_sum_of_nonempty ne (fun j _ => slice_rare (r+(j:ℝ)))
  simpa only [sum_const,nsmul_eq_mul] using bound.trans_lt strict

private theorem arbitrary_offsets {α : Type*} (A : Set α) (prod : α→ℕ) (value : α→ℤ)
    (inj : Set.InjOn prod A) (choose : ℕ→ℤ) :
    ∃ j : ℕ→ℤ, ∀ z∈A, choose (prod z)+j (prod z)=value z := by
  classical
  let j (n : ℕ) : ℤ := if h : ∃ t∈A,prod t=n then value h.choose-choose n else 0
  refine ⟨j,?_⟩
  intro z mem
  have ex : ∃ t∈A,prod t=prod z := ⟨z,mem,rfl⟩
  have eq : ex.choose=z := inj ex.choose_spec.1 mem ex.choose_spec.2
  dsimp only [j]
  rw [dif_pos ex,eq]
  omega

/-- With no bound on how a different offset is selected for each product,
a singleton can encode the genuine sum of every eligible pair. -/
theorem per_product_offset (choose : ℕ→ℤ) :
    ∃ j : ℕ→ℤ, ∀ z∈(eligible : Set (ℕ×ℕ)),
      choose (PrimeSumOrderReversals.prodOf z)+j (PrimeSumOrderReversals.prodOf z) =
        ((3*z.1+2*z.2:ℕ):ℤ) :=
  arbitrary_offsets (eligible : Set (ℕ×ℕ)) PrimeSumOrderReversals.prodOf
    (fun z => ((3*z.1+2*z.2:ℕ):ℤ)) PrimeSumOrderReversals.prod_unique choose

/-- Count all offsets in the common list, including the empty list. -/
theorem menu_cap {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1)) :
    (offsetHits choose J).card≤J.card*((19*2^493)*(21*2^491)) := by
  have pool := (card_le_card (offset_sub J rounds)).trans card_biUnion_le
  have cap := sum_le_sum (s:=J) (fun j _ => slice_cap (r+(j:ℝ)))
  simpa only [sum_const,nsmul_eq_mul] using pool.trans cap

/-- Conditional fraction within the admitted window for at most 2^k
preselected signed offsets. k = 256 gives fewer than one in 2^251, and
k = 500 gives fewer than one in 128. Both count actual genuine-sum agreement. -/
theorem admitted_fraction {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ) (k : ℕ)
    (room : k≤507) (budget : J.card≤2^k)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1))
    (est : FixedRatioEdgeDenominator.FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^(507-k)*(offsetHits choose J).card<FixedRatioEdgeDenominator.inputs.card := by
  have cap := (menu_cap J rounds).trans (Nat.mul_le_mul budget
    (by decide +kernel : (19*2^493)*(21*2^491)≤2^993))
  have total : 2^(507-k)*(2^k*2^993)=(2:ℕ)^1500 := by
    rw [←Nat.mul_assoc,←pow_add,←pow_add]
    congr 1; omega
  exact ((Nat.mul_le_mul_left _ cap).trans_eq total).trans_lt
    (FixedRatioEdgeDenominator.population_of_finite est table)

/-- A successful menu entry has the correct square discriminant for the
original 3:2 allocation. Its signed gap is positive throughout the window. -/
theorem hit_discriminant {p q : ℕ} {choose : ℕ→ℤ} {J : Finset ℤ}
    (hit : (p,q)∈offsetHits choose J) :
    ∃ j∈J, 0<3*(p:ℤ)-2*q ∧
      (choose (p*q)+j)^2-24*(p*q:ℕ)=(3*(p:ℤ)-2*q)^2 := by
  obtain ⟨win,j,jm,z⟩ := mem_filter.mp hit
  obtain ⟨el,ed,_⟩ := mem_filter.mp win
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at pm qm
  have sign := FixedRatioPublicEdge.oriented pm.2.pos qm.2.pos
    (by simpa only [X,U] using qm.1.2) ed
  refine ⟨j,jm,sub_pos.mpr (by exact_mod_cast sign),?_⟩
  change choose (p*q)+j=((3*p+2*q:ℕ):ℤ) at z
  rw [z]
  push_cast
  ring

theorem concrete_fractions {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1))
    (est : FixedRatioEdgeDenominator.FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    (J.card≤2^256 → 2^251*(offsetHits choose J).card<FixedRatioEdgeDenominator.inputs.card) ∧
    (J.card≤2^500 → 2^7*(offsetHits choose J).card<FixedRatioEdgeDenominator.inputs.card) :=
  ⟨fun h => admitted_fraction J 256 (by decide) h rounds est table,
   fun h => admitted_fraction J 500 (by decide) h rounds est table⟩

/-- The product may select any one of a fixed family of signed menus. -/
noncomputable def selectedHits {ι : Type*} (choose : ℕ→ℤ) (menus : ι→Finset ℤ) (pick : ℕ→ι) :=
  FixedRatioEdgeDenominator.inputs.filter fun z =>
    ((3*z.1+2*z.2:ℕ):ℤ)-choose (z.1*z.2)∈menus (pick (z.1*z.2))

theorem selection_subset {ι : Type*} {choose : ℕ→ℤ} {menus : ι→Finset ℤ} {pick : ℕ→ι}
    (I : Finset ι) (committed : ∀ z∈FixedRatioEdgeDenominator.inputs,pick (z.1*z.2)∈I) :
    selectedHits choose menus pick⊆offsetHits choose (I.biUnion menus) := by
  intro z hit
  rw [selectedHits,mem_filter] at hit
  rw [offsetHits,mem_filter]
  obtain ⟨win,m⟩ := hit
  exact ⟨win,_,mem_biUnion.mpr ⟨_,committed z win,m⟩,by omega⟩

/-- Even an arbitrary product-dependent choice among 2^256 preselected
menus of 2^120 offsets each has a conditional share below 2^-131. -/
theorem selected_fraction {ι : Type*} {choose : ℕ→ℤ} {r : ℝ} (menus : ι→Finset ℤ)
    (pick : ℕ→ι) (I : Finset ι)
    (committed : ∀ z∈FixedRatioEdgeDenominator.inputs,pick (z.1*z.2)∈I)
    (codes : I.card≤2^256) (size : ∀ i∈I,(menus i).card≤2^120)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1))
    (est : FixedRatioEdgeDenominator.FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^131*(selectedHits choose menus pick).card<FixedRatioEdgeDenominator.inputs.card := by
  have cost : (I.biUnion menus).card≤2^376 := calc
    _ ≤ ∑ i∈I,(menus i).card := card_biUnion_le
    _ ≤ ∑ _i∈I,2^120 := sum_le_sum size
    _ = I.card*2^120 := by simp
    _ ≤ 2^256*2^120 := Nat.mul_le_mul_right _ codes
    _ = _ := by decide +kernel
  exact (Nat.mul_le_mul_left _ (card_le_card (selection_subset I committed))).trans_lt
    (admitted_fraction (I.biUnion menus) 376 (by decide) cost rounds est table)

end PrimeFactors.WeightedEndpointSparseOffsets
