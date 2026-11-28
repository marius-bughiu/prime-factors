import PrimeFactors.FixedRatioEdgeDenominator

/-!
# How many admitted products have a square close to the endpoint label?

Increasing the largest label by B only allows a larger-prime deficit of order
sqrt(B U). We count prime partners at each such larger prime. The bound covers
every positive label through the cutoff, including a choice made after seeing N.
-/

namespace PrimeFactors.FixedRatioEdgeOffsetSearch
open Finset MixedPrefixSample FixedRatioPublicEdge FixedRatioEdgeDenominator
open QuotientStripFixedRationalPrimeBand (radius)
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192
attribute [local irreducible] inputs eligible sample ordered primes

/-- The first endpoint guess is base N + 1. -/
def base (N : ℕ) := 2*U+3*N/U

/-- Any positive label up to the cutoff with an integer square discriminant. -/
noncomputable def hits (B : ℕ) := inputs.filter fun t =>
  ∃ z : ℤ, 0<z ∧ z≤(base (t.1*t.2)+B:ℕ) ∧ IsSquare (z^2-24*(t.1*t.2:ℕ))

private theorem window_bounds {p q : ℕ} (m : (p,q)∈inputs) :
    (p,q)∈eligible ∧ 2*(U:ℝ)^2≤3*((p:ℝ)*q) ∧
      (U:ℝ)^2/((lower+delta)*q)≤p ∧ (p:ℝ)≤(U:ℝ)^2/(lower*q) := by
  obtain ⟨el,edge,top⟩ := mem_filter.mp (by simpa only [inputs] using m)
  have qs := el
  rw [eligible,sample,mem_filter] at qs
  obtain ⟨_,qm,_⟩ := mem_ordered.mp qs.1
  rw [primes,mem_filter] at qm
  have qp : 0<(q:ℝ) := by exact_mod_cast qm.2.pos
  have ep : 0<lower+delta := by norm_num [lower,delta,radius]
  have lp : 0<lower := by norm_num [lower,radius]
  have e : (U:ℝ)^2≤(lower+delta)*((p:ℝ)*q) := by simpa only [Edge,Nat.cast_mul] using edge
  change lower*((p:ℝ)*q)<(U:ℝ)^2 at top
  refine ⟨el,?_,(div_le_iff₀ (mul_pos ep qp)).mpr ?_,(le_div_iff₀ (mul_pos lp qp)).mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_right (by norm_num [lower,delta,radius] : lower+delta≤3/2)
        (by positivity : 0≤(p:ℝ)*q)
    calc 2*(U:ℝ)^2 ≤ 2*(3/2*((p:ℝ)*q)) := mul_le_mul_of_nonneg_left (e.trans h) (by norm_num)
         _ = _ := by ring
  · linarith only [show (lower+delta)*((p:ℝ)*q)=(p:ℝ)*((lower+delta)*q) by ring,e]
  · linarith only [show lower*((p:ℝ)*q)=(p:ℝ)*(lower*q) by ring,top]

/-- The quadratic part of the endpoint error controls the deficit even when
the allowed displacement is much larger than one integer label. -/
theorem curvature {p q u b : ℝ} (up : 0<u) (qp : 0≤q) (qu : q≤u)
    (full : 2*u^2≤3*p*q) (label : (3*p+2*q)*u≤2*u^2+3*p*q+b*u) :
    2*(u-q)^2≤b*q := by
  have err : (u-q)*(3*p-2*u)≤b*u := by nlinarith only [label]
  have lift := mul_le_mul_of_nonneg_right err qp
  have quad := mul_le_mul_of_nonneg_left full (sub_nonneg.mpr qu)
  apply (mul_le_mul_iff_of_pos_right up).mp
  nlinarith only [lift,quad]

private theorem label_ceiling {p q B : ℕ} (m : (p,q)∈inputs) (budget : B≤2^960) :
    ((base (p*q)+B:ℕ):ℝ)^2 < 25*((p:ℝ)*q) := by
  obtain ⟨_,low,_,_⟩ := window_bounds m
  obtain ⟨_,_,top⟩ := mem_filter.mp (by simpa only [inputs] using m)
  change lower*((p:ℝ)*q)<(U:ℝ)^2 at top
  have nlim : (p:ℝ)*q≤(1001/1500)*(U:ℝ)^2 := by
    apply (mul_le_mul_iff_of_pos_left (by norm_num [lower,radius] : 0<lower)).mp
    exact top.le.trans (by norm_num [lower,radius,U])
  have fl : ((3*(p*q)/U:ℕ):ℝ)*U≤3*((p:ℝ)*q) := by exact_mod_cast Nat.div_mul_le_self (3*(p*q)) U
  have br : (B:ℝ)≤(2:ℝ)^960 := by exact_mod_cast budget
  have cap : ((base (p*q)+B:ℕ):ℝ)≤(401/100)*(U:ℝ) := by
    simp only [base,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    apply (mul_le_mul_iff_of_pos_right (by norm_num [U] : 0<(U:ℝ))).mp
    have carry := mul_le_mul_of_nonneg_right br (by positivity : 0≤(U:ℝ))
    have pad : (2:ℝ)^960*U≤(1/200)*(U:ℝ)^2 := by norm_num [U]
    calc
      _ = 2*(U:ℝ)^2+((3*(p*q)/U:ℕ):ℝ)*U+(B:ℝ)*U := by ring
      _ ≤ 2*(U:ℝ)^2+3*((1001/1500)*(U:ℝ)^2)+(1/200)*(U:ℝ)^2 :=
        add_le_add (add_le_add_left (fl.trans (mul_le_mul_of_nonneg_left nlim (by norm_num))) _) (carry.trans pad)
      _ ≤ _ := by norm_num [U]
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  calc
    _ ≤ _ := sq
    _ < (25/3)*(2*(U:ℝ)^2) := by norm_num [U]
    _ ≤ (25/3)*(3*((p:ℝ)*q)) := mul_le_mul_of_nonneg_left low (by norm_num)
    _ = _ := by ring

private theorem deficit {p q B : ℕ} (m : (p,q)∈hits B) (budget : B≤2^960) :
    p∈primes ∧ q∈primes ∧ (q:ℝ)≤U ∧ 2*((U:ℝ)-q)^2≤B*q := by
  obtain ⟨inside,z,zp,zb,sq⟩ := mem_filter.mp (by simpa only [hits] using m)
  obtain ⟨el,low,_,_⟩ := window_bounds inside
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,_,size,_⟩ := mem_ordered.mp el.1
  refine ⟨pm,qm,?_⟩
  rw [primes,mem_filter,mem_Ico] at pm qm
  have qu : q≤U := qm.1.2.le
  have qr : (q:ℝ)≤U := by exact_mod_cast qu
  have small := label_ceiling inside budget
  have zr : (z:ℝ)≤(base (p*q)+B:ℕ) := by exact_mod_cast zb
  have zs := (pow_le_pow_left₀ (by exact_mod_cast zp.le : 0≤(z:ℝ)) zr 2).trans_lt small
  have only := FixedRatioSquareOccurrences.isolated pm.2 qm.2 el.2 (by omega)
    ((by decide +kernel : 25≤2*X^2).trans size) zp (by exact_mod_cast zs) sq
  rw [only] at zb
  have sum : 3*p+2*q≤base (p*q)+B := by exact_mod_cast zb
  have scale := Nat.mul_le_mul_right U sum
  unfold base at scale
  have cap : (3*p+2*q)*U≤2*U^2+3*(p*q)+B*U := by
    nlinarith only [scale,Nat.div_mul_le_self (3*(p*q)) U]
  exact ⟨qr,curvature (by norm_num [U]) (Nat.cast_nonneg q) qr
    (by simpa only [mul_assoc] using low) (by rw [mul_assoc (3:ℝ) p q]; exact_mod_cast cap)⟩

/-- A radius D satisfying B U ≤ 2D² bounds the number of larger primes.
Each has a short interval of possible smaller partners from the public window. -/
theorem population {B D : ℕ} (budget : B≤2^960) (large : 2^500≤D)
    (small : D≤2^992) (rad : B*U≤2*D^2) :
    10*(hits B).card≤D*(21*2^491) := by
  let Q := (hits B).image Prod.snd
  let P (q : ℕ) := primes.filter fun p => (p,q)∈hits B
  have radius {p q : ℕ} (m : (p,q)∈hits B) : (U:ℝ)-D≤q := by
    obtain ⟨_,_,qu,curv⟩ := deficit m budget
    have up : (B:ℝ)*q≤(B:ℝ)*U := mul_le_mul_of_nonneg_left qu (Nat.cast_nonneg B)
    have rr : (B:ℝ)*U≤2*(D:ℝ)^2 := by exact_mod_cast rad
    by_contra! bad
    have gt : (D:ℝ)<(U:ℝ)-q := by linarith only [bad]
    have sq := pow_lt_pow_left₀ gt (Nat.cast_nonneg (α:=ℝ) D) (by decide : 2≠0)
    nlinarith only [sq,curv,rr,up]
  have info : ∀ q∈Q,q∈primes ∧ (U:ℝ)-D≤q ∧ (q:ℝ)≤U := by
    rintro q h
    obtain ⟨⟨p,q⟩,m,rfl⟩ := mem_image.mp h
    exact ⟨(deficit m budget).2.1,radius m,(deficit m budget).2.2.1⟩
  have qs := FixedRatioFamilySieve.single (p:=1) (by decide) (sub_le_self (U:ℝ) (Nat.cast_nonneg D)) Q
    (fun q h => by simpa only [Nat.cast_one,div_one,Set.mem_Icc] using info q h)
  have qc : 10*Q.card≤D := by
    have dr : (2:ℝ)^500≤D := by exact_mod_cast large
    have extra : (10:ℝ)+110*2^323≤2^500 := by norm_num
    exact_mod_cast (show 10*(Q.card:ℝ)≤D by push_cast at qs; linarith only [qs,dr,extra])
  have pc (q : ℕ) (qm : q∈Q) : (P q).card≤21*2^491 := by
    obtain ⟨_,ql,_⟩ := info q qm
    have dr : (D:ℝ)≤(2:ℝ)^992 := by exact_mod_cast small
    have ql' : (U:ℝ)-2^992≤q := by linarith only [ql,dr]
    have pos : 0<(q:ℝ) := (by norm_num [U] : 0<(U:ℝ)-2^992).trans_le ql'
    let t : ℝ := (U:ℝ)^2/lower-(U:ℝ)^2/(lower+delta)
    have span : (U:ℝ)^2/(lower*q)-(U:ℝ)^2/((lower+delta)*q)≤(57:ℝ)*2^493 := by
      rw [show (U:ℝ)^2/(lower*q)-(U:ℝ)^2/((lower+delta)*q)=t/q by simp only [t,sub_div,div_div]]
      apply (div_le_iff₀ pos).mpr
      exact (by norm_num [t,U,lower,delta,QuotientStripFixedRationalPrimeBand.radius] :
        t≤57*(2:ℝ)^493*((U:ℝ)-2^992)).trans (mul_le_mul_of_nonneg_left ql' (by norm_num))
    obtain ⟨⟨p,q⟩,h,rfl⟩ := mem_image.mp qm
    have inner := (mem_filter.mp (by simpa only [hits] using h)).1
    have f := (window_bounds inner).2.2
    have len := FixedRatioFamilySieve.single (p:=1) (by decide) (f.1.trans f.2) (P q) (by
      intro s sm
      obtain ⟨sp,hm⟩ := mem_filter.mp sm
      have si := (mem_filter.mp (by simpa only [hits] using hm)).1
      exact ⟨sp,by simpa only [Nat.cast_one,div_one,Set.mem_Icc] using (window_bounds si).2.2⟩)
    simp only [Nat.cast_one,one_mul] at len
    exact_mod_cast len.trans (le_trans (by linarith only [span]) (by norm_num :
      ((57*(2:ℝ)^493+1)/11+2^323)≤21*2^491))
  let row (q : ℕ) := (P q).image fun p => (p,q)
  have sub : hits B⊆Q.biUnion row := by
    rintro ⟨p,q⟩ m
    exact mem_biUnion.mpr ⟨q,mem_image_of_mem Prod.snd m,
      mem_image_of_mem _ (mem_filter.mpr ⟨(deficit m budget).1,m⟩ : p∈P q)⟩
  have card : (hits B).card≤Q.card*(21*2^491) := calc
    _ ≤ ∑ q∈Q,(row q).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _q∈Q,21*2^491 := sum_le_sum (fun q qm => card_image_le.trans (pc q qm))
    _ = _ := by simp
  calc 10*(hits B).card ≤ 10*(Q.card*(21*2^491)) := Nat.mul_le_mul_left _ card
       _ = (10*Q.card)*(21*2^491) := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ qc

/-- Fraction among admitted inputs, conditional on the two named prime-count estimates. -/
theorem fraction_of_finite {B D k : ℕ} (est : FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable)
    (budget : B≤2^960) (large : 2^500≤D) (small : D≤2^992) (rad : B*U≤2*D^2)
    (limit : 2^k*(D*(21*2^491))≤10*2^1500) : 2^k*(hits B).card < inputs.card := by
  have cap := Nat.mul_le_mul_left (2^k) (population budget large small rad)
  have ordered : 10*(2^k*(hits B).card)≤10*2^1500 := by
    rw [show 10*(2^k*(hits B).card)=2^k*(10*(hits B).card) by ring]
    exact cap.trans limit
  exact (Nat.le_of_mul_le_mul_left ordered (by decide)).trans_lt
    (FixedRatioEdgeDenominator.population_of_finite est table)

/-- Even a sweep of 2^512 offsets above the endpoint splits fewer than one
in 2^240 admitted products under the stated population premises. -/
theorem half_width (est : Estimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^240*(hits (2^512)).card < inputs.card :=
  fraction_of_finite (D:=3*2^766) (finite_of_estimate est) table (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A sweep of 2^960 offsets still succeeds on fewer than one in 65536. -/
theorem broad (est : Estimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^16*(hits (2^960)).card < inputs.card :=
  fraction_of_finite (D:=3*2^990) (finite_of_estimate est) table (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end PrimeFactors.FixedRatioEdgeOffsetSearch
