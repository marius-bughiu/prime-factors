import PrimeFactors.WeightedEndpointSparseOffsets
import PrimeFactors.WeightedBands
import PrimeFactors.QuotientStripGlobalSquare
import PrimeFactors.FixedRatioEdgeOffsetSearch

/-!
# Other proper factor allocations at fixed offsets

For an ordered balanced prime product in the public edge window, a proper
factor allocation of 6pq yields one of four sums. This module counts the
three sums other than 3p+2q for a finite menu of offsets from the same
rounded endpoint. The rounding rule can depend on the product. The offsets
in the menu are shared by the input population.
-/

namespace PrimeFactors.WeightedEndpointOtherAllocations
open Finset MixedPrefixSample FixedRatioPublicEdge FixedRatioEdgeDenominator
open QuotientStripFixedRationalPrimeBand (radius)
open private PrimeFactors.card_le_real_diameter from PrimeFactors.WeightedBands
open scoped Classical
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

attribute [local irreducible] inputs eligible sample ordered primes

/-- Exactly the allocations with product six other than the designated 3:2 trace. -/
def Other (a b : ℕ) : Prop := (a=2 ∧ b=3) ∨ (a=6 ∧ b=1) ∨ (a=1 ∧ b=6)

/-- A split giving a proper gcd restricts the trace to the four allocations.
The hypothesis permits either coordinate of the factor pair to be named first. -/
theorem proper_allocations {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (prod : x*y=6*(p*q)) (nontrivial : 1<(p*q).gcd x) (proper : (p*q).gcd x<p*q) :
    x+y=3*p+2*q ∨ ∃ a b : ℕ, Other a b ∧ x+y=a*p+b*q := by
  obtain ⟨b,a,eq,lab⟩ := ShiftedEndpointPopulation.allocation hp hq ne prod nontrivial proper
  have m : (a,b) ∈ Nat.divisorsAntidiagonal 6 :=
    Nat.mem_divisorsAntidiagonal.mpr ⟨(Nat.mul_comm a b).trans eq.symm,by decide⟩
  have choices : ∀ s ∈ Nat.divisorsAntidiagonal 6,
      s=(3,2) ∨ Other s.1 s.2 := by unfold Other; decide
  rcases choices _ m with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact Or.inl lab
  · exact Or.inr ⟨a,b,h,lab⟩

private noncomputable abbrev lowN : ℝ := (U:ℝ)^2/(lower+delta)
private noncomputable abbrev highN : ℝ := (U:ℝ)^2/lower

private theorem slab {p q : ℕ} (m : (p,q)∈inputs) :
    2*(U:ℝ)/3≤p ∧ 4*(U:ℝ)/5≤q ∧ (q:ℝ)≤U ∧ p≤q ∧ lowN≤(p:ℝ)*q ∧ (p:ℝ)*q≤highN := by
  obtain ⟨el,edge,top⟩ := mem_filter.mp (by simpa only [inputs] using m)
  rw [eligible,sample,mem_filter] at el
  obtain ⟨_,qm,_,_,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter,mem_Ico] at qm
  have qu : (q:ℝ)≤U := by exact_mod_cast (show q≤U by simpa only [X,U] using qm.1.2.le)
  have pq : (p:ℝ)≤q := by exact_mod_cast el.2.le
  have en : lowN≤(p:ℝ)*q := (div_le_iff₀ (by norm_num [lower,delta,radius] : 0<lower+delta)).2 (by
    simpa only [Edge,Nat.cast_mul,mul_comm (lower+delta)] using edge)
  have hi : (p:ℝ)*q≤highN := (le_div_iff₀ (by norm_num [lower,radius] : 0<lower)).2
    (by simpa only [mul_comm lower] using top.le)
  have bot : 2*(U:ℝ)^2/3≤(p:ℝ)*q := (by norm_num [lowN,lower,delta,radius,U] : _≤lowN).trans en
  have pc : 2*(U:ℝ)/3≤p := by
    apply (mul_le_mul_iff_of_pos_right (by norm_num [U] : (0:ℝ)<U)).mp
    calc
      _ = 2*(U:ℝ)^2/3 := by ring
      _ ≤ _ := bot.trans (mul_le_mul_of_nonneg_left qu (Nat.cast_nonneg p))
  have qc : 4*(U:ℝ)/5≤q := by
    apply le_of_not_gt
    intro h
    have sq := mul_self_lt_mul_self (Nat.cast_nonneg (α:=ℝ) q) h
    nlinarith only [sq,bot,mul_le_mul_of_nonneg_right pq (Nat.cast_nonneg q),
      show (0:ℝ)<(U:ℝ)^2 by positivity]
  exact ⟨pc,qc,qu,el.2.le,en,hi⟩

private noncomputable def deviation (a b : ℕ) (p q : ℕ) : ℝ :=
  (a:ℝ)*p+b*q-2*U-3*(p:ℝ)*q/U

/-- Members of one allocation in a common real deviation interval of width one. -/
noncomputable def slice (a b : ℕ) (t : ℝ) :=
  inputs.filter fun row => t≤deviation a b row.1 row.2 ∧ deviation a b row.1 row.2≤t+1

/-- The slope in q stays away from zero on all three allocations.
The drift in the product coordinate is measured relative to that slope. -/
private theorem slopes {a b : ℕ} (alt : Other a b) {x y : ℝ}
    (lo : 2/3≤x) (hi : x≤1) (yl : 1≤y) (yh : y≤5/4) :
    1≤|(b:ℝ)-a*x| ∧ |(a:ℝ)*y-3|≤(3/2)*|(b:ℝ)-a*x| := by
  rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  all_goals norm_num only [Nat.cast_ofNat,Nat.cast_one,one_mul]
  all_goals first
    | rw [abs_of_nonneg (show 0≤3-2*x by linarith), abs_of_nonpos (show 2*y-3≤0 by linarith)]
    | rw [abs_of_nonpos (show 1-6*x≤0 by linarith), abs_of_nonneg (show 0≤6*y-3 by linarith)]
    | rw [abs_of_nonneg (show 0≤6-x by linarith), abs_of_nonpos (show y-3≤0 by linarith)]
  all_goals constructor <;> linarith

/-- For a fixed alternative and one offset, the larger primes span at most 2^500. -/
theorem q_span {a b p q p' q' : ℕ} (alt : Other a b) {t : ℝ}
    (s : (p,q)∈slice a b t) (s' : (p',q')∈slice a b t) (qq : q≤q') :
    (q':ℝ)-q ≤ 2^500 := by
  obtain ⟨m,lo,hi⟩ := mem_filter.mp (by simpa only [slice] using s)
  obtain ⟨m',lo',hi'⟩ := mem_filter.mp (by simpa only [slice] using s')
  obtain ⟨pl,_,_,pq,nl,nh⟩ := slab m
  obtain ⟨_,ql,qu,_,nl',nh'⟩ := slab m'
  have up : 0<(U:ℝ) := by norm_num [U]
  have qp : 0<(q':ℝ) := by linarith only [up,ql]
  let g := (b:ℝ)-a*((p:ℝ)/q')
  let d := (a:ℝ)*((U:ℝ)/q')-3
  have e := slopes alt
    (x:=(p:ℝ)/q') ((le_div_iff₀ qp).2 ((mul_le_mul_of_nonneg_left qu (by norm_num : (0:ℝ)≤2/3)).trans (by linarith only [pl])))
    ((div_le_one qp).2 (by exact_mod_cast pq.trans qq))
    ((one_le_div qp).2 qu) ((div_le_iff₀ qp).2 (by linarith only [ql]))
  change 1≤|g| ∧ |d|≤3/2*|g| at e
  have deltaN : |((p':ℝ)*q'-p*q)/U|≤2^499 := by
    rw [abs_div,abs_of_pos up]
    apply (div_le_iff₀ up).2
    have width : highN-lowN≤(2:ℝ)^499*U := by norm_num [highN,lowN,lower,delta,radius,U]
    exact abs_le.mpr ⟨by linarith only [nl',nh,width],by linarith only [nh',nl,width]⟩
  have move : |deviation a b p' q'-deviation a b p q|≤1 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  have identity : g*((q':ℝ)-q)=deviation a b p' q'-deviation a b p q-
      (((p':ℝ)*q'-p*q)/U)*d := by
    dsimp only [g,d,deviation]
    field_simp
    ring
  have ns : 0≤(q':ℝ)-q := sub_nonneg.mpr (by exact_mod_cast qq)
  have step : |g| *((q':ℝ)-q)≤1+2^499*((3/2)*|g|) := calc
    _ = |g*((q':ℝ)-q)| := by rw [abs_mul,abs_of_nonneg ns]
    _ ≤ |deviation a b p' q'-deviation a b p q| + |(((p':ℝ)*q'-p*q)/U)*d| := by
      rw [identity]; exact abs_sub ..
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add move (mul_le_mul deltaN e.2 (abs_nonneg _) (by positivity))
  apply (mul_le_mul_iff_of_pos_left (zero_lt_one.trans_le e.1)).mp
  nlinarith only [step,e.1,mul_nonneg (by norm_num : 0≤(2:ℝ)^500-1-3/2*2^499) (abs_nonneg g)]

/-- With the larger prime fixed, one alternative and one offset allow at most
three consecutive integer positions for its smaller partner. -/
theorem p_span {a b p p' q : ℕ} (alt : Other a b) {t : ℝ}
    (s : (p,q)∈slice a b t) (s' : (p',q)∈slice a b t) (ord : p≤p') : p'≤p+2 := by
  obtain ⟨m,lo,hi⟩ := mem_filter.mp (by simpa only [slice] using s)
  obtain ⟨_,lo',hi'⟩ := mem_filter.mp (by simpa only [slice] using s')
  obtain ⟨_,ql,qu,_,_,_⟩ := slab m
  have up : 0<(U:ℝ) := by norm_num [U]
  have low : 4/5≤(q:ℝ)/U := (le_div_iff₀ up).2 (by linarith only [ql])
  have high : (q:ℝ)/U≤1 := (div_le_one up).2 qu
  have slope : 2/5≤|(a:ℝ)-3*((q:ℝ)/U)| := by
    rcases alt with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
    all_goals norm_num only [Nat.cast_ofNat,Nat.cast_one]
    · apply le_trans _ (neg_le_abs _); linarith only [low]
    · apply le_trans _ (le_abs_self _); linarith only [high]
    · apply le_trans _ (neg_le_abs _); linarith only [low]
  have non : 0≤(p':ℝ)-p := sub_nonneg.mpr (by exact_mod_cast ord)
  have ib : deviation a b p' q-deviation a b p q=((p':ℝ)-p)*((a:ℝ)-3*((q:ℝ)/U)) := by
    dsimp only [deviation]; ring
  have h : |deviation a b p' q-deviation a b p q|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [ib,abs_mul,abs_of_nonneg non] at h
  have lt : (p':ℝ)<p+3 := by nlinarith only [h,mul_le_mul_of_nonneg_left slope non]
  exact Nat.le_of_lt_succ (by exact_mod_cast lt)

/-- Uniform number of integer pairs in any one alternative slice. -/
theorem slice_cap {a b : ℕ} (alt : Other a b) (t : ℝ) :
    (slice a b t).card ≤ (2^500+1)*3 := by
  let S := slice a b t
  let Q := S.image Prod.snd
  let P (q : ℕ) := (S.image Prod.fst).filter fun p => (p,q)∈S
  have qc : Q.card ≤ 2^500+1 := by
    have bd := PrimeFactors.card_le_real_diameter Q (by positivity : (0:ℝ)≤2^500) (by
      intro q qm q' qm' ord
      obtain ⟨⟨p,q⟩,hm,rfl⟩ := mem_image.mp qm
      obtain ⟨⟨p',q'⟩,hm',rfl⟩ := mem_image.mp qm'
      exact q_span alt hm hm' ord)
    exact_mod_cast bd
  have pc (q : ℕ) : (P q).card≤3 := by
    have bd := PrimeFactors.card_le_real_diameter (P q) (by norm_num : (0:ℝ)≤2) (by
      intro p hp p' hp' ord
      have ii := p_span alt (mem_filter.mp hp).2 (mem_filter.mp hp').2 ord
      have ir : (p':ℝ)≤p+2 := by exact_mod_cast ii
      linarith only [ir])
    exact_mod_cast bd
  let row (q : ℕ) := (P q).image fun p => (p,q)
  have sub : S⊆Q.biUnion row := by
    rintro ⟨p,q⟩ m
    refine mem_biUnion.mpr ⟨q,mem_image_of_mem Prod.snd m,?_⟩
    exact mem_image_of_mem (fun p => (p,q))
      (mem_filter.mpr ⟨mem_image_of_mem Prod.fst m,m⟩ : p∈P q)
  calc
    _ ≤ ∑ q∈Q,(row q).card := (card_le_card sub).trans card_biUnion_le
    _ ≤ ∑ _q∈Q,3 := sum_le_sum (fun q _ => card_image_le.trans (pc q))
    _ = Q.card*3 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ qc

/-- An eligible pair in the product window with one of the three other
allocations at an offset in a common signed menu. -/
noncomputable def otherHits (choose : ℕ→ℤ) (J : Finset ℤ) :=
  inputs.filter fun z => ∃ j∈J, ∃ a b : ℕ, Other a b ∧
    choose (z.1*z.2)+j=((a*z.1+b*z.2:ℕ):ℤ)

/-- All three other allocations together require fewer than 2^504 input
pairs per listed offset. The bound includes arbitrarily distant offsets. -/
theorem other_cap {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1)) :
    (otherHits choose J).card≤J.card*(9*(2^500+1)) := by
  let rows (t : ℝ) := (slice 2 3 t ∪ slice 6 1 t) ∪ slice 1 6 t
  have one (t : ℝ) : (rows t).card ≤ 9*(2^500+1) := by
    have c1 := slice_cap (a:=2) (b:=3) (Or.inl ⟨rfl,rfl⟩) t
    have c2 := slice_cap (a:=6) (b:=1) (Or.inr (Or.inl ⟨rfl,rfl⟩)) t
    have c3 := slice_cap (a:=1) (b:=6) (Or.inr (Or.inr ⟨rfl,rfl⟩)) t
    exact (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
  have sub : otherHits choose J⊆J.biUnion (fun j => rows (r+(j:ℝ))) := by
    rintro ⟨p,q⟩ mem
    obtain ⟨win,j,jm,a,b,ab,lab⟩ := mem_filter.mp mem
    refine mem_biUnion.mpr ⟨j,jm,?_⟩
    have lr : (choose (p*q):ℝ)+j=(a:ℝ)*p+b*q := by exact_mod_cast lab
    have dev : deviation a b p q =
        (choose (p*q):ℝ)+j-WeightedEndpointAllProducts.endpoint 3 2 (p*q) := by
      rw [lr]
      simp only [deviation,WeightedEndpointAllProducts.endpoint,Nat.cast_mul,Nat.cast_ofNat]
      ring
    have v := rounds (p*q)
    have good : (p,q)∈slice a b (r+(j:ℝ)) :=
      mem_filter.mpr ⟨win,by change _≤deviation a b p q ∧ deviation a b p q≤_; rw [dev];
                              exact ⟨by linarith only [v.1],by linarith only [v.2]⟩⟩
    rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl good)))
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr good)))
    · exact mem_union.mpr (Or.inr good)
  have sum := sum_le_sum (s:=J) (fun j _ => one (r+(j:ℝ)))
  simpa only [sum_const,nsmul_eq_mul] using ((card_le_card sub).trans card_biUnion_le).trans sum

/-- An integral factor pair with a proper gcd witnesses a successful split
at a positive square label. A square yielding only trivial gcds is excluded. -/
noncomputable def properHits (choose : ℕ→ℤ) (J : Finset ℤ) :=
  inputs.filter fun z => ∃ j∈J, ∃ x y : ℕ,
    x*y=6*(z.1*z.2) ∧ 1<(z.1*z.2).gcd x ∧ (z.1*z.2).gcd x<z.1*z.2 ∧
    choose (z.1*z.2)+j=((x+y:ℕ):ℤ)

/-- A square discriminant at a listed nonnegative label lies in the counted
event whenever either of its two half-sums has a proper gcd with the input. -/
theorem proper_hit_of_square {choose : ℕ→ℤ} {J : Finset ℤ} {p q z d : ℕ} {j : ℤ}
    (win : (p,q)∈inputs) (jm : j∈J) (label : choose (p*q)+j=z)
    (square : z^2=d^2+24*(p*q))
    (gcd : (1<(p*q).gcd ((z-d)/2) ∧ (p*q).gcd ((z-d)/2)<p*q) ∨
      (1<(p*q).gcd ((z+d)/2) ∧ (p*q).gcd ((z+d)/2)<p*q)) :
    (p,q)∈properHits choose J := by
  have row : QuotientStripGlobalSquare.Row (p*q) 6 z d := by
    simpa only [QuotientStripGlobalSquare.Row,show 4*6=24 by decide] using square
  obtain ⟨sum,prod,_⟩ := QuotientStripGlobalSquare.halves row
  rcases gcd with ⟨nt,pr⟩|⟨nt,pr⟩
  · exact mem_filter.mpr ⟨win,j,jm,_,_,prod,nt,pr,by simpa only [sum] using label⟩
  · exact mem_filter.mpr ⟨win,j,jm,_,_,(Nat.mul_comm _ _).trans prod,nt,pr,
      by simpa only [(Nat.add_comm _ _).trans sum] using label⟩

theorem proper_subset (choose : ℕ→ℤ) (J : Finset ℤ) :
    properHits choose J ⊆ WeightedEndpointSparseOffsets.offsetHits choose J ∪ otherHits choose J := by
  rintro ⟨p,q⟩ m
  obtain ⟨win,j,jm,x,y,prod,nt,pr,lab⟩ := mem_filter.mp m
  obtain ⟨el,_,_⟩ := mem_filter.mp (by simpa only [inputs] using win)
  rw [eligible,sample,mem_filter] at el
  obtain ⟨pm,qm,ne,_,_⟩ := mem_ordered.mp el.1
  rw [primes,mem_filter] at pm qm
  rcases proper_allocations pm.2 qm.2 ne prod nt pr with h|⟨a,b,ab,h⟩
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨win,j,jm,by simpa only [h] using lab⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨win,j,jm,a,b,ab,by simpa only [h] using lab⟩))

/-- Even after the three alternative allocations are included, a common menu
has at most 2^993 genuine proper splits per offset in the product window. -/
theorem proper_cap {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1)) :
    (properHits choose J).card ≤ J.card*2^993 := calc
  _ ≤ _ := (card_le_card (proper_subset choose J)).trans (card_union_le _ _)
  _ ≤ _ := Nat.add_le_add (WeightedEndpointSparseOffsets.menu_cap J rounds) (other_cap J rounds)
  _ ≤ _ := by rw [←Nat.mul_add]; exact Nat.mul_le_mul_left _ (by decide +kernel)

/-- Conditional fraction for proper gcd hits over the admitted population.
For 2^256 offsets it is below 2^-251, and for 2^500 offsets below 2^-7. -/
theorem admitted_fraction {choose : ℕ→ℤ} {r : ℝ} (J : Finset ℤ) (k : ℕ)
    (room : k≤507) (budget : J.card≤2^k)
    (rounds : ∀ N,(choose N:ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N∈Set.Icc r (r+1))
    (est : FiniteEstimate) (table : FixedRatioBandPopulationShare.RangeTable) :
    2^(507-k)*(properHits choose J).card < inputs.card := by
  have cap := (proper_cap J rounds).trans (Nat.mul_le_mul_right _ budget)
  have total : 2^(507-k)*(2^k*2^993)=(2:ℕ)^1500 := by
    rw [←Nat.mul_assoc,←pow_add,←pow_add]; congr 1; omega
  exact ((Nat.mul_le_mul_left _ cap).trans_eq total).trans_lt (population_of_finite est table)

/-- Natural division in the explicit floor endpoint gives a rounding error in
[-1,0]. This specializes the arbitrary menu bounds to the published baseline. -/
theorem base_rounds (N : ℕ) :
    ((FixedRatioEdgeOffsetSearch.base N:ℕ):ℝ)-WeightedEndpointAllProducts.endpoint 3 2 N
      ∈ Set.Icc (-1) (-1+1) := by
  have up : (0:ℝ)<U := by norm_num [U]
  have down : ((3*N/U:ℕ):ℝ)*U≤3*(N:ℝ) := by exact_mod_cast Nat.div_mul_le_self (3*N) U
  have above : (3:ℝ)*N<U*(((3*N/U:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (3*N) (by decide +kernel : 0<U)
  have h1 := (le_div_iff₀ up).2 down
  have h2 := (div_lt_iff₀ up).2 (by simpa only [mul_comm (U:ℝ)] using above)
  simp only [Set.mem_Icc,FixedRatioEdgeOffsetSearch.base,WeightedEndpointAllProducts.endpoint,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  constructor <;> linarith only [h1,h2]

end PrimeFactors.WeightedEndpointOtherAllocations
