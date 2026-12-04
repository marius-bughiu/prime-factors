import PrimeFactors.BinarySplitSquarePopulation

/-! A reserved negative unit leaves ordinary binary powers of N+1.
The true gap gives a complete square certificate. A second nonnegative
orientation occurs precisely at twin primes, where it costs zero splits. -/
namespace PrimeFactors.BinarySplitGap
open Finset SignedBandQuadratic MixedPrefixSample PrimeSquareSumWeights
open scoped Classical
open private PrimeFactors.mem_semiprime_divisors from PrimeFactors.ThetaResidues
open private PrimeFactors.BinarySplitSquarePopulation.codes PrimeFactors.BinarySplitSquarePopulation.coded
  PrimeFactors.BinarySplitSquarePopulation.code_size from PrimeFactors.BinarySplitSquarePopulation
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

def residual (p q : ℕ) := q-p+2
def other (p q : ℕ) := (p-1)*(q+1)
noncomputable def gapCost (p q : ℕ) := padicValNat 2 ((p*q+1).choose (residual p q))

theorem total {p q : ℕ} (pos : 0<p) (ord : p≤q) : residual p q+other p q=p*q+1 := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ord
  simp only [residual,other,Nat.succ_sub_one,Nat.add_sub_cancel_left,Nat.succ_eq_add_one]
  ring

theorem complete {p q : ℕ} (pos : 0<p) (ord : p≤q) :
    BinarySplitSquare.Exposes (p*q+1) (residual p q) (other p q) (gapCost p q) ∧
    readouts (p*q) (-1) (other p q)={p,q} ∧
    discriminant ((p:ℤ)*q) (-1) (other p q)=((p:ℤ)+q)^2 := by
  have eq := gcd_table (p:=p) (q:=q) (A:=(p:ℤ)-1) (a:=1)
    (B:=-1) (b:=(q:ℤ)+1) (by ring) (by ring)
  refine ⟨(BinarySplitSquare.exposes_iff (total pos ord)).mpr
    (BinarySplitSquare.cost_eq_valuation (total pos ord)).le,?_,?_⟩
  · simpa [other,Nat.cast_sub (show 1≤p by omega),mul_comm] using eq
  · simp only [other,Nat.cast_mul,Nat.cast_sub (show 1≤p by omega),Nat.cast_add,Nat.cast_one,discriminant]
    ring

/-- The extra zero-residual orientation at a twin pair reads the
same two factors as the positive residual. -/
theorem twin_readouts (p : ℕ) :
    readouts (p*(p+2)) (-1) ((p*(p+2)+1:ℕ):ℤ)={p,p+2} := by
  have eq := gcd_table (p:=p+2) (q:=p) (A:=(p:ℤ)+1) (a:=1)
    (B:=-1) (b:=(p:ℤ)+1) (by push_cast; ring) (by ring)
  rw [Nat.mul_comm (p+2) p] at eq
  have square : ((p*(p+2)+1:ℕ):ℤ)=((p:ℤ)+1)*((p:ℤ)+1) := by push_cast; ring
  simpa only [one_mul,Int.natAbs_neg,Int.natAbs_one,Nat.gcd_one_right,mul_one,
    square,Finset.pair_comm (p+2) p] using eq

theorem mass {p q : ℕ} (pos : 0<p) (ord : p≤q) :
    1+residual p q+other p q=p*q+2 := by have := total pos ord; omega

/-- Only squares with positive other group are counted; the empty other
group gives the same tautological square for every N. -/
theorem unique_residual {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ord : p<q) (po : Odd p) (qo : Odd q)
    (sum : r+t=p*q+1) (positive : 0<t)
    (square : ∃ w : ℤ, discriminant ((p:ℤ)*q) (-1) t=w^2) :
    r=residual p q ∨ (r=0 ∧ q=p+2) := by
  obtain ⟨w,hw⟩ := square
  let D := discriminant ((p:ℤ)*q) (-1) t
  have root : (Int.sqrt D)^2=D := by
    change D=w^2 at hw
    rw [hw,pow_two w,Int.sqrt_eq,Int.natCast_natAbs,sq_abs,pow_two]
  have rr : (p:ℤ)*q-(-1)-t=r := by
    have cast : (r:ℤ)+t=(p:ℤ)*q+1 := by exact_mod_cast sum
    linarith
  have halves := square_halves root
  rw [rr] at halves
  change 2*_= (r:ℤ)+Int.sqrt D ∧ 2*_= (r:ℤ)-Int.sqrt D at halves
  let X := high ((p:ℤ)*q) (-1) t - 1
  let Y := low ((p:ℤ)*q) (-1) t - 1
  have xy : X*Y = -((p:ℤ)*q) := by simpa [X,Y,sub_eq_add_neg] using square_shifted_product root
  have yx : Y≤X := by dsimp only [X,Y]; linarith only [halves.1,halves.2,Int.sqrt_nonneg D]
  have negprod : X*Y<0 := by rw [xy,neg_lt_zero]; exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have signs : 0<X ∧ Y<0 := (mul_neg_iff.mp negprod).resolve_right (by omega)
  let x := X.toNat
  let y := (-Y).toNat
  have cx : (x:ℤ)=X := Int.toNat_of_nonneg (by omega)
  have cy : (y:ℤ)= -Y := Int.toNat_of_nonneg (by omega)
  have prod : x*y=p*q := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [cx,cy,mul_neg,xy,neg_neg]
  have balance : x+2=r+y := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [cx,cy]
    dsimp only [X,Y]
    linarith only [halves.1,halves.2]
  have xs := (PrimeFactors.mem_semiprime_divisors hp hq).mp
    (Nat.mem_divisors.mpr ⟨⟨y,prod.symm⟩,mul_ne_zero hp.ne_zero hq.ne_zero⟩)
  have large : 3<p*q := by nlinarith [hp.two_le,hq.two_le]
  have spacing : p+2≤q := by obtain ⟨a,ha⟩ := po; obtain ⟨b,hb⟩ := qo; omega
  rcases xs with one|left|right|whole
  · simp [one] at prod; omega
  · rw [left] at prod
    have := Nat.mul_left_cancel hp.pos prod
    right; omega
  · rw [right,Nat.mul_comm p q] at prod
    have := Nat.mul_left_cancel hq.pos prod
    left; dsimp only [residual]; omega
  · rw [whole] at prod
    have yy : y=1 := Nat.mul_left_cancel (Nat.mul_pos hp.pos hq.pos) (prod.trans (Nat.mul_one _).symm)
    omega

def Witness (p q k : ℕ) : Prop := ∃ r t : ℕ, r+t=p*q+1 ∧ 0<t ∧
  BinarySplitSquare.Exposes (p*q+1) r t k ∧ ∃ w : ℤ, discriminant ((p:ℤ)*q) (-1) t=w^2

theorem witness_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p<q)
    (po : Odd p) (qo : Odd q) : Witness p q k ↔ gapCost p q≤k ∨ q=p+2 := by
  constructor
  · rintro ⟨r,t,sum,positive,schedule,square⟩
    rcases unique_residual hp hq ord po qo sum positive square with same|twin
    · left
      rw [BinarySplitSquare.exposes_iff sum,BinarySplitSquare.cost_eq_valuation sum,same] at schedule
      exact schedule
    · exact Or.inr twin.2
  · rintro (good|twin)
    · have sum := total hp.pos ord.le
      refine ⟨_,_,sum,Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.succ_pos _),
        (BinarySplitSquare.exposes_iff sum).mpr ?_,_,(complete hp.pos ord.le).2.2⟩
      rwa [BinarySplitSquare.cost_eq_valuation sum]
    · refine ⟨0,p*q+1,by omega,by omega,(BinarySplitSquare.exposes_iff (Nat.zero_add _)).mpr ?_,(p:ℤ)+q,?_⟩
      · rw [BinarySplitSquare.cost_eq_valuation (Nat.zero_add _),Nat.choose_zero_right,padicValNat.one]
        omega
      · rw [twin]; simp only [discriminant,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_mul]; ring

private abbrev M : ℕ := 2^1024
attribute [local irreducible] eligible MixedPrefixSample.ordered MixedPrefixSample.primes Finset.range

private def key (z : ℕ×ℕ) := (residual z.1 z.2%M,other z.1 z.2%M)
private noncomputable def ordinary (J : ℕ) (c : ℕ×ℕ) :=
  eligible.filter fun z=>key z=c ∧ ¬2^J∣z.1+z.2
private theorem spec {J : ℕ} {c z : ℕ×ℕ} (h : z∈ordinary J c) :
    z∈eligible ∧ key z=c ∧ ¬2^J∣z.1+z.2 := by rw [ordinary,mem_filter] at h; exact h
attribute [local irreducible] ordinary

private theorem equations {z : ℕ×ℕ} (hz : z∈eligible) :
    (z.2:ZMod M)*(-(z.1:ZMod M))=1-(key z).1-(key z).2 ∧
    (z.2:ZMod M)+(-(z.1:ZMod M))=(key z).1-2 := by
  obtain ⟨hp,_,ord,_,_,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) hz
  have add := total hp.pos ord.le
  have sub : residual z.1 z.2+z.1=z.2+2 := by dsimp only [residual]; omega
  have a := congrArg (fun x : ℕ=>(x:ZMod M)) add
  have b := congrArg (fun x : ℕ=>(x:ZMod M)) sub
  simp only [key,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at a b ⊢
  constructor
  · linear_combination a
  · linear_combination -b

/-- At fixed low split words the transformed factor pair (q,-p) has
fixed sum and product. The exceptional dyadic difference is p+q. -/
private theorem ordinary_size (J : ℕ) (small : J≤1024) (c : ℕ×ℕ) :
    (ordinary J c).card≤2^J := by
  rcases (ordinary J c).eq_empty_or_nonempty with nil|⟨z,hz⟩
  · simp [nil]
  have source := spec hz
  obtain ⟨hp,hq,ord,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) source.1
  let n := (M-1)*(z.1*z.2)
  let s : ZMod M := (z.2:ZMod M)+(-(z.1:ZMod M))
  have wrap : ((M-1:ℕ):ZMod M) = -1 := by
    rw [Nat.cast_sub (by decide : 1≤M), ZMod.natCast_self, Nat.cast_one,zero_sub]
  have actual : (z.2:ZMod M)*(-(z.1:ZMod M))=n := by dsimp only [n]; rw [Nat.cast_mul,wrap,Nat.cast_mul]; ring
  have large : 2<X := by decide +kernel
  have odd : Odd n := (by decide +kernel : Odd (M-1)).mul
    ((hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)))
  have factor : 2^J∣M := pow_dvd_pow 2 small
  have margin : ¬2^J∣((z.2:ZMod M)-(-(z.1:ZMod M))).val := by
    rw [sub_neg_eq_add,add_comm,←Nat.cast_add,ZMod.val_natCast,Nat.dvd_mod_iff factor]
    exact source.2.2
  have cap : weight n s≤2^J := DyadicPairSumWeight.weight_le_of_gap small odd actual margin
  let Fiber := {v : Pairs n M // sumOf v=s}
  have ez := equations source.1
  rw [source.2.1] at ez
  have tag (u : ↥(ordinary J c)) :
      (u.val.2:ZMod M)*(-(u.val.1:ZMod M))=n ∧ (u.val.2:ZMod M)+(-(u.val.1:ZMod M))=s := by
    have hu := spec (J:=J) (c:=c) (z:=u.val) u.property
    have coords := equations hu.1
    rw [hu.2.1] at coords
    exact ⟨coords.1.trans (ez.1.symm.trans actual),coords.2.trans ez.2.symm⟩
  let F (u : ↥(ordinary J c)) : Fiber := ⟨⟨((u.val.2:ZMod M),-(u.val.1:ZMod M)),(tag u).1⟩,(tag u).2⟩
  have inj : Function.Injective F := by
    intro u v same
    have equal := congrArg (fun x : Fiber=>x.val.val) same
    have left := congrArg (fun x : ZMod M×ZMod M=>(-x.2).val) equal
    have right := congrArg (fun x : ZMod M×ZMod M=>x.1.val) equal
    have hl (x : ↥(ordinary J c)) : x.val.1<M ∧ x.val.2<M := by
      have mem := spec (J:=J) (c:=c) (z:=x.val) x.property
      obtain ⟨_,_,lt,_,upper,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=x.val.1) (q:=x.val.2) mem.1
      exact ⟨lt.trans upper,upper⟩
    change (-(-(u.val.1:ZMod M))).val=(-(-(v.val.1:ZMod M))).val at left
    change (↑u.val.2 : ZMod M).val=(↑v.val.2 : ZMod M).val at right
    simp only [neg_neg,ZMod.val_natCast,Nat.mod_eq_of_lt (hl u).1,Nat.mod_eq_of_lt (hl v).1] at left
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hl u).2,Nat.mod_eq_of_lt (hl v).2] at right
    exact Subtype.ext (Prod.ext left right)
  have size := Nat.card_le_card_of_injective F inj
  rw [Nat.card_eq_finsetCard] at size
  exact size.trans cap

private noncomputable def exceptional (J : ℕ) :=
  (range M ×ˢ range (2^(1024-J))).image fun u : ℕ×ℕ => (u.1,M+2^J*u.2-u.1)

private theorem rare {J : ℕ} (depth : J≤1024) {z : ℕ×ℕ} (hz : z∈eligible)
    (divides : 2^J∣z.1+z.2) : z∈exceptional J := by
  obtain ⟨_,_,ord,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) hz
  have fmt : M=2*X := by decide +kernel
  have upper : z.2<M := by rwa [fmt]
  have base : M≤z.1+z.2 := by omega
  obtain ⟨t,eq⟩ := Nat.dvd_sub divides (show 2^J∣M from pow_dvd_pow 2 depth)
  have size : 2^J*t<2^J*2^(1024-J) := by
    rw [←pow_add,show J+(1024-J)=1024 by omega,←eq]
    change z.1+z.2-M<M
    omega
  exact mem_image.mpr ⟨(z.1,t),mem_product.mpr ⟨mem_range.mpr (ord.trans upper),
    mem_range.mpr (Nat.lt_of_mul_lt_mul_left size)⟩,Prod.ext rfl (by dsimp only; omega)⟩

private theorem rare_size (J : ℕ) (depth : J≤1024) : (exceptional J).card≤2^(2048-J) := by
  have size : (exceptional J).card≤M*2^(1024-J) := card_image_le.trans_eq (by rw [card_product,card_range,card_range])
  exact size.trans_eq (by change 2^1024*2^(1024-J)=_; rw [←pow_add]; congr 1; omega)

noncomputable def hits (k : ℕ) := eligible.filter fun z=>gapCost z.1 z.2≤k
attribute [local irreducible] PrimeFactors.BinarySplitSquarePopulation.codes hits exceptional

theorem count {A B k J : ℕ} (le : B≤A) (kw : k≤1024) (jp : J≤1024) (positive : 0<A^(1024-k)*B^k) :
    (hits k).card≤BinarySplitSquarePopulation.bound A B k J := by
  let menu := (PrimeFactors.BinarySplitSquarePopulation.codes 1024 k).biUnion (ordinary J)
  have incl : hits k⊆menu ∪ exceptional J := by
    intro z hz
    rw [hits,mem_filter] at hz
    by_cases close : 2^J∣z.1+z.2
    · exact mem_union_right _ (rare jp hz.1 close)
    · apply mem_union_left
      obtain ⟨hp,_,ord,_,_,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) hz.1
      have live := hz.2
      rw [gapCost,←total hp.pos ord.le] at live
      refine mem_biUnion.mpr ⟨key z,PrimeFactors.BinarySplitSquarePopulation.coded live,?_⟩
      rw [ordinary,mem_filter]
      exact ⟨hz.1,rfl,close⟩
  have cap := (card_biUnion_le_card_mul (PrimeFactors.BinarySplitSquarePopulation.codes 1024 k) (ordinary J) (n:=2^J) fun c _=>ordinary_size J jp c).trans
    (Nat.mul_le_mul_right _ (PrimeFactors.BinarySplitSquarePopulation.code_size A B 1024 k le kw positive))
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add cap (rare_size J jp)))

/-- Either unit sign, including the zero-residual twin orientation. -/
noncomputable def unionHits (k : ℕ) := BinarySplitSquarePopulation.hits k ∪
  eligible.filter (fun z=>Witness z.1 z.2 k)

theorem union_count {A B k J : ℕ} (le : B≤A) (kw : k≤1024) (jp : J≤1024) (positive : 0<A^(1024-k)*B^k) :
    (unionHits k).card≤2*BinarySplitSquarePopulation.bound A B k J+2^1024 := by
  let twins := (range M).image fun p=>(p,p+2)
  have incl : unionHits k⊆(BinarySplitSquarePopulation.hits k∪hits k) ∪ twins := by
    intro z hz
    rcases mem_union.mp hz with yes|yes
    · exact mem_union_left _ (mem_union_left _ yes)
    obtain ⟨mem,valid⟩ := mem_filter.mp yes
    obtain ⟨hp,hq,ord,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) mem
    have large : 2<X := by decide +kernel
    rcases (witness_iff hp hq ord (hp.odd_of_ne_two (by omega)) (hq.odd_of_ne_two (by omega))).mp valid with live|twin
    · exact mem_union_left _ (mem_union_right _ (by rw [hits,mem_filter]; exact ⟨mem,live⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨z.1,mem_range.mpr (ord.trans hi),Prod.ext rfl twin.symm⟩)
  have size : twins.card≤M := card_image_le.trans_eq (card_range _)
  have both := (card_union_le (BinarySplitSquarePopulation.hits k) (hits k)).trans
    (Nat.add_le_add (BinarySplitSquarePopulation.count le kw jp positive) (count le kw jp positive))
  rw [two_mul]
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add both size))

private theorem normalize {e k m : ℕ} (size : (unionHits k).card≤m) (small : 21000000*(2^e*m)≤2^2046) :
    2^e*(unionHits k).card<eligible.card := Nat.lt_of_mul_lt_mul_left
  ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt (small.trans_lt ChebyshevPrimeSample.eligible_count))

theorem zero : 2^184*(unionHits 0).card<eligible.card := by
  exact normalize (union_count (A:=1) (B:=0) (J:=212) (by decide) (by decide) (by decide) (by decide)) (by decide +kernel)

theorem sixteen : 2^148*(unionHits 16).card<eligible.card := by
  exact normalize (union_count (A:=10) (B:=1) (J:=176) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem sixty_four : 2^96*(unionHits 64).card<eligible.card := by
  exact normalize (union_count (A:=3) (B:=1) (J:=124) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem one_twenty_eight : 2^53*(unionHits 128).card<eligible.card := by
  exact normalize (union_count (A:=2) (B:=1) (J:=82) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem two_fifty_six : 2^4*(unionHits 256).card<eligible.card := by
  exact normalize (union_count (A:=3) (B:=2) (J:=32) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

end PrimeFactors.BinarySplitGap
