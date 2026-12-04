import PrimeFactors.BinarySplitSquare
import PrimeFactors.DyadicPairSumWeight
import PrimeFactors.ChebyshevPrimeSample
import PrimeFactors.PrimeGridWindowPopulation

/-! # Population with a small true split budget

For the factor-derived summands r=p+q−2 and t=(p−1)(q−1), price the
actual carries from the 1,024 lowest columns. A sum/product fiber is
bounded separately when the two primes agree modulo a high power of two. -/
namespace PrimeFactors.BinarySplitSquarePopulation
open Finset MixedPrefixSample PrimeSquareSumWeights
open scoped Classical
set_option exponentiation.threshold 16384
set_option maxRecDepth 8192

private structure Row where
  r : ℕ
  t : ℕ
  carry : Bool
  clear : ℕ
  used : ℕ

private noncomputable def appendBit (w : ℕ) (s : Row) (a b : Bool) : Row :=
  let c := (a && b) || (s.carry && (a || b))
  ⟨s.r+2^w*a.toNat,s.t+2^w*b.toNat,c,s.clear+(!c).toNat,s.used+c.toNat⟩

private noncomputable def children (w : ℕ) (s : Row) := [appendBit w s false false,appendBit w s false true,
  appendBit w s true false,appendBit w s true true]

private noncomputable def rows : ℕ → List Row
  | 0 => [⟨0,0,false,0,0⟩]
  | w+1 => (rows w).flatMap (children w)

private noncomputable def hasCarry (r t i : ℕ) := decide (2^i≤r%2^i+t%2^i)
private noncomputable def columns (r t w : ℕ) := (Icc 1 w).filter (fun i=>hasCarry r t i=true)

private theorem next_columns (r t w : ℕ) :
    (columns r t (w+1)).card=(columns r t w).card+(hasCarry r t (w+1)).toNat := by
  have split : Icc 1 (w+1)=insert (w+1) (Icc 1 w) := by ext i; simp only [mem_Icc,mem_insert]; omega
  by_cases live : hasCarry r t (w+1)=true
  · simp [columns,split,filter_insert,live]
  · have quiet : hasCarry r t (w+1)=false := by simpa using live
    simp [columns,split,filter_insert,quiet]

private noncomputable def bit (n i : ℕ) := decide (n/2^i%2=1)
private theorem mod_step (n i : ℕ) :
    n%2^(i+1)=n%2^i+2^i*(bit n i).toNat := by
  rw [pow_succ,Nat.mod_mul]
  have low := Nat.mod_lt (n/2^i) (by decide : 0<2)
  by_cases live : n/2^i%2=1
  · simp [bit,live]
  · simp [bit,live,show n/2^i%2=0 by omega]

private theorem emits (r t w : ℕ) :
    (⟨r%2^w,t%2^w,hasCarry r t w,w-(columns r t w).card,(columns r t w).card⟩ : Row)∈rows w := by
  induction w with
  | zero => simp [rows,columns,hasCarry,Nat.mod_one]
  | succ w ih =>
    let s : Row := ⟨r%2^w,t%2^w,hasCarry r t w,w-(columns r t w).card,(columns r t w).card⟩
    have old : s∈rows w := ih
    have add : appendBit w s (bit r w) (bit t w)∈children w s := by
      cases bit r w <;> cases bit t w <;> simp [children]
    have new := List.mem_flatMap.mpr ⟨s,old,add⟩
    have c0 := Nat.mod_lt r (by positivity : 0<2^w)
    have c1 := Nat.mod_lt t (by positivity : 0<2^w)
    have cost : (columns r t w).card≤w := (card_le_card (filter_subset ..)).trans_eq (by simp [Nat.card_Icc])
    have update : hasCarry r t (w+1)=((bit r w && bit t w) || (hasCarry r t w && (bit r w || bit t w))) := by
      unfold hasCarry
      rw [mod_step r w,mod_step t w,pow_succ]
      cases bit r w <;> cases bit t w <;> simp <;> omega
    change _∈(rows w).flatMap (children w)
    convert new using 1
    rw [mod_step r w,mod_step t w,next_columns,update]
    dsimp only [s,appendBit]
    cases bit r w <;> cases bit t w <;> cases hasCarry r t w <;> simp <;> omega

private theorem cost_low (r t w : ℕ) : (columns r t w).card≤padicValNat 2 ((r+t).choose r) := by
  let L := max w (Nat.log 2 (r+t))+1
  rw [padicValNat_choose (p:=2) (by omega : r≤r+t) (show Nat.log 2 (r+t)<L by dsimp [L]; omega)]
  apply card_le_card
  intro i hi
  obtain ⟨lo,live⟩ := mem_filter.mp hi
  have bounds := mem_Icc.mp lo
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨bounds.1,by dsimp [L]; omega⟩,by
    simpa only [Nat.add_sub_cancel_left] using (of_decide_eq_true live : 2^i≤r%2^i+t%2^i)⟩

/-- Bivariate weights by last carry. A clear column contributes A and
a carry column contributes B. The initial carry is zero. -/
def moment (A B : ℕ) : ℕ→ℕ×ℕ
  | 0 => (1,0)
  | w+1 => let z := moment A B w
           (A*(3*z.1+z.2),B*(z.1+3*z.2))

private noncomputable def mass (A B : ℕ) (s : Row) := A^s.clear*B^s.used
private noncomputable def tally (A B : ℕ) (l : List Row) (c : Bool) :=
  (l.map (fun s=>if s.carry=c then mass A B s else 0)).sum

private theorem advance (A B w : ℕ) (l : List Row) (c : Bool) :
    tally A B (l.flatMap (children w)) c = if c then
      B*(tally A B l false+3*tally A B l true) else A*(3*tally A B l false+tally A B l true) := by
  induction l with
  | nil => cases c <;> simp [tally]
  | cons s l ih =>
    simp only [List.flatMap_cons,tally,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases c <;> cases h : s.carry <;>
      simp [children,appendBit,mass,h,pow_succ] <;> ring

private theorem tally_moment (A B w : ℕ) :
    (tally A B (rows w) false,tally A B (rows w) true)=moment A B w := by
  induction w with
  | zero => simp [tally,mass,rows,moment]
  | succ w ih =>
    rw [rows,advance,advance,moment,←ih]; rfl

private noncomputable def allowed (w k : ℕ) (s : Row) := decide (s.used≤k ∧ s.clear+s.used=w)
private noncomputable def price (A B w k : ℕ) := A^(w-k)*B^k

private theorem payment {A B w k : ℕ} (le : B≤A) (kw : k≤w) {s : Row} (mem : allowed w k s=true) :
    price A B w k≤mass A B s := by
  obtain ⟨sk,eq⟩ := (of_decide_eq_true mem : s.used≤k ∧ s.clear+s.used=w)
  let d := k-s.used
  have kd : k=s.used+d := by dsimp [d]; omega
  have cd : s.clear=(w-k)+d := by dsimp [d]; omega
  unfold price mass
  calc
    _ = A^(w-k)*B^s.used*B^d := by
      rw [show B^k=B^s.used*B^d by rw [←pow_add,←kd]]; ring
    _ ≤ A^(w-k)*B^s.used*A^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = _ := by rw [cd,pow_add]; ring

private theorem measure (A B w k : ℕ) (le : B≤A) (kw : k≤w) (l : List Row) :
    price A B w k*(l.filter (allowed w k)).length≤tally A B l false+tally A B l true := by
  induction l with
  | nil => simp [tally]
  | cons s l ih =>
    cases h : allowed w k s <;> cases c : s.carry <;>
      simp only [List.filter_cons,h,tally,List.map_cons,List.sum_cons,c,Bool.false_eq_true,
        Bool.true_eq_false,ite_false,ite_true,List.length_cons,Nat.mul_succ,zero_add] at ih ⊢
      <;> first | omega | have paid := payment le kw h; omega

private noncomputable def codes (w k : ℕ) := ((rows w).filter (allowed w k)).toFinset.image (fun s=>(s.r,s.t))

private theorem code_size (A B w k : ℕ) (le : B≤A) (kw : k≤w) (pos : 0<price A B w k) :
    (codes w k).card≤((moment A B w).1+(moment A B w).2)/price A B w k := by
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_comm,←tally_moment]
  exact (Nat.mul_le_mul_left _ (card_image_le.trans (List.toFinset_card_le _))).trans (measure A B w k le kw _)

private theorem coded {r t w k : ℕ} (budget : padicValNat 2 ((r+t).choose r)≤k) :
    (r%2^w,t%2^w)∈codes w k := by
  have len := (cost_low r t w).trans budget
  have cap : (columns r t w).card≤w := (card_le_card (filter_subset ..)).trans_eq (by simp [Nat.card_Icc])
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨emits r t w,
    decide_eq_true (show (columns r t w).card≤k ∧ w-(columns r t w).card+(columns r t w).card=w by omega)⟩),rfl⟩

private abbrev M : ℕ := 2^1024
def residual (p q : ℕ) := (p-1)+(q-1)
def other (p q : ℕ) := (p-1)*(q-1)

attribute [local irreducible] eligible MixedPrefixSample.ordered MixedPrefixSample.primes Finset.range

/-- The prime-pair population for the actual minimum split count in the
reserved-unit construction. The binomial argument is r+t=N−1. -/
noncomputable def hits (k : ℕ) := eligible.filter (fun z=>
  let r := residual z.1 z.2
  let t := other z.1 z.2
  padicValNat 2 ((r+t).choose r)≤k)

private noncomputable def key (z : ℕ×ℕ) := (residual z.1 z.2%M,other z.1 z.2%M)



private theorem facts {z : ℕ×ℕ} (hz : z∈eligible) :
    z.1<z.2 ∧ z.2<M ∧ 0<z.1 ∧ Odd (z.1*z.2) := by
  obtain ⟨pp,qp,lt,lo,hi,_⟩ := PrimeGridWindowPopulation.pair_spec (p:=z.1) (q:=z.2) hz
  have large : 2<X := by decide +kernel
  exact ⟨lt,hi,pp.pos,(pp.odd_of_ne_two (by omega)).mul (qp.odd_of_ne_two (by omega))⟩

/-- The measured event is exactly the existence of an allowed splitting
schedule exposing both true summands, including redundant group words. -/
theorem mem_iff_exposes {z : ℕ×ℕ} (hz : z∈eligible) (k : ℕ) :
    z∈hits k ↔ BinarySplitSquare.Exposes (z.1*z.2-1) (residual z.1 z.2) (other z.1 z.2) k := by
  obtain ⟨lt,_,p0,_⟩ := facts hz
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero p0.ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (p0.trans lt).ne'
  have sum : residual z.1 z.2+other z.1 z.2=z.1*z.2-1 := by
    rw [residual,other,ha,hb,Nat.succ_sub_one,Nat.succ_sub_one]
    change a+b+a*b=(a+1)*(b+1)-1
    rw [show (a+1)*(b+1)=(a+b+a*b)+1 by ring,Nat.add_sub_cancel]
  rw [hits,mem_filter,and_iff_right hz,BinarySplitSquare.exposes_iff sum,BinarySplitSquare.cost_eq_valuation sum]
  change padicValNat 2 ((residual z.1 z.2+other z.1 z.2).choose _ )≤k ↔ _
  rw [sum]

private theorem equations (z : ℕ×ℕ) (hp : 0<z.1) (hq : 0<z.2) :
    (z.2:ZMod M)*z.1 = (key z).1+(key z).2+1 ∧
    (z.2:ZMod M)+z.1 = (key z).1+2 := by
  obtain ⟨p,hp⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  simp only [key,residual,other,hp,hq,Nat.succ_sub_one,ZMod.natCast_mod,Nat.cast_succ,Nat.cast_add,Nat.cast_mul]
  constructor <;> ring

private noncomputable def ordinary (J : ℕ) (c : ℕ×ℕ) :=
  eligible.filter (fun z=>key z=c ∧ ¬2^J∣z.2-z.1)

private theorem spec {J : ℕ} {c z : ℕ×ℕ} (h : z∈ordinary J c) :
    z∈eligible ∧ key z=c ∧ ¬2^J∣z.2-z.1 := by rw [ordinary,mem_filter] at h; exact h

attribute [local irreducible] ordinary

private theorem ordinary_size (J : ℕ) (small : J≤1024) (c : ℕ×ℕ) :
    (ordinary J c).card≤2^J := by
  rcases (ordinary J c).eq_empty_or_nonempty with nil|⟨z,hz⟩
  · simp [nil]
  rw [ordinary,mem_filter] at hz
  obtain ⟨lt,hi,lo,odd⟩ := facts hz.1
  let n := z.1*z.2
  let s : ZMod M := (z.2:ZMod M)+z.1
  have actual : (z.2:ZMod M)*z.1=n := by dsimp [n]; push_cast; ring
  have margin : ¬2^J∣((z.2:ZMod M)-z.1).val := by
    rw [←Nat.cast_sub lt.le,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact hz.2.2
  have cap : weight n s≤2^J := DyadicPairSumWeight.weight_le_of_gap small odd actual margin
  let Fiber := {v : Pairs n M // sumOf v=s}
  have ez := equations z lo (lo.trans lt)
  rw [hz.2.1] at ez
  have tag (u : ↥(ordinary J c)) : (u.val.2:ZMod M)*u.val.1=n ∧ (u.val.2:ZMod M)+u.val.1=s := by
    have hu := spec (J:=J) (c:=c) (z:=u.val) u.property
    obtain ⟨ul,_,up,_⟩ := facts hu.1
    have coords := equations u.val up (up.trans ul)
    rw [hu.2.1] at coords
    exact ⟨coords.1.trans (ez.1.symm.trans actual),coords.2.trans ez.2.symm⟩
  let F (u : ↥(ordinary J c)) : Fiber := ⟨⟨((u.val.2:ZMod M),(u.val.1:ZMod M)),(tag u).1⟩,(tag u).2⟩
  have inj : Function.Injective F := by
    intro u v same
    have equal := congrArg (fun x : Fiber=>x.val.val) same
    have left := congrArg (fun x : ZMod M×ZMod M=>x.2.val) equal
    have right := congrArg (fun x : ZMod M×ZMod M=>x.1.val) equal
    have hl (x : ↥(ordinary J c)) : x.val.1<M ∧ x.val.2<M := by
      have mem := spec (J:=J) (c:=c) (z:=x.val) x.property
      obtain ⟨lt,hi,_,_⟩ := facts mem.1
      exact ⟨lt.trans hi,hi⟩
    change (↑u.val.1 : ZMod M).val=(↑v.val.1 : ZMod M).val at left
    change (↑u.val.2 : ZMod M).val=(↑v.val.2 : ZMod M).val at right
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hl u).1,Nat.mod_eq_of_lt (hl v).1] at left
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (hl u).2,Nat.mod_eq_of_lt (hl v).2] at right
    exact Subtype.ext (Prod.ext left right)
  have size := Nat.card_le_card_of_injective F inj
  rw [Nat.card_eq_finsetCard] at size
  exact size.trans cap

private noncomputable def exceptional (J : ℕ) :=
  (range M ×ˢ range (2^(1024-J))).image fun u : ℕ×ℕ => (u.1,u.1+2^J*u.2)

private theorem rare {J : ℕ} (depth : J≤1024) {z : ℕ×ℕ} (hz : z∈eligible)
    (divides : 2^J∣z.2-z.1) : z∈exceptional J := by
  obtain ⟨lt,hi,_,_⟩ := facts hz
  obtain ⟨t,eq⟩ := divides
  have size : 2^J*t<2^J*2^(1024-J) := by
    rw [←pow_add,show J+(1024-J)=1024 by omega,←eq]
    exact (Nat.sub_le z.2 z.1).trans_lt hi
  exact mem_image.mpr ⟨(z.1,t),mem_product.mpr ⟨mem_range.mpr (lt.trans hi),
    mem_range.mpr (Nat.lt_of_mul_lt_mul_left size)⟩,Prod.ext rfl (by dsimp only; omega)⟩

private theorem rare_size (J : ℕ) (depth : J≤1024) : (exceptional J).card≤2^(2048-J) := by
  have size : (exceptional J).card≤M*2^(1024-J) := card_image_le.trans_eq (by rw [card_product,card_range,card_range])
  exact size.trans_eq (by change 2^1024*2^(1024-J)=_; rw [←pow_add]; congr 1; omega)

/-- An explicit finite bound, with tunable integer weights for clear and
carry columns and a cutoff for near-equal prime residues. -/
noncomputable def bound (A B k J : ℕ) :=
  (((moment A B 1024).1+(moment A B 1024).2)/price A B 1024 k)*2^J + 2^(2048-J)

attribute [local irreducible] codes hits exceptional

theorem count {A B k J : ℕ} (le : B≤A) (kw : k≤1024) (jp : J≤1024) (positive : 0<A^(1024-k)*B^k) :
    (hits k).card≤bound A B k J := by
  let menu := (codes 1024 k).biUnion (ordinary J)
  have incl : hits k⊆menu ∪ exceptional J := by
    intro z hz
    rw [hits,mem_filter] at hz
    by_cases close : 2^J∣z.2-z.1
    · exact mem_union_right _ (rare jp hz.1 close)
    · apply mem_union_left
      refine mem_biUnion.mpr ⟨key z,coded hz.2,?_⟩
      rw [ordinary,mem_filter]
      exact ⟨hz.1,rfl,close⟩
  have cap := (card_biUnion_le_card_mul (codes 1024 k) (ordinary J) (n:=2^J) fun c _=>ordinary_size J jp c).trans
    (Nat.mul_le_mul_right _ (code_size A B 1024 k le kw positive))
  exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add cap (rare_size J jp)))

private theorem normalize {e k m : ℕ} (size : (hits k).card≤m) (small : 21000000*(2^e*m)≤2^2046) :
    2^e*(hits k).card<eligible.card := Nat.lt_of_mul_lt_mul_left
  ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)).trans_lt (small.trans_lt ChebyshevPrimeSample.eligible_count))

theorem zero : 2^185*(hits 0).card<eligible.card := by
  exact normalize (count (A:=1) (B:=0) (J:=212) (by decide) (by decide) (by decide) (by decide)) (by decide +kernel)

theorem sixteen : 2^149*(hits 16).card<eligible.card := by
  exact normalize (count (A:=10) (B:=1) (J:=176) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem sixty_four : 2^97*(hits 64).card<eligible.card := by
  exact normalize (count (A:=3) (B:=1) (J:=124) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem one_twenty_eight : 2^54*(hits 128).card<eligible.card := by
  exact normalize (count (A:=2) (B:=1) (J:=82) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

theorem two_fifty_six : 2^5*(hits 256).card<eligible.card := by
  exact normalize (count (A:=3) (B:=2) (J:=32) (by decide) (by decide) (by decide) (by decide +kernel)) (by decide +kernel)

end PrimeFactors.BinarySplitSquarePopulation
