import PrimeFactors.BinarySplitScalePopulation
import Mathlib.Data.Int.Sqrt

/-! Exact normalized square readouts for either orientation at each divisor
of N+1. The factor-shape criterion describes precisely when the guarded
readout returns the actual pair, including strict subscales. -/
namespace PrimeFactors.BinarySplitSignedScales

open Finset
open scoped Classical

def quotient (n b : ℕ) : ℤ := (n+1 : ℤ)/b

noncomputable def offsets (n b : ℕ) : Finset ℤ :=
  {(-(quotient n b))%b, -(quotient n b%b)}

def disc (n b : ℕ) (x : ℤ) := x^2+4*((quotient n b+x)/b)

def read (n b : ℕ) (x : ℤ) : ℤ×ℤ :=
  let w := Int.sqrt (disc n b x)
  (((w+x)/2)*b+1, ((w-x)/2)*b-1)

/-- The plus-one output is recorded first in either orientation. -/
def Returns (P Q b : ℕ) := ∃ x∈offsets (P*Q) b,
  (Int.sqrt (disc (P*Q) b x))^2=disc (P*Q) b x ∧ read (P*Q) b x=((P:ℤ),(Q:ℤ))

def Aligned (P Q b : ℕ) := b∣P-1 ∧ b∣Q+1 ∧ |(P:ℤ)-Q-2|<(b:ℤ)^2

private theorem offsets_iff {n b : ℕ} (bp : 0<b) {x : ℤ} :
    x∈offsets n b ↔ |x|<(b:ℤ) ∧ (b:ℤ)∣quotient n b+x := by
  let g := quotient n b
  let m : ℤ := b
  have pos : 0<m := by dsimp only [m]; exact_mod_cast bp
  have law (z : ℤ) : m∣z-z%m := by
    refine ⟨z/m,?_⟩
    have := Int.emod_add_ediv z m; omega
  change x∈({(-g)%m,-(g%m)} : Finset ℤ) ↔ |x|<m ∧ m∣g+x
  simp only [mem_insert,mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · refine ⟨abs_lt.mpr ⟨by linarith [Int.emod_nonneg (-g) pos.ne'],Int.emod_lt_of_pos _ pos⟩,?_⟩
      have neg := Int.dvd_neg.mpr (law (-g)); convert neg using 1; ring
    · refine ⟨by rw [abs_neg,abs_of_nonneg (Int.emod_nonneg g pos.ne')]; exact Int.emod_lt_of_pos g pos,?_⟩
      simpa only [sub_eq_add_neg] using law g
  · rintro ⟨hx,div⟩
    obtain ⟨lo,hi⟩ := abs_lt.mp hx
    by_cases nonneg : 0≤x
    · left
      have congr : (-g) ≡ x [ZMOD m] := Int.modEq_iff_dvd.mpr (by convert div using 1; ring)
      exact (Int.emod_eq_of_lt nonneg hi).symm.trans congr.symm
    · right
      have congr : (-x) ≡ g [ZMOD m] := Int.modEq_iff_dvd.mpr (by convert div using 1; ring)
      have := (Int.emod_eq_of_lt (by omega : 0≤ -x) (by omega : -x<m)).symm.trans congr
      omega

/-- Sorting by prime value is unnecessary. Precisely one base-wide window
of coefficient differences is tried in each direction. -/
theorem returns_iff {P Q b : ℕ} (pp : 1<P) (_qp : 1<Q) (bp : 0<b) :
    Returns P Q b ↔ Aligned P Q b := by
  let m : ℤ := b
  have pos : 0<m := by dsimp only [m]; exact_mod_cast bp
  constructor
  · rintro ⟨x,mem,_,answer⟩
    obtain ⟨bound,_⟩ := (offsets_iff bp).mp mem
    let w := Int.sqrt (disc (P*Q) b x)
    let a := (w+x)/2
    let c := (w-x)/2
    have left : a*m+1=P := congrArg Prod.fst answer
    have right : c*m-1=Q := congrArg Prod.snd answer
    have same : a-c=x := by dsimp only [a,c]; omega
    have pd : m∣(P:ℤ)-1 := ⟨a,by rw [←left]; ring⟩
    have qd : m∣(Q:ℤ)+1 := ⟨c,by rw [←right]; ring⟩
    have gap : (P:ℤ)-Q-2=x*m := by rw [←left,←right,←same]; ring
    have pd' : b∣P-1 := by exact_mod_cast (show (b:ℤ)∣((P-1:ℕ):ℤ) by simpa [Nat.cast_sub pp.le] using pd)
    have qd' : b∣Q+1 := by dsimp only [m] at qd; exact_mod_cast qd
    refine ⟨pd',qd',?_⟩
    rw [gap,abs_mul,abs_of_pos pos,pow_two]
    exact mul_lt_mul_of_pos_right bound pos
  · rintro ⟨pd,qd,gap⟩
    obtain ⟨A,ae⟩ := pd
    obtain ⟨C,ce⟩ := qd
    let a : ℤ := A
    let c : ℤ := C
    let x := a-c
    have left : (P:ℤ)=a*m+1 := by
      have h : P= A*b+1 := by rw [Nat.mul_comm] at ae; omega
      dsimp only [a,m]; exact_mod_cast h
    have right : (Q:ℤ)+1=c*m := by rw [Nat.mul_comm] at ce; dsimp only [c,m]; exact_mod_cast ce
    have dif : (P:ℤ)-Q-2=x*m := by dsimp only [x]; linarith [left,right]
    rw [dif,abs_mul,abs_of_pos pos,pow_two] at gap
    have xb : |x|<m := lt_of_mul_lt_mul_right gap pos.le
    have prod : ((P*Q:ℕ):ℤ)+1=(a*c*m-x)*m := by
      push_cast; rw [left,show (Q:ℤ)=c*m-1 by omega]; dsimp only [x]; ring
    have g : quotient (P*Q) b=a*c*m-x := by
      unfold quotient; rw [prod,Int.mul_ediv_cancel _ pos.ne']
    have coef : (quotient (P*Q) b+x)/m=a*c := by rw [g,sub_add_cancel,Int.mul_ediv_cancel _ pos.ne']
    have square : disc (P*Q) b x=(a+c)^2 := by change x^2+4*((quotient (P*Q) b+x)/m)=_; rw [coef]; dsimp only [x]; ring
    have root : Int.sqrt (disc (P*Q) b x)=a+c := by
      rw [square,pow_two,Int.sqrt_eq,Int.natCast_natAbs,abs_of_nonneg]
      dsimp only [a,c]; positivity
    refine ⟨x,(offsets_iff bp).mpr ⟨xb,?_⟩,by rw [root,square],?_⟩
    · rw [g,sub_add_cancel]; exact dvd_mul_left m _
    · change (((Int.sqrt _+x)/2)*m+1,((Int.sqrt _-x)/2)*m-1)=(_,_)
      rw [root]; dsimp only [x]
      rw [show (a+c+(a-c))/2=a by omega,show (a+c-(a-c))/2=c by omega]
      exact Prod.ext left.symm (by omega)

/-- In each orientation every intermediate dyadic scale also succeeds. -/
theorem intermediate {P Q b u v : ℕ} (pp : 1<P) (qp : 1<Q) (bp : 0<b)
    (low : b≤u) (div : u∣v) (small : Returns P Q b) (large : Returns P Q v) (vp : 0<v) :
    Returns P Q u := by
  obtain ⟨_,_,gap⟩ := (returns_iff pp qp bp).mp small
  obtain ⟨pd,qd,_⟩ := (returns_iff pp qp vp).mp large
  exact (returns_iff pp qp (by omega)).mpr ⟨div.trans pd,div.trans qd,
    gap.trans_le (by exact_mod_cast Nat.pow_le_pow_left low 2)⟩

/-- Every passing scale divides N+1; if its square also divides N+1,
the only offset is zero and the two factors must be twins. -/
theorem bottom {P Q b : ℕ} (bp : 0<b) (early : b^2∣P*Q+1) (hit : Returns P Q b) :
    P=Q+2 := by
  obtain ⟨v,hv⟩ := early
  have eq : ((P*Q+1:ℕ):ℤ)=((v:ℤ)*b)*b := by exact_mod_cast (show P*Q+1=v*b*b by rw [hv]; ring)
  have nz : (b:ℤ)≠0 := by exact_mod_cast bp.ne'
  have qu : quotient (P*Q) b=v*b := by unfold quotient; push_cast at eq ⊢; rw [eq,Int.mul_ediv_cancel _ nz]
  obtain ⟨x,mem,_,answer⟩ := hit
  have zero : x=0 := by
    simpa [offsets,qu,Int.neg_mul] using mem
  rw [zero,read,add_zero,sub_zero] at answer
  have high := congrArg Prod.fst answer
  have low := congrArg Prod.snd answer
  simp only [Prod.fst,Prod.snd] at high low; omega

/-- Once a scale works, doubling it succeeds precisely when both factor
residues also lift. The gap bound only grows. -/
theorem doubled_iff {P Q b : ℕ} (pp : 1<P) (qp : 1<Q) (bp : 0<b) (hit : Returns P Q b) :
    Returns P Q (2*b) ↔ 2*b∣P-1 ∧ 2*b∣Q+1 := by
  rw [returns_iff pp qp (by omega)]
  have gap := ((returns_iff pp qp bp).mp hit).2.2
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · rintro ⟨pd,qd⟩
    exact ⟨pd,qd,gap.trans_le (by exact_mod_cast Nat.pow_le_pow_left (by omega : b≤2*b) 2)⟩

/-- A success that stops strictly below the public two-part has two odd
heads. Their even difference is the extra case missing at maximal scale. -/
theorem heads_at_stop {P Q b a c : ℕ} (pp : 1<P) (qp : 1<Q) (bp : 0<b)
    (even : 2∣b) (plus : P=a*b+1) (minus : Q+1=c*b) (next : 2*b∣P*Q+1)
    (hit : Returns P Q b) (stop : ¬Returns P Q (2*b)) : Odd a ∧ Odd c := by
  obtain ⟨j,product⟩ := next
  obtain ⟨t,be⟩ := even
  have eq : (a*c*b+c)*b=(2*j+a)*b := by
    calc
      (a*c*b+c)*b = (a*b+1)*(c*b) := by ring
      _ = P*(Q+1) := by rw [plus,minus]
      _ = (P*Q+1)+a*b := by rw [Nat.mul_add,Nat.mul_one,plus]; omega
      _ = _ := by rw [product]; ring
  have head := Nat.mul_right_cancel bp eq
  rw [be,show a*c*(2*t)=2*(a*c*t) by ring] at head
  have parity : a%2=c%2 := by omega
  by_cases az : a%2=0
  · have cz : c%2=0 := by omega
    obtain ⟨v,av⟩ := Nat.dvd_of_mod_eq_zero az
    obtain ⟨w,cw⟩ := Nat.dvd_of_mod_eq_zero cz
    apply False.elim (stop ((doubled_iff pp qp bp hit).mpr ?_))
    constructor
    · exact ⟨v,by rw [plus,av]; simp only [Nat.add_sub_cancel]; ring⟩
    · exact ⟨w,by rw [minus,cw]; ring⟩
  · exact ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega)⟩

private theorem scale_dvd {P Q b : ℕ} (pp : 1<P) (pd : b∣P-1) (qd : b∣Q+1) : b∣P*Q+1 := by
  have eq : P*Q+1=(P-1)*Q+(Q+1) := by
    rw [Nat.sub_mul,Nat.one_mul]; have := Nat.le_mul_of_pos_left Q (by omega : 0<P); omega
  rw [eq]; exact dvd_add (dvd_mul_of_dvd_left pd Q) qd

theorem exponent_window {P Q k : ℕ} (pp : 1<P) (qp : 1<Q) (width : P<2^1024)
    (other : P≠Q+2) (hit : Returns P Q (2^k)) :
    padicValNat 2 (P*Q+1)/2<k ∧ k≤min (padicValNat 2 (P*Q+1)) 1023 := by
  obtain ⟨pd,qd,_⟩ := (returns_iff pp qp (by positivity)).mp hit
  have valid := (padicValNat_dvd_iff_le (p:=2) (Nat.succ_ne_zero (P*Q))).mp (scale_dvd pp pd qd)
  have size := Nat.le_of_dvd (by omega : 0<P-1) pd
  have cut : k<1024 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (size.trans_lt (by omega))
  refine ⟨?_,le_min valid (by omega)⟩
  by_contra! early
  apply other (bottom (by positivity) ?_ hit)
  rw [←pow_mul]
  apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero (P*Q))).mpr
  change k*2≤padicValNat 2 (P*Q+1)
  omega

theorem exponent_count (K : ℕ) :
    (Ioc (K/2) (min K 1023)).card≤512 := by rw [Nat.card_Ioc]; omega

/-- The gap square and the normalized square reuse the same integer. -/
theorem gap_identity {n b : ℕ} (bn : b∣n+1) (bp : 0<b) {x : ℤ}
    (mem : x∈offsets n b) :
    (b:ℤ)^2*disc n b x=4*n+(x*b+2)^2 := by
  have div := ((offsets_iff bp).mp mem).2
  have remove := Int.mul_ediv_cancel_of_dvd div
  have bn' : (b:ℤ)∣(n:ℤ)+1 := by exact_mod_cast bn
  have original := Int.mul_ediv_cancel_of_dvd bn'
  change (b:ℤ)*quotient n b=(n:ℤ)+1 at original
  unfold disc
  have scaled := congrArg (fun z : ℤ => z*b) remove
  dsimp only at scaled
  nlinarith only [scaled,original]

/-- At scale 128 the positive offset recovers both factors, even though
neither signed maximal-scale candidate does. This product is a synthetic
28-bit control. -/
theorem control : Returns 16001 8831 128 ∧
    ¬Returns 16001 8831 1024 ∧ ¬Returns 8831 16001 1024 := by
  rw [returns_iff (by decide) (by decide) (by decide),
      returns_iff (by decide) (by decide) (by decide),
      returns_iff (by decide) (by decide) (by decide)]
  unfold Aligned
  decide

open MixedPrefixSample
set_option exponentiation.threshold 4096
set_option maxRecDepth 3000
attribute [local irreducible] eligible sample ordered primes

private def anchor (k : ℕ) := if k≤510 then 5*2^(1021-k) else 2^(1023-k)
private def width (k : ℕ) := if k≤510 then 3*2^(1021-k) else 2^(1023-k)
private def tail (k : ℕ) := 2^(1023-k)
private def height (k : ℕ) := min (2*2^k) (tail k)
private def order (p q : ℕ) := (min p q,max p q)

private noncomputable def cell (k : ℕ) :=
  (range (width k) ×ˢ range (height k)).image fun z =>
    let a := anchor k+z.1
    let c := if 2*2^k≤tail k then a+2^k-1-z.2 else tail k+1+z.2
    order (a*2^k+1) (c*2^k-1)

private noncomputable def allCells := (range 1024).biUnion cell
attribute [local irreducible] allCells cell

private theorem covers {P Q k : ℕ} (kp : 0<k) (pl : X≤P) (ql : X≤Q)
    (pu : P<2*X) (qu : Q<2*X) (size : 2*X^2≤P*Q) (hit : Returns P Q (2^k)) :
    order P Q∈allCells := by
  let b := 2^k
  have bp : 0<b := by dsimp [b]; positivity
  have two : 2≤b := Nat.one_lt_pow kp.ne' (by decide)
  have xp : 1<X := by decide
  obtain ⟨⟨a,ae⟩,⟨c,ce⟩,gap⟩ := (returns_iff (xp.trans_le pl) (xp.trans_le ql) bp).mp hit
  change P-1=b*a at ae
  change Q+1=b*c at ce
  rw [Nat.mul_comm] at ae ce
  have pa : P=a*b+1 := by omega
  have ca : Q=c*b-1 := by omega
  have apos : 0<a := by
    apply Nat.pos_of_ne_zero
    intro az
    rw [az,Nat.zero_mul] at pa; omega
  have klt : k<1024 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (show b<2*X from (Nat.le_mul_of_pos_left b apos).trans_lt (by omega))
  have cut : tail k*b=X := by
    change 2^(1023-k)*2^k=2^1023
    rw [←pow_add,show 1023-k+k=1023 by omega]
  have pai : (P:ℤ)=a*(b:ℤ)+1 := by exact_mod_cast pa
  have qci : (Q:ℤ)+1=c*(b:ℤ) := by exact_mod_cast ce
  have bi : 0<(b:ℤ) := by exact_mod_cast bp
  have offset : |(a:ℤ)-c|<(b:ℤ) := by
    have eq : (P:ℤ)-Q-2=((a:ℤ)-c)*b := by rw [pai]; nlinarith only [qci]
    change |(P:ℤ)-Q-2|<(b:ℤ)^2 at gap
    rw [eq,abs_mul,abs_of_pos bi,pow_two] at gap
    exact lt_of_mul_lt_mul_right gap bi.le
  have span : (anchor k+width k)*b=2*X ∧ anchor k*b≤P := by
    by_cases small : k≤510
    · have h : 2^(1021-k)*b=2^1021 := by
        change 2^(1021-k)*2^k=2^1021
        rw [←pow_add,show 1021-k+k=1021 by omega]
      have bs : b≤2^510 := Nat.pow_le_pow_right (by decide) small
      have g : Q≤P+2^1020+2 := by
        change |(P:ℤ)-Q-2|<(b:ℤ)^2 at gap
        have lim : (b:ℤ)^2≤2^1020 := by exact_mod_cast (show b^2≤(2^510)^2 from Nat.pow_le_pow_left bs 2)
        have less := (abs_lt.mp gap).1
        omega
      have lower : 5*2^1021≤P := by
        apply Nat.le_of_not_gt
        intro less
        have qbound : Q≤3*2^1022 := g.trans (by omega)
        have over := Nat.mul_le_mul less.le qbound
        change 2*(2^1023)^2≤P*Q at size
        omega
      simp only [anchor,width,if_pos small,Nat.add_mul,Nat.mul_assoc,h]
      exact ⟨by decide,lower⟩
    · change _ ∧ _; simp only [anchor,width,if_neg small,Nat.add_mul]
      change tail k*b+tail k*b=2*X ∧ tail k*b≤P
      rw [cut]; exact ⟨by omega,pl⟩
  have start : anchor k≤a := by
    apply Nat.le_of_not_gt
    intro less
    have comp := Nat.mul_le_mul_right b (show a+1≤anchor k from less)
    rw [Nat.add_mul,one_mul] at comp; omega
  have stop : a<anchor k+width k := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    omega
  have low : tail k<c := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    omega
  have high : c≤2*tail k := by
    apply Nat.le_of_mul_le_mul_right (c:=b) _ bp
    rw [Nat.mul_assoc,cut]; omega
  rw [allCells,mem_biUnion]
  refine ⟨k,mem_range.mpr klt,?_⟩
  rw [cell]
  have make (j : ℕ) (bound : j<height k)
      (code : (if 2*b≤tail k then a+b-1-j else tail k+1+j)=c) : order P Q ∈
      (range (width k) ×ˢ range (height k)).image (fun z =>
        let a := anchor k+z.1
        let c := if 2*b≤tail k then a+b-1-z.2 else tail k+1+z.2
        order (a*b+1) (c*b-1)) := by
    refine mem_image.mpr ⟨(a-anchor k,j),mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr bound⟩,?_⟩
    dsimp only
    rw [show anchor k+(a-anchor k)=a by omega,code,←pa,←ca]
  by_cases short : 2*b≤tail k
  · obtain ⟨small,large⟩ := abs_lt.mp offset
    apply make (a+b-1-c)
    · change a+b-1-c<min (2*b) (tail k); rw [min_eq_left short]; omega
    · rw [if_pos short]; omega
  · apply make (c-(tail k+1))
    · change _<min (2*b) (tail k); rw [min_eq_right (by omega)]; omega
    · rw [if_neg short]; omega

noncomputable def hits := eligible.filter fun z =>
  ∃ k : ℕ, 0<k ∧ (Returns z.1 z.2 (2^k) ∨ Returns z.2 z.1 (2^k))

/-- The denominator covers every ordered eligible prime pair, including
pairs outside the single-scale family. Both orientations are tried. -/
theorem fraction : 2^989*hits.card<eligible.card := by
  have sub : hits⊆allCells := by
    rintro ⟨p,q⟩ hz
    rw [hits,mem_filter] at hz
    obtain ⟨member,k,kp,hits⟩ := hz
    obtain ⟨_,_,ord,xp,qu,size⟩ := PrimeGridWindowPopulation.pair_spec member
    rcases hits with positive|negative
    · simpa only [order,min_eq_left ord.le,max_eq_right ord.le] using
        covers kp xp (xp.trans ord.le) (ord.trans qu) qu size positive
    · rw [Nat.mul_comm p q] at size
      simpa only [order,min_eq_right ord.le,max_eq_left ord.le] using
        covers kp (xp.trans ord.le) xp qu (ord.trans qu) size negative
  let capacity := ∑ k∈range 1024,width k*height k
  have bound : hits.card≤capacity := by
    apply (card_le_card sub).trans
    rw [allCells]
    apply card_biUnion_le.trans
    apply sum_le_sum; intro k _
    rw [cell]; apply card_image_le.trans; simp
  have limit : 21000000*(2^989*capacity)≤2^2046 := by decide +kernel
  exact Nat.lt_of_mul_lt_mul_left
    (((Nat.mul_le_mul_left 21000000 (Nat.mul_le_mul_left (2^989) bound)).trans limit).trans_lt
      ChebyshevPrimeSample.eligible_count)

end PrimeFactors.BinarySplitSignedScales
