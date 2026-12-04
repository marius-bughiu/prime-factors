import PrimeFactors.BinarySplitRankBlock
import Mathlib.Data.Nat.Choose.Lucas

/-! Scale-separated factors A*B+1 and C*B−1. For A≥C and a sufficiently
large binary scale B, the true residual and its successor block have exact
split prices depending only on A,C. -/
namespace PrimeFactors.BinarySplitDeficitFamily
open Finset BinarySplitRankBlock BinarySplitSquare

private def pop (n : ℕ) := n.bitIndices.length
private theorem even_pop (x : ℕ) : pop (2*x)=pop x := by simp [pop]
private theorem odd_pop (x : ℕ) : pop (2*x+1)=pop x+1 := by simp [pop]
private theorem as_pop (n r t : ℕ) : cost n r t=pop r+pop t-pop n := by
  have eq (a : ℕ) : (BinaryCarryLocalization.bits a).card=pop a :=
    List.toFinset_card_of_nodup Nat.bitIndices_sorted.nodup
  simp only [cost,eq]

private theorem append_pop {k j : ℕ} (a : ℕ) (fits : j<2^k) :
    pop (2^k*a+j)=pop a+pop j := by
  induction k generalizing j with
  | zero =>
    have zero : j=0 := by simpa using fits
    simp [zero,pop]
  | succ k ih =>
    have fj : j/2<2^k := by rw [pow_succ] at fits; omega
    have parts : 2^(k+1)*a+j=2*(2^k*a+j/2)+j%2 := by rw [pow_succ]; ring_nf; omega
    rcases (show j%2=0 ∨ j%2=1 by omega) with even|odd
    · have eq : j=2*(j/2) := by omega
      rw [parts,even,Nat.add_zero,even_pop,ih fj,show pop j=pop (j/2) by nth_rw 1 [eq]; exact even_pop _]
    · have eq : j=2*(j/2)+1 := by omega
      rw [parts,odd,odd_pop,ih fj,show pop j=pop (j/2)+1 by nth_rw 1 [eq]; exact odd_pop _]
      omega

private theorem complement_pop {k x : ℕ} (fits : x<2^k) : pop (2^k-1-x)+pop x=k := by
  induction k generalizing x with
  | zero =>
    have zero : x=0 := by simpa using fits
    simp [zero,pop]
  | succ k ih =>
    have half : x/2<2^k := by rw [pow_succ] at fits; omega
    have eq := ih half
    rw [pow_succ] at fits ⊢
    rcases (show x%2=0 ∨ x%2=1 by omega) with even|odd
    · rw [show 2^k*2-1-x=2*(2^k-1-x/2)+1 by omega,odd_pop,
        show pop x=pop (x/2) by nth_rw 1 [show x=2*(x/2) by omega]; exact even_pop _]; omega
    · rw [show 2^k*2-1-x=2*(2^k-1-x/2) by omega,even_pop,
        show pop x=pop (x/2)+1 by nth_rw 1 [show x=2*(x/2)+1 by omega]; exact odd_pop _]; omega

/-- Reflect the low word about its all-ones value. This gives the entire
carry count, including carries inside the normalized coefficient. -/
theorem reflect {k d v : ℕ} (a : ℕ) (fits : v+d<2^k) :
    price (2^k*a+(2^k-1-d)) v=padicValNat 2 ((v+d).choose d) := by
  rw [←BinarySplitSquare.cost_eq_valuation (n:=v+d) (r:=d) (t:=v) (by omega),price,as_pop,as_pop]
  have reflection := complement_pop fits
  have low : 2^k-1-d<2^k := by omega
  have low' : 2^k-1-(v+d)<2^k := by omega
  rw [show 2^k*a+(2^k-1-d)-v=2^k*a+(2^k-1-(v+d)) by omega,
    append_pop a low',append_pop a low]
  have eq := complement_pop (show d<2^k by omega)
  omega

/-- A Lucas digit comparison against the complement of an arbitrary
word. The omitted bit mask is explicit in the right-hand side. -/
theorem choose_complement {k d x : ℕ} (dx : d<2^k) (xx : x<2^k) :
    ((2^k-1-x).choose d)%2=1 ↔ d &&& x=0 := by
  induction k generalizing d x with
  | zero =>
    have dz : d=0 := by simpa using dx
    have xz : x=0 := by simpa using xx
    simp [dz,xz]
  | succ k ih =>
    rw [pow_succ] at dx xx ⊢
    let n := 2^k*2-1-x
    have step := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=n) (k:=d)
    have nd : n/2=2^k-1-x/2 := by dsimp [n]; omega
    have nm : n%2=1-x%2 := by dsimp [n]; omega
    change n.choose d%2=1 ↔ _
    change n.choose d%2=(_*_)%2 at step
    rw [step,nd,nm,Nat.mul_mod]
    have prev := ih (d:=d/2) (x:=x/2) (by omega) (by omega)
    have bits : d &&& x=0 ↔ (d/2 &&& x/2=0 ∧ ¬(d%2=1 ∧ x%2=1)) := by
      rw [←Nat.and_div_two,←Nat.and_mod_two_eq_one]; omega
    rw [bits,←prev]
    rcases (show d%2=0 ∨ d%2=1 by omega) with hd|hd <;>
      rcases (show x%2=0 ∨ x%2=1 by omega) with hx|hx <;>
      simp [hd,hx]

def B (k : ℕ) := 2^(k+2)
def first (k A : ℕ) := A*B k+1
def second (k C : ℕ) := C*B k-1
def label (A C : ℕ) := A+C-1
def top (k A C : ℕ) := B k*(A*C-1)+(B k-1-(A-C))

private theorem scale_pos (k : ℕ) : 4≤B k := by
  unfold B
  rw [pow_add]
  have : 0<2^k := by positivity
  omega

private theorem label_le {k A C : ℕ} (pos : 0<C) (ord : C≤A) (big : 2*A<B k) :
    label A C+1≤top k A C := by
  unfold label top
  by_cases small : A*C=1
  · have eq : A=1 ∧ C=1 := by constructor <;> nlinarith [Nat.mul_le_mul_right A pos,Nat.mul_le_mul_left C (show 1≤A by omega)]
    rw [eq.1,eq.2]; simp; have := scale_pos k; omega
  · have prod : 0<A*C := Nat.mul_pos (by omega) pos
    have mul := Nat.mul_le_mul_left (B k) (show 1≤A*C-1 by omega)
    omega

theorem product_word {k A C : ℕ} (pos : 0<C) (ord : C≤A) (big : 2*A<B k) :
    first k A*second k C-1=amount k (top k A C) := by
  have radix := scale_pos k
  have apos : 0<A := by omega
  have cpos := Nat.mul_pos pos (show 0<B k by omega)
  have ac := Nat.mul_pos apos pos
  have pos' : 1≤first k A*second k C := Nat.mul_pos (Nat.succ_pos _) (Nat.sub_pos_of_lt (by nlinarith : 1<C*B k))
  have amount := amount_eq k (top k A C)
  change _+2=B k*(top k A C+1) at amount
  have ident : first k A*second k C+1=B k*(top k A C+1) := by
    unfold first second top
    zify [show 1≤C*B k by omega,show 1≤A*C by omega,show 1≤B k by omega,
      show A-C≤B k-1 by omega,ord]
    ring
  omega

theorem true_word {k A C : ℕ} (pos : 0<C) (ord : C≤A) :
    first k A+second k C-2=BinarySplitRankBlock.residual k (label A C) (2^k-1) := by
  have rad := scale_pos k
  have cpos := Nat.mul_le_mul_right (B k) pos
  have pw : B k=4*2^k := by unfold B; rw [pow_add]; ring
  have pp : 0<2^k := by positivity
  unfold first second label BinarySplitRankBlock.residual
  rw [pw] at cpos ⊢
  zify [show 1≤C*(4*2^k) by nlinarith,show 2≤A*(4*2^k)+1+(C*(4*2^k)-1) by nlinarith,
    show 1≤A+C by omega,show 1≤2^k by omega]
  ring

/-- At every scale in this family, these two consecutive high blocks
have prices given by two small binomials of adjacent upper index. -/
theorem prices {k A C : ℕ} (pos : 0<C) (ord : C≤A) (big : 2*A<B k) :
    price (top k A C) (label A C)=padicValNat 2 ((2*A-1).choose (A-C)) ∧
    price (top k A C) (label A C+1)=padicValNat 2 ((2*A).choose (A-C)) := by
  have old : label A C+(A-C)=2*A-1 := by unfold label; omega
  have new : label A C+1+(A-C)=2*A := by unfold label; omega
  constructor
  · unfold top
    rw [←old]; exact reflect _ (by change _<B k; omega)
  · unfold top
    rw [←new]; exact reflect _ (by change _<B k; omega)

theorem jump {k A C : ℕ} (pos : 0<C) (ord : C≤A) (big : 2*A<B k) :
    price (top k A C) (label A C+1)+padicValNat 2 (A+C)=
      price (top k A C) (label A C)+padicValNat 2 (2*A) := by
  obtain ⟨old,new⟩ := prices pos ord big
  have eq := Nat.choose_mul_succ_eq (2*A-1) (A-C)
  rw [show 2*A-1+1=2*A by omega,show 2*A-(A-C)=A+C by omega] at eq
  have compare := congrArg (padicValNat 2) eq
  rw [padicValNat.mul (Nat.choose_pos (by omega)).ne' (by omega),
    padicValNat.mul (Nat.choose_pos (by omega)).ne' (by omega)] at compare
  rwa [old,new,eq_comm]

/-- At fixed normalized deficits x and y, every scale has zero true
cost exactly when D=y−x and 2*x have no common one-bit. -/
theorem zero_iff {k h A C x y : ℕ} (pa : A+x=2^h) (qc : C+y=2^h)
    (pos : 0<C) (ord : C≤A) (big : 2*A<B k) :
    price (top k A C) (label A C)=0 ↔ (y-x) &&& (2*x)=0 := by
  have d : A-C=y-x := by omega
  have n : 2*A-1=2^(h+1)-1-2*x := by rw [pow_succ]; omega
  rw [(prices pos ord big).1,padicValNat.eq_zero_iff]
  have pl : 0<(2*A-1).choose (A-C) := Nat.choose_pos (by omega)
  simp only [show (2:ℕ)≠1 by decide,pl.ne',false_or]
  rw [Nat.dvd_iff_mod_eq_zero]
  have lhs := choose_complement (k:=h+1) (d:=y-x) (x:=2*x)
    (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  rw [←n,←d] at lhs
  rw [←d,←lhs]
  omega

private theorem next_positive {k A C : ℕ} (pos : 0<C) (ord : C≤A) (big : 2*A<B k)
    (odd : (A-C)%2=1) : 0<price (top k A C) (label A C+1) := by
  rw [(prices pos ord big).2,Nat.pos_iff_ne_zero,ne_eq,padicValNat.eq_zero_iff]
  have pl : 0<(2*A).choose (A-C) := Nat.choose_pos (by omega)
  have parity := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2*A) (k:=A-C)
  change (2*A).choose (A-C)%2=(_*_)%2 at parity
  simp [odd] at parity
  have divides := Nat.dvd_iff_mod_eq_zero.mpr parity
  simp [pl.ne',divides]

def ceiling (k H : ℕ) := H*B k-1
def slack (k H x y : ℕ) := ((x*B k-2)*(y*B k))/ceiling k H
def upper (p q M : ℕ) := M+p*q/M-2

private theorem deficits {k H A C x y : ℕ} (hp : A+x=H) (hq : C+y=H)
    (pos : 0<C) (xp : 0<x) :
    first k A+(x*B k-2)=ceiling k H ∧ second k C+y*B k=ceiling k H := by
  have bp := scale_pos k
  have one := Nat.mul_le_mul_right (B k) pos
  have two := Nat.mul_le_mul_right (B k) xp
  constructor
  · rw [ceiling,←hp,Nat.add_mul,first]; omega
  · rw [ceiling,←hq,Nat.add_mul,second]; omega

theorem upper_eq {k H A C x y : ℕ} (hp : A+x=H) (hq : C+y=H)
    (pos : 0<C) (xp : 0<x) :
    upper (first k A) (second k C) (ceiling k H)=first k A+second k C-2+slack k H x y := by
  obtain ⟨le,re⟩ := deficits (k:=k) hp hq pos xp
  have cap := scale_pos k
  have lower := Nat.mul_le_mul_right (B k) pos
  have qsize : 2≤second k C := by dsimp [second]; omega
  have e := sum_slack (show 0<ceiling k H by omega)
    (show first k A≤ceiling k H by omega) (show second k C≤ceiling k H by omega)
  rw [show ceiling k H-first k A=x*B k-2 by omega,
      show ceiling k H-second k C=y*B k by omega] at e
  dsimp only [upper,slack]
  rw [e]
  apply Nat.sub_add_comm
  omega

/-- The normalized product test puts the upper endpoint before the end
of the next block. The lower bound grows without limit at fixed H. -/
theorem slack_range {k H x y : ℕ} (xp : 0<x) (xy : x<y) (cover : x*y≤H) :
    B k/H≤slack k H x y ∧ slack k H x y<B k := by
  let b := B k
  have bp : 4≤b := scale_pos k
  have yp : 2≤y := by omega
  have yp' := Nat.mul_le_mul_right b yp
  have xp' := Nat.mul_le_mul_right b xp
  have hp : 0<H := (Nat.mul_pos xp (by omega)).trans_le cover
  have hp' := Nat.mul_le_mul_right b hp
  have mp : 0<ceiling k H := by change 0<H*b-1; omega
  have low : b*b≤(x*b-2)*(y*b) := by
    have factors := Nat.mul_le_mul (show b-2≤x*b-2 by omega) (show 2*b≤y*b by omega)
    have simple : b*b≤(b-2)*(2*b) := by
      zify [show 2≤b by omega]
      nlinarith [mul_nonneg (show (0:ℤ)≤b by positivity) (show (0:ℤ)≤(b:ℤ)-4 by omega)]
    exact simple.trans factors
  have perm : (b/H)*ceiling k H≤b*b := calc
    _ ≤ (b/H)*(H*b) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = ((b/H)*H)*b := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  have exactProd : (x*b-2)*(y*b)+2*(y*b)=(x*y)*(b*b) := by zify [show 2≤x*b by omega]; ring
  have cap := Nat.mul_le_mul_right (b*b) cover
  have high : b*ceiling k H+b=H*(b*b) := by change b*(H*b-1)+b=_; zify [show 1≤H*b by omega]; ring
  exact ⟨(Nat.le_div_iff_mul_le mp).mpr (perm.trans low),(Nat.div_lt_iff_lt_mul mp).mpr (by
    change (x*b-2)*(y*b)<b*ceiling k H; omega)⟩

/-- One public greatest-submask trial returns the genuine residual. The
return value is characterized by maximum over all zero-cost residuals
in the physical width window. The argument allows arbitrary digit weight. -/
theorem family {k h A C x y : ℕ} (hp : A+x=2^h) (hq : C+y=2^h) (pos : 0<C)
    (xp : 0<x) (xy : x<y) (cover : x*y≤2^h) (big : 2*A<B k)
    (clean : (y-x) &&& (2*x)=0) (odd : (y-x)%2=1) :
    let p := first k A
    let q := second k C
    let U := upper p q (ceiling k (2^h))
    IsGreatest (↑(accepted (p*q-1) 0 U 0) : Set ℕ) (p+q-2) ∧
      B k/2^h≤U-(p+q-2) := by
  dsimp only
  have ord : C≤A := by omega
  have old := (zero_iff hp hq pos ord big).mpr clean
  have new := next_positive pos ord big (show (A-C)%2=1 by rwa [show A-C=y-x by omega])
  have endpt := upper_eq (k:=k) hp hq pos xp
  have range := slack_range (k:=k) xp xy cover
  have endpoint := true_word (k:=k) pos ord
  have next : BinarySplitRankBlock.residual k (label A C+1) (2^k-1)=
      BinarySplitRankBlock.residual k (label A C) (2^k-1)+B k := by
    unfold BinarySplitRankBlock.residual B; rw [pow_add]; ring
  constructor
  · rw [product_word pos ord big,endpoint]
    apply last_before_rejected (label_le pos ord big) old.le new (Nat.zero_le _)
    · omega
    · omega
  · omega

private theorem lucas_mask {w n r : ℕ} (size : n<2^w) (word : r<2^w) :
    n.choose r%2=1 ↔ r &&& n=r := by
  induction w generalizing n r with
  | zero =>
    have nz : n=0 := by simpa using size
    have rz : r=0 := by simpa using word
    simp [nz,rz]
  | succ w ih =>
    rw [pow_succ] at size word
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=n) (k:=r)
    change n.choose r%2=(_*_)%2 at h
    rw [h,Nat.mul_mod]
    have prev := ih (n:=n/2) (r:=r/2) (by omega) (by omega)
    have bits : r &&& n=r ↔ (r/2 &&& n/2=r/2 ∧ (r%2=1 → n%2=1)) := by
      rw [←Nat.and_div_two]
      have := Nat.and_mod_two_eq_one (a:=r) (b:=n)
      omega
    rw [bits,←prev]
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;>
      rcases (show r%2=0 ∨ r%2=1 by omega) with hr|hr <;> simp [hn,hr]

theorem zero_submask {m r : ℕ} (fits : r≤m) : price m r=0 ↔ r &&& m=r := by
  rw [price,BinarySplitSquare.cost_eq_valuation (n:=m) (by omega),padicValNat.eq_zero_iff]
  have pl := Nat.choose_pos fits
  simp only [show (2:ℕ)≠1 by decide,pl.ne',false_or]
  rw [Nat.dvd_iff_mod_eq_zero,←lucas_mask (Nat.lt_two_pow_self (n:=m)) (fits.trans_lt (Nat.lt_two_pow_self (n:=m)))]
  omega

/-- All feasible zero-cost trials after the complete power-of-two
congruence filter, corresponding directly to the public bitwise readout. -/
noncomputable def choices (m U : ℕ) := (Icc 0 U).filter fun r=>r%8=6 ∧ r &&& m=r

theorem greatest_submask {k h A C x y : ℕ} (hp : A+x=2^h) (hq : C+y=2^h) (pos : 0<C)
    (xp : 0<x) (xy : x<y) (cover : x*y≤2^h) (big : 2*A<B k)
    (clean : (y-x) &&& (2*x)=0) (odd : (y-x)%2=1) :
    let p := first k A
    let q := second k C
    let U := upper p q (ceiling k (2^h))
    IsGreatest (↑(choices (p*q-1) U) : Set ℕ) (p+q-2) ∧
      B k/2^h/8+1≤(U-(p+q-2))/8+1 := by
  dsimp only
  let p := first k A
  let q := second k C
  let U := upper p q (ceiling k (2^h))
  change IsGreatest (↑(choices (p*q-1) U) : Set ℕ) (p+q-2) ∧ _
  obtain ⟨largest,work⟩ := family hp hq pos xp xy cover big clean odd
  change IsGreatest (↑(accepted (p*q-1) 0 U 0) : Set ℕ) (p+q-2) at largest
  have high : 0<k := by
    by_contra! h
    have eq : k=0 := by omega
    rw [eq,B] at big
    norm_num at big
    omega
  have scale : 8∣B k := pow_dvd_pow 2 (show 3≤k+2 by omega)
  obtain ⟨z,zr⟩ := scale
  have bpos := scale_pos k
  have bq := Nat.mul_le_mul_right (B k) pos
  have bp := Nat.mul_le_mul_right (B k) (show 0<A by omega)
  have pl : 2≤p := by dsimp [p,first]; omega
  have ql : 2≤q := by dsimp [q,second]; omega
  have sum : p+q-2≤p*q-1 := by
    have pq : 0<p*q := Nat.mul_pos (by omega) (by omega)
    zify [show 2≤p+q by omega,pq]
    nlinarith [mul_nonneg (show (0:ℤ)≤(p:ℤ)-1 by omega) (show (0:ℤ)≤(q:ℤ)-1 by omega)]
  have res : (p+q-2)%8=6 := by
    dsimp [p,q,first,second]; rw [zr,Nat.mul_left_comm C 8,Nat.mul_left_comm A 8]
    rw [zr,Nat.mul_left_comm C 8] at bq
    omega
  have mc : (p*q-1)%4=2 := by rw [product_word pos (by omega) big]; simp [amount,Nat.add_mod]
  refine ⟨⟨?_,?_⟩,Nat.succ_le_succ (Nat.div_le_div_right work)⟩
  · have ⟨bounds,_,price⟩ := mem_filter.mp largest.1
    exact mem_filter.mpr ⟨bounds,res,(zero_submask sum).mp (by omega)⟩
  · intro r hr
    obtain ⟨bounds,mod8,mask⟩ := mem_filter.mp hr
    have rm : r≤p*q-1 := by calc
      r = r &&& (p*q-1) := mask.symm
      _ ≤ _ := Nat.and_le_right
    exact largest.2 (mem_filter.mpr ⟨bounds,by omega,((zero_submask rm).mpr mask).le⟩)

/-- For B=32*2^t, the family (7B+1)(6B−1) needs exactly 2^t
positions for a stride-eight decreasing Fermat scan to reach the given
decomposition. The greatest zero-cost candidate is that decomposition.
This is a factorization family; no simultaneous primality is assumed. -/
theorem seven_six (t : ℕ) :
    let k := t+3
    let p := first k 7
    let q := second k 6
    let U := upper p q (ceiling k 8)
    IsGreatest (↑(choices (p*q-1) U) : Set ℕ) (p+q-2) ∧ (U-(p+q-2))/8+1=2^t := by
  dsimp only
  let z := 2^t
  have pos : 0<z := by dsimp [z]; positivity
  have scale : B (t+3)=32*z := by unfold B z; rw [show t+3+2=t+5 by omega,pow_add]; ring
  have large : 2*7<B (t+3) := by rw [scale]; omega
  have hit := greatest_submask (h:=3) (A:=7) (C:=6) (x:=1) (y:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) large (by decide) (by decide)
  refine ⟨hit.1,?_⟩
  have eq := upper_eq (k:=t+3) (H:=8) (A:=7) (C:=6) (x:=1) (y:=2)
    (by decide) (by decide) (by decide) (by decide)
  rw [eq,Nat.add_sub_cancel_left]
  have val : slack (t+3) 8 1 2=8*z-1 := by
    unfold slack ceiling
    rw [scale,one_mul]
    apply Nat.div_eq_of_lt_le
    · zify [show 1≤8*z by omega,show 1≤8*(32*z) by omega,show 2≤32*z by omega]
      nlinarith
    · zify [show 1≤8*z by omega,show 1≤8*(32*z) by omega,show 2≤32*z by omega]
      nlinarith
  rw [val]
  change (8*z-1)/8+1=z
  omega

end PrimeFactors.BinarySplitDeficitFamily
