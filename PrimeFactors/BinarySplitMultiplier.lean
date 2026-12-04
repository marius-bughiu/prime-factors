import PrimeFactors.BinarySplitSquare

/-! Small signed reserves in ordinary binary coin splitting. The public
amount is N-c and the two pieces must be nonnegative. The other group must
be nonempty; the exact public trace bound excludes saturation at either root. -/
namespace PrimeFactors.BinarySplitMultiplier
open SignedBandQuadratic BinarySplitSquare

/-- A root containing the whole product has a large absolute sum.
Equality is attained by x=N, y=c. -/
theorem saturated {n c x y : ℤ} (pos : 0<n) (nonzero : c≠0) (small : c≤n)
    (div : n∣x) (prod : x*y=n*c) : n+c≤|x+y| := by
  obtain ⟨d,rfl⟩ := div
  have dy : d*y=c := mul_left_cancel₀ pos.ne' (by linarith only [prod])
  have lower {j b : ℤ} (large : 0<j) (jb : j*b=c) : n+c≤n*j+b := by
    have bn : b≤n := by
      by_cases good : b≤0
      · omega
      · have : 0≤(j-1)*b := mul_nonneg (by omega) (by omega)
        nlinarith
    have := mul_nonneg (show 0≤j-1 by omega) (sub_nonneg.mpr bn)
    nlinarith only [this,jb]
  rcases lt_trichotomy d 0 with neg|zero|plus
  · have l := lower (j:=-d) (b:=-y) (by omega) (by simpa using dy)
    have r := neg_le_abs (n*d+y)
    linarith
  · simp [zero] at dy; omega
  · exact (lower plus dy).trans (le_abs_self _)

/-- The absolute trace bound is equivalent to one extra signed inequality
as soon as T is positive. For small |c| it holds throughout the search. -/
theorem inside_iff {n c r t : ℤ} (total : r+t=n-c) (nonempty : 0<t) :
    |r+2*c|<n+c ↔ 0<n+3*c+r := by rw [abs_lt]; omega

/-- The nonzero margin matters for a negative reserve: at N=3k,
r=0 and t=4k give a square with the whole N in one shifted root. -/
theorem negative_boundary (k : ℤ) (pos : 0<k) :
    discriminant (3*k) (-k) (4*k)=(4*k)^2 ∧
    (3*k:ℤ) ∣ low (3*k) (-k) (4*k)-k := by
  have sq : discriminant (3*k) (-k) (4*k)=(4*k)^2 := by unfold discriminant; ring
  refine ⟨sq,-1,?_⟩
  unfold low
  rw [sq,pow_two,Int.sqrt_eq,Int.natCast_natAbs,abs_of_nonneg (by positivity)]
  omega

private theorem shifts {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    {c x y : ℤ} (nonzero : c≠0) (small : c≤(p:ℤ)*q) (prod : x*y=((p:ℤ)*q)*c)
    (inside : |x+y|<(p:ℤ)*q+c) :
    ∃ a b : ℤ, a*b=c ∧ ((x=p*a ∧ y=q*b) ∨ (y=p*a ∧ x=q*b)) ∧
      ¬q∣a.natAbs ∧ ¬p∣b.natAbs := by
  have pos : 0<(p:ℤ)*q := by exact_mod_cast Nat.mul_pos hp.pos hq.pos
  have blocked (u v : ℤ) (pr : u*v=((p:ℤ)*q)*c) (su : |u+v|<(p:ℤ)*q+c) :
      ¬p*q∣u.natAbs := by
    intro whole
    have div : ((p:ℤ)*q)∣u := Int.natAbs_dvd_natAbs.mp (by simpa [Int.natAbs_mul] using whole)
    linarith only [su,saturated pos nonzero small div pr]
  have nx := blocked x y prod inside
  have ny := blocked y x ((mul_comm y x).trans prod) (by simpa [add_comm y x] using inside)
  have both : p*q ∣ x.natAbs*y.natAbs := by
    rw [←Int.natAbs_mul,prod,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact dvd_mul_right ..
  have pd := hp.dvd_mul.mp ((dvd_mul_right p q).trans both)
  have qd := hq.dvd_mul.mp ((dvd_mul_left q p).trans both)
  have cop := (Nat.coprime_primes hp hq).mpr lt.ne
  have orient {u v : ℤ} (pr : u*v=((p:ℤ)*q)*c) (pu : p∣u.natAbs) (qv : q∣v.natAbs)
      (nu : ¬p*q∣u.natAbs) (nv : ¬p*q∣v.natAbs) :
      ∃ a b : ℤ, a*b=c ∧ u=p*a ∧ v=q*b ∧ ¬q∣a.natAbs ∧ ¬p∣b.natAbs := by
    obtain ⟨a,ua⟩ := Int.natAbs_dvd_natAbs.mp (show (p:ℤ).natAbs∣u.natAbs by simpa using pu)
    obtain ⟨b,vb⟩ := Int.natAbs_dvd_natAbs.mp (show (q:ℤ).natAbs∣v.natAbs by simpa using qv)
    have ab : a*b=c := mul_left_cancel₀ pos.ne' (by rw [←pr,ua,vb]; ring)
    rw [ua,Int.natAbs_mul,Int.natAbs_natCast] at nu
    rw [vb,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_comm p q] at nv
    exact ⟨a,b,ab,ua,vb,fun h => nu (Nat.mul_dvd_mul_left _ h),fun h => nv (Nat.mul_dvd_mul_left _ h)⟩
  rcases pd with px|py <;> rcases qd with qx|qy
  · exact False.elim (nx (cop.mul_dvd_of_dvd_of_dvd px qx))
  · obtain ⟨a,b,ab,ua,vb,na,nb⟩ := orient prod px qy nx ny
    exact ⟨a,b,ab,Or.inl ⟨ua,vb⟩,na,nb⟩
  · obtain ⟨a,b,ab,ua,vb,na,nb⟩ := orient ((mul_comm y x).trans prod) py qx ny nx
    exact ⟨a,b,ab,Or.inr ⟨ua,vb⟩,na,nb⟩
  · exact False.elim (ny (cop.mul_dvd_of_dvd_of_dvd py qy))

/-- The factor-guided labels classify all genuine public squares. They
are not needed to evaluate a proposed residual. -/
theorem square_iff {p q r t : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (nonzero : c≠0) (total : (r:ℤ)+t=(p:ℤ)*q-c) (nonempty : 0<t)
    (inside : 0<(p:ℤ)*q+3*c+r) :
    (∃ w : ℤ, discriminant ((p:ℤ)*q) c t=w^2) ↔
      ∃ a b : ℤ, a*b=c ∧ (r:ℤ)+2*c=p*a+q*b ∧ ¬q∣a.natAbs ∧ ¬p∣b.natAbs := by
  have rt : (p:ℤ)*q-c-t=r := by linarith
  have form : discriminant ((p:ℤ)*q) c t=((r:ℤ)+2*c)^2-4*c*((p:ℤ)*q) := by
    rw [show (p:ℤ)*q=(r:ℤ)+t+c by linarith]
    unfold discriminant
    ring
  constructor
  · rintro ⟨w,hw⟩
    have root : (Int.sqrt (discriminant ((p:ℤ)*q) c t))^2=discriminant ((p:ℤ)*q) c t := by
      rw [hw,pow_two w,Int.sqrt_eq,Int.natCast_natAbs,sq_abs,pow_two]
    let x := high ((p:ℤ)*q) c t+c
    let y := low ((p:ℤ)*q) c t+c
    have sum : x+y=(r:ℤ)+2*c := by dsimp only [x,y]; linarith only [square_sum root,rt]
    have cap : |x+y|<(p:ℤ)*q+c := sum ▸ (inside_iff total (by exact_mod_cast nonempty)).mpr inside
    have small : c≤(p:ℤ)*q := by linarith only [total,Int.natCast_nonneg r,Int.natCast_nonneg t]
    obtain ⟨a,b,ab,pair,left,right⟩ := shifts hp hq lt nonzero small (square_shifted_product root) cap
    refine ⟨a,b,ab,?_,left,right⟩
    change ((x=p*a ∧ y=q*b) ∨ (y=p*a ∧ x=q*b)) at pair
    rcases pair with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at sum <;> linarith
  · rintro ⟨a,b,ab,z,_,_⟩
    exact ⟨p*a-q*b,by rw [form,z,←ab]; ring⟩

theorem read {p q r t : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (nonzero : c≠0) (total : (r:ℤ)+t=(p:ℤ)*q-c) (nonempty : 0<t)
    (inside : 0<(p:ℤ)*q+3*c+r) (square : ∃ w : ℤ, discriminant ((p:ℤ)*q) c t=w^2) :
    readouts (p*q) c t={p,q} := by
  obtain ⟨a,b,ab,z,qa,pb⟩ := (square_iff hp hq lt nonzero total nonempty inside).mp square
  have prod : (t:ℤ)=((q:ℤ)-a)*((p:ℤ)-b) := by linear_combination total-z-ab
  have eq := gcd_table (p:=p) (q:=q) (A:=(p:ℤ)-b) (a:=b) (B:=a) (b:=(q:ℤ)-a) (by ring) (by ring)
  simpa only [←prod,mul_comm b a,ab,(hq.coprime_iff_not_dvd.mpr qa).gcd_eq_one,
    (hp.coprime_iff_not_dvd.mpr pb).gcd_eq_one,mul_one] using eq

/-- The exact extra binary splitting cost for the public remainder N-c.
The signed reserve c is supplied separately. -/
theorem budget_iff {p q r t k : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (nonzero : c≠0) (total : (r:ℤ)+t=(p:ℤ)*q-c) (nonempty : 0<t)
    (inside : 0<(p:ℤ)*q+3*c+r) :
    let M := ((p:ℤ)*q-c).toNat
    (Exposes M r t k ∧ ∃ w : ℤ, discriminant ((p:ℤ)*q) c t=w^2) ↔
      padicValNat 2 (M.choose r)≤k ∧
      ∃ a b : ℤ, a*b=c ∧ (r:ℤ)+2*c=p*a+q*b ∧ ¬q∣a.natAbs ∧ ¬p∣b.natAbs := by
  have sum : r+t=((p:ℤ)*q-c).toNat := by rw [←total,←Nat.cast_add,Int.toNat_natCast]
  dsimp only
  rw [exposes_iff sum,cost_eq_valuation sum,square_iff hp hq lt nonzero total nonempty inside]

/-- Odd prime factors enforce low-bit restrictions on every successful
public residual. For an odd reserve M-r is divisible by four; for twice
an odd reserve it is at least even. -/
theorem congruence {p q r t : ℕ} {c : ℤ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (po : Odd (p:ℤ)) (qo : Odd (q:ℤ)) (nonzero : c≠0)
    (total : (r:ℤ)+t=(p:ℤ)*q-c) (nonempty : 0<t) (inside : 0<(p:ℤ)*q+3*c+r)
    (square : ∃ w : ℤ, discriminant ((p:ℤ)*q) c t=w^2) :
    (Odd c → (4:ℤ)∣t) ∧ (¬(4:ℤ)∣c → (2:ℤ)∣t) := by
  obtain ⟨a,b,ab,z,_,_⟩ := (square_iff hp hq lt nonzero total nonempty inside).mp square
  have prod : (t:ℤ)=((q:ℤ)-a)*((p:ℤ)-b) := by linear_combination total-z-ab
  have left (aOdd : Odd a) : (2:ℤ)∣(q:ℤ)-a := by obtain ⟨_,_⟩ := aOdd; obtain ⟨_,_⟩ := qo; omega
  have right (bOdd : Odd b) : (2:ℤ)∣(p:ℤ)-b := by obtain ⟨_,_⟩ := bOdd; obtain ⟨_,_⟩ := po; omega
  rw [prod,←ab]
  constructor
  · intro odd
    obtain ⟨ao,bo⟩ := Int.odd_mul.mp odd
    exact mul_dvd_mul (left ao) (right bo)
  · intro no4
    by_cases ao : Odd a
    · exact dvd_mul_of_dvd_left (left ao) _
    by_cases bo : Odd b
    · exact dvd_mul_of_dvd_right (right bo) _
    have ad : (2:ℤ)∣a := by rw [←even_iff_two_dvd]; exact Int.not_odd_iff_even.mp ao
    have bd : (2:ℤ)∣b := by rw [←even_iff_two_dvd]; exact Int.not_odd_iff_even.mp bo
    exact False.elim (no4 (mul_dvd_mul ad bd))

private theorem dominant_left {p q a b : ℤ} (pos : 0<p) (ord : p<q) (balance : q<2*p)
    (nonzero : b≠0) (large : 4*b^2≤a^2) :
    p*q*(a+2*b)^2 < 2*(a*p+b*q)^2 ∧ (a*p+b*q)^2 < p*q*(a+b)^2 := by
  have bpos := sq_pos_of_ne_zero nonzero
  have compare := mul_le_mul_of_nonneg_right large pos.le
  have gap := mul_lt_mul_of_pos_right balance bpos
  have bq := mul_pos bpos (pos.trans ord)
  have lower : 0<a^2*p-2*b^2*q := by nlinarith only [compare,gap]
  have upper : 0<a^2*p-b^2*q := by linarith only [lower,bq]
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr balance) lower]
  · nlinarith only [mul_pos (sub_pos.mpr ord) upper]

private theorem dominant_right {p q a b : ℤ} (pos : 0<p) (ord : p<q) (balance : q<2*p)
    (nonzero : b≠0) (large : a^2≤b^2) :
    p*q*(a+b)^2 < (a*p+b*q)^2 ∧ 2*(a*p+b*q)^2 < p*q*(a+2*b)^2 := by
  have bpos := sq_pos_of_ne_zero nonzero
  have compare := mul_le_mul_of_nonneg_right large pos.le
  have gap := mul_lt_mul_of_pos_right ord bpos
  have bq := mul_pos bpos (pos.trans ord)
  have lower : 0<b^2*q-a^2*p := by nlinarith only [compare,gap]
  have upper : 0<2*b^2*q-a^2*p := by linarith only [lower,bq]
  constructor
  · nlinarith only [mul_pos (sub_pos.mpr ord) lower]
  · nlinarith only [mul_pos (sub_pos.mpr balance) upper]

private theorem window {p q k e z : ℤ} (pos : 0<p) (ord : p<q) (balance : q<2*p)
    (big : 2≤k) (sign : e=1 ∨ e= -1)
    (shape : z^2=(k*p+e*q)^2 ∨ z^2=(p+e*k*q)^2) :
    p*q*(k+2*e)^2<2*z^2 ∧ 2*z^2<p*q*(1+2*e*k)^2 := by
  have es : e^2=1 := by rcases sign with rfl|rfl <;> decide
  have en : e≠0 := by omega
  have kk : 4≤k^2 := by nlinarith only [mul_nonneg (show 0≤k-2 by omega) (show 0≤k+2 by omega)]
  have en' : e*k≠0 := mul_ne_zero en (by omega)
  have ek : (e*k)^2=k^2 := by rw [mul_pow,es,one_mul]
  have mid : (1+e*k)^2=(k+e)^2 := by rcases sign with rfl|rfl <;> ring
  have high : 2*(k+e)^2<(1+2*e*k)^2 := by rcases sign with rfl|rfl <;> nlinarith only [kk]
  have low : (k+2*e)^2<2*(k+e)^2 := by rcases sign with rfl|rfl <;> nlinarith only [kk]
  have pq := mul_pos pos (pos.trans ord)
  rcases shape with l|r
  · have ⟨le,hi⟩ := dominant_left (a:=k) (b:=e) pos ord balance en (by rw [es]; linarith)
    rw [l]
    exact ⟨le,by nlinarith only [hi,mul_lt_mul_of_pos_left high pq]⟩
  · have ⟨le,hi⟩ := dominant_right (a:=1) (b:=e*k) pos ord balance en' (by rw [ek]; linarith)
    rw [one_mul,mid] at le
    rw [one_mul] at hi
    rw [r]
    constructor
    · nlinarith only [le,mul_lt_mul_of_pos_left low pq]
    · simpa only [mul_assoc] using hi

/-- For |c| prime, the entire label window requires only the product and
the signed multiplier. Both allocations and both signs of the trace fit. -/
theorem prime_window {p q k r t : ℕ} {e : ℤ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (balance : q<2*p) (prime : k.Prime) (sign : e=1 ∨ e= -1)
    (total : (r:ℤ)+t=(p:ℤ)*q-e*k) (nonempty : 0<t)
    (inside : 0<(p:ℤ)*q+3*(e*k)+r)
    (square : ∃ w : ℤ, discriminant ((p:ℤ)*q) (e*k) t=w^2) :
    let z := (r:ℤ)+2*(e*k)
    (p:ℤ)*q*(k+2*e)^2<2*z^2 ∧ 2*z^2<(p:ℤ)*q*(1+2*e*k)^2 := by
  have enz : e*k≠0 := mul_ne_zero (by omega) (by exact_mod_cast prime.ne_zero)
  obtain ⟨a,b,ab,z,_,_⟩ := (square_iff hp hq lt enz total nonempty inside).mp square
  have prod : a.natAbs*b.natAbs=k := by
    rw [←Int.natAbs_mul,ab,Int.natAbs_mul]
    rcases sign with rfl|rfl <;> simp
  have den := (Nat.dvd_prime prime).mp (show a.natAbs∣k from ⟨b.natAbs,prod.symm⟩)
  apply window (by exact_mod_cast hp.pos) (by exact_mod_cast lt) (by exact_mod_cast balance)
    (by exact_mod_cast prime.two_le) sign
  rw [z]
  have calc_sq {u v : ℤ} (ua : u.natAbs=v.natAbs) : u^2=v^2 := by
    have eq := congrArg (fun x : ℕ=>(x:ℤ)^2) ua
    change (u.natAbs:ℤ)^2=(v.natAbs:ℤ)^2 at eq
    simpa only [Int.natCast_natAbs,sq_abs] using eq
  have es : e.natAbs=1 := by rcases sign with rfl|rfl <;> decide
  rcases den with small|all
  · rw [small,one_mul] at prod
    have sa := calc_sq (u:=a) (v:=1) (by simpa using small)
    have sb := calc_sq (u:=b) (v:=e*k) (by simpa [Int.natAbs_mul,es] using prod)
    right
    linear_combination (p:ℤ)^2*sa+(q:ℤ)^2*sb+2*(p:ℤ)*q*ab
  · rw [all] at prod
    have b1 : b.natAbs=1 := Nat.mul_left_cancel prime.pos (prod.trans (Nat.mul_one _).symm)
    have sa := calc_sq (u:=a) (v:=k) (by simpa using all)
    have sb := calc_sq (u:=b) (v:=e) (by simpa [es] using b1)
    left
    linear_combination (p:ℤ)^2*sa+(q:ℤ)^2*sb+2*(p:ℤ)*q*ab

open BinaryCarryLocalization
open private PrimeFactors.BinarySplitSquare.reach PrimeFactors.BinarySplitSquare.bits_value
  from PrimeFactors.BinarySplitSquare

/-- All three positive groups come from the original ordinary binary word. -/
def ExposesThree (n c r t k : ℕ) : Prop :=
  ∃ j≤k, ∃ u v w : Multiset ℕ, Splits j (bits n).val (u+v+w) ∧ value u=c ∧ value v=r ∧ value w=t

private theorem pieces (a b : ℕ) : (bits (a+b)).card≤(bits a).card+(bits b).card := by
  have cap := (locate ((bits a).val+(bits b).val)).1
  have ab : value ((bits a).val+(bits b).val)=a+b := by
    simpa [value] using congrArg₂ (·+·) (PrimeFactors.BinarySplitSquare.bits_value a)
      (PrimeFactors.BinarySplitSquare.bits_value b)
  simpa only [ab,Multiset.card_add,Finset.card_def] using cap

/-- Reserving positive c can itself require splits. The minimum from
the original N is exactly the sum of the reserve and remainder costs. -/
theorem three_cost {n c r t k : ℕ} (total : c+r+t=n) :
    ExposesThree n c r t k ↔ cost n c (r+t)+cost (r+t) r t≤k := by
  have pair := pieces r t
  have first := pieces c (r+t)
  rw [←Nat.add_assoc,total] at first
  unfold cost
  constructor
  · rintro ⟨j,price,u,v,w,split,rfl,rfl,rfl⟩
    have size := BinarySplitSquare.length split
    have uc := (locate u).1
    have vc := (locate v).1
    have wc := (locate w).1
    simp only [Multiset.card_add,←Finset.card_def] at size
    omega
  · intro price
    let u := (bits c).val
    let v := (bits r).val
    let w := (bits t).val
    have cu : value u=c := PrimeFactors.BinarySplitSquare.bits_value _
    have rv : value v=r := PrimeFactors.BinarySplitSquare.bits_value _
    have tw : value w=t := PrimeFactors.BinarySplitSquare.bits_value _
    have sum : value (u+v+w)=n := by simpa only [value,Multiset.map_add,Multiset.sum_add] using
      (show value u+value v+value w=n by rw [cu,rv,tw,total])
    obtain ⟨j,path⟩ := PrimeFactors.BinarySplitSquare.reach (u+v+w)
    rw [sum] at path
    have size := BinarySplitSquare.length path
    simp only [Multiset.card_add,←Finset.card_def,u,v,w] at size
    exact ⟨j,by omega,u,v,w,path,cu,rv,tw⟩

theorem three_valuation {n c r t k : ℕ} (total : c+r+t=n) :
    ExposesThree n c r t k ↔ padicValNat 2 (n.choose c)+padicValNat 2 ((r+t).choose r)≤k := by
  rw [three_cost total,cost_eq_valuation (show c+(r+t)=n by omega),cost_eq_valuation rfl]

/-- An exhaustively checked small control. All three groups occur in the
original word; neither orientation of the reserved unit has zero cost. -/
theorem control :
    ExposesThree 563879 3 2692 561184 0 ∧
    readouts 563879 3 561184={569,991} ∧
    cost 563878 1558 (563878-1558)=2 ∧ cost 563880 424 (563880-424)=1 := by
  rw [three_cost (by decide : 3+2692+561184=563879)]
  let word (x : ℕ) := (List.range 20).filter (fun i=>x.testBit i)
  have pop (x : ℕ) (listed : x∈([3,2692,561184,563876,563879,563878,1558,562320,563880,424,563456]:List ℕ)) :
      (bits x).card=(word x).length := by
    have term : ((word x).map (fun i=>2^i)).sum=x := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    have ordered : (word x).Sorted (· < ·) := (List.sorted_lt_range 20).filter _
    have W := Nat.bitIndices_twoPowsum ordered
    rw [term] at W
    exact (List.toFinset_card_of_nodup (Nat.bitIndices_sorted (n:=x)).nodup).trans (congrArg List.length W)
  have readout : readouts (569*991) 3 561184={569,991} := read (p:=569) (q:=991) (r:=2692)
    (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
    ⟨716,by decide⟩
  refine ⟨?_,readout,?_,?_⟩ <;> simp (disch := decide +kernel) only [cost,pop] <;> decide +kernel

end PrimeFactors.BinarySplitMultiplier
