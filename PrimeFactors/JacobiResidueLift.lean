import PrimeFactors.JacobiEighthParity
import Mathlib.Algebra.CharP.Two

/-! # Lifting known odd prime residues by an incomplete Jacobi sum

Let h be a positive multiple of four and m=2h. If a,b are the known ordered
remainders modulo h, the product modulo m fixes the XOR of the two lift
bits. The Jacobi sum through floor(N/m) selects between the two remaining
candidates precisely when the parity of (a+b)/2 differs from that XOR.
When a=b, the two candidates in the other case agree up to interchange.
-/

namespace PrimeFactors.JacobiResidueLift

open JacobiEighthParity

private theorem odd_cast {x : ℕ} (o : Odd x) : (x:ZMod 2)=1 := by
  have eq : (x:ZMod 2)=(1:ℕ) := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp o)
  simpa using eq

/-- Reducing both primes modulo any even denominator leaves the parity equal
to the next bit of the product of the two ordinary representatives. -/
theorem prefix_bit {p q m : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (proper : 1<m) (even : 2∣m) :
    (characterSum (p*q) (p*q/m):ZMod 2)=(((p%m)*(q%m)/m:ℕ):ZMod 2) := by
  let a := p%m
  let b := q%m
  let u := p/m
  let v := q/m
  have pe : p=a+m*u := (Nat.mod_add_div p m).symm
  have qe : q=b+m*v := (Nat.mod_add_div q m).symm
  have product : p*q=a*b+m*(u*b+v*a+m*u*v) := by
    conv_lhs => rw [pe,qe]
    ring
  have quotient : p*q/m=a*b/m+(u*b+v*a+m*u*v) := by
    rw [product,Nat.add_mul_div_left _ _ (by omega : 0<m)]
  have ma : (m:ZMod 2)=0 := by
    simpa using (ZMod.natCast_eq_natCast_iff m 0 2).mpr (Nat.modEq_zero_iff_dvd.mpr even)
  have pa : (a:ZMod 2)=1 := by
    rw [←odd_cast po,pe]; push_cast; rw [ma]; ring
  have qa : (b:ZMod 2)=1 := by
    rw [←odd_cast qo,qe]; push_cast; rw [ma]; ring
  have eq := JacobiEighthParity.quotients pp qp ne proper
  change (characterSum (p*q) (p*q/m):ZMod 2)+((u+v:ℕ):ZMod 2)=((p*q/m:ℕ):ZMod 2) at eq
  conv_rhs at eq => rw [quotient]
  push_cast at eq
  simp only [ma,pa,qa,mul_one,zero_mul,add_zero] at eq
  exact add_right_cancel eq

def lift (h a : ℕ) (e : Bool) : ℕ := a+h*e.toNat

/-- The candidates have first lift bit t and total XOR g. -/
def candidate (h a b : ℕ) (g t : Bool) : ℕ×ℕ := (lift h a t,lift h b (t ^^ g))

def product (z : ℕ×ℕ) := z.1*z.2

def signature (h : ℕ) (z : ℕ×ℕ) := (product z/(2*h))%2

private def carry (h a b : ℕ) (g t : Bool) : ℕ :=
  if g then (if t then b/2 else a/2) else (if t then (a+b+h)/2 else 0)

private theorem expansion {h a b : ℕ} (four : 4∣h) (ao : Odd a) (bo : Odd b) (g t : Bool) :
    product (candidate h a b g t) = a*b+h*g.toNat+2*h*carry h a b g t := by
  obtain ⟨k,rfl⟩ := four
  obtain ⟨x,rfl⟩ := ao
  obtain ⟨y,rfl⟩ := bo
  have oneX : (2*x+1)/2=x := by omega
  have oneY : (2*y+1)/2=y := by omega
  have sum : (2*x+1+(2*y+1)+4*k)/2=x+y+1+2*k := by omega
  cases g <;> cases t <;> simp [product,candidate,lift,carry,sum,oneX,oneY] <;> ring

/-- The two possible assignments have the same public product modulo 2h. -/
theorem candidate_product {h a b : ℕ} (four : 4∣h) (ao : Odd a) (bo : Odd b) (g t : Bool) :
    product (candidate h a b g t)%(2*h)=(a*b+h*g.toNat)%(2*h) := by
  rw [expansion four ao bo]
  simp

/-- The two candidate prefix answers differ exactly under this explicit gate. -/
theorem separation {h a b : ℕ} (pos : 0<h) (four : 4∣h) (ao : Odd a) (bo : Odd b) (g : Bool) :
    signature h (candidate h a b g false) ≠ signature h (candidate h a b g true) ↔
      ((a+b)/2)%2 ≠ g.toNat := by
  unfold signature
  simp only [expansion four ao bo,Nat.add_mul_div_left _ _ (by omega : 0<2*h)]
  obtain ⟨k,kh⟩ := four
  have oa := Nat.odd_iff.mp ao
  have ob := Nat.odd_iff.mp bo
  cases g <;> simp [carry] <;> omega

private theorem one_lift (n : ℕ) {h : ℕ} (pos : 0<h) :
    ∃ t : Bool, n%(2*h)=lift h (n%h) t := by
  let z := n%(2*h)
  have low : z<2*h := Nat.mod_lt _ (by omega)
  have re : z%h=n%h := Nat.mod_mod_of_dvd _ (dvd_mul_left h 2)
  have base := Nat.mod_add_div z h
  have bound : z/h<2 := (Nat.div_lt_iff_lt_mul pos).mpr low
  have nonneg : 0≤z/h := Nat.zero_le _
  rcases (show z/h=0 ∨ z/h=1 by omega) with e|e
  · exact ⟨false,by simp [lift,←re]; simpa [e,z] using base.symm⟩
  · exact ⟨true,by simp [lift,←re]; simpa [e,z] using base.symm⟩

private theorem true_pair (p q : ℕ) {h : ℕ} (pos : 0<h) :
    ∃ g t : Bool, candidate h (p%h) (q%h) g t=(p%(2*h),q%(2*h)) := by
  obtain ⟨e,pe⟩ := one_lift p pos
  obtain ⟨f,qf⟩ := one_lift q pos
  refine ⟨e ^^ f,e,?_⟩
  cases e <;> cases f <;> simp_all [candidate]

/-- Read the XOR from the public product and supplied lower factor residues. -/
def publicXor (n h a b : ℕ) := decide (n%(2*h)≠(a*b)%(2*h))

private theorem shifted_ne (c : ℕ) {h : ℕ} (pos : 0<h) :
    (c+h)%(2*h)≠c%(2*h) := by
  intro same
  have rel : c+h ≡ c+0 [MOD 2*h] := by simpa only [add_zero] using same
  have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' c rel)
  have := Nat.le_of_dvd pos dvd
  omega

private theorem odd_rem {x h : ℕ} (o : Odd x) (four : 4∣h) : Odd (x%h) := by
  rw [Nat.odd_iff,Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 2∣4) four)]
  exact Nat.odd_iff.mp o

/-- Product and Jacobi reading describe one of the two lift assignments,
with the XOR fixed before the character is read. -/
theorem observations {p q h : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (pos : 0<h) (four : 4∣h) :
    let g := publicXor (p*q) h (p%h) (q%h)
    ∃ t : Bool, candidate h (p%h) (q%h) g t=(p%(2*h),q%(2*h)) ∧
      (characterSum (p*q) (p*q/(2*h)):ZMod 2)=signature h (candidate h (p%h) (q%h) g t) := by
  dsimp only
  obtain ⟨g,t,eq⟩ := true_pair p q pos
  have ap := odd_rem po four
  have bp := odd_rem qo four
  have prodEq : (p*q)%(2*h)=product (candidate h (p%h) (q%h) g t)%(2*h) := by
    rw [eq,product]
    exact Nat.mul_mod ..
  rw [candidate_product four ap bp] at prodEq
  have public : publicXor (p*q) h (p%h) (q%h)=g := by
    cases g <;> simp [publicXor,prodEq,shifted_ne _ pos]
  refine ⟨t,by rw [public]; exact eq,?_⟩
  rw [public,eq,prefix_bit pp qp ne po qo (by omega) (dvd_mul_right 2 h),signature,product]
  simp

private def sorted (z : ℕ×ℕ) := (min z.1 z.2,max z.1 z.2)

/-- Compare the observed parity with the first candidate. -/
def read (n h a b : ℕ) (parity : ZMod 2) : ℕ×ℕ :=
  let g := publicXor n h a b
  let z := candidate h a b g false
  sorted (if parity.val=signature h z then z else candidate h a b g true)

private theorem signature_val (h : ℕ) (x : ℕ×ℕ) :
    (signature h x:ZMod 2).val=signature h x := by simp [signature,ZMod.val_natCast]

/-- Whenever the gate is open, one prescribed prefix determines the
unordered lifts. A common lower class is always sufficient, even when
the candidate assignments only differ by interchange. -/
theorem read_correct {p q h : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (pos : 0<h) (four : 4∣h)
    (gate : (((p%h+q%h)/2)%2 ≠ (publicXor (p*q) h (p%h) (q%h)).toNat) ∨ p%h=q%h) :
    read (p*q) h (p%h) (q%h) (characterSum (p*q) (p*q/(2*h))) =
      (min (p%(2*h)) (q%(2*h)),max (p%(2*h)) (q%(2*h))) := by
  let g := publicXor (p*q) h (p%h) (q%h)
  obtain ⟨t,eq,obs⟩ := observations pp qp ne po qo pos four
  change candidate h (p%h) (q%h) g t=_ at eq
  change _=(signature h (candidate h (p%h) (q%h) g t):ZMod 2) at obs
  change _=sorted (p%(2*h),q%(2*h))
  rw [←eq,obs]
  unfold read
  change sorted (if (signature h (candidate h (p%h) (q%h) g t):ZMod 2).val=
    signature h (candidate h (p%h) (q%h) g false) then candidate h (p%h) (q%h) g false
    else candidate h (p%h) (q%h) g true)=sorted (candidate h (p%h) (q%h) g t)
  rw [signature_val]
  cases t
  · simp
  · by_cases openGate : ((p%h+q%h)/2)%2≠g.toNat
    · have sep := (separation pos four (odd_rem po four) (odd_rem qo four) g).2 openGate
      rw [if_neg sep.symm]
    · obtain common := gate.resolve_left openGate
      have ao := Nat.odd_iff.mp (odd_rem po four)
      have g1 : g=true := by cases gt : g <;> simp_all; omega
      rw [common,g1]
      split <;> simp [sorted,candidate,min_comm,max_comm]

/-- For a common lift the parity is simply the indicated bit of its square. -/
theorem common_signature {p q h b : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (pos : 0<h) (pb : p%(2*h)=b) (qb : q%(2*h)=b) :
    (characterSum (p*q) (p*q/(2*h)):ZMod 2)=((b^2/(2*h):ℕ):ZMod 2) := by
  rw [prefix_bit pp qp ne po qo (by omega) (dvd_mul_right 2 h),pb,qb,pow_two]

/-- A general proper fractional interval, evaluated on one pair of
ordinary representatives modulo m. All operations before the final
subtractions are Euclidean divisions of natural numbers. -/
noncomputable def scaledScore (m j : ℕ) (z : ℕ×ℕ) : ZMod 2 :=
  ((j*(z.1*z.2)/m:ℕ):ZMod 2)-((j*z.1/m:ℕ):ZMod 2)-((j*z.2/m:ℕ):ZMod 2)

private theorem cast_even {m : ℕ} (even : 2∣m) : (m:ZMod 2)=0 := by
  simpa using (ZMod.natCast_eq_natCast_iff m 0 2).mpr (Nat.modEq_zero_iff_dvd.mpr even)

/-- Only the two representatives modulo m affect the parity through jN/m.
The restriction j<m keeps the counting interval shorter than the period. -/
theorem scaled_prefix {p q m j : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : Odd p) (qo : Odd q) (short : j<m) (even : 2∣m) :
    (characterSum (p*q) (j*(p*q)/m):ZMod 2)=scaledScore m j (p%m,q%m) := by
  let a := p%m
  let b := q%m
  let u := p/m
  let v := q/m
  have mp : 0<m := by omega
  have pe : p=a+m*u := (Nat.mod_add_div p m).symm
  have qe : q=b+m*v := (Nat.mod_add_div q m).symm
  have ma := cast_even even
  have pa : (a:ZMod 2)=1 := by rw [←odd_cast po,pe]; push_cast; rw [ma]; ring
  have qa : (b:ZMod 2)=1 := by rw [←odd_cast qo,qe]; push_cast; rw [ma]; ring
  have mult : j*(p*q)/m=j*(a*b)/m+j*(u*b+v*a+m*u*v) := by
    have e : j*(p*q)=j*(a*b)+m*(j*(u*b+v*a+m*u*v)) := by
      conv_lhs => rw [pe,qe]
      ring
    rw [e,Nat.add_mul_div_left _ _ mp]
  have factors (s A U : ℕ) (eq : s=A+m*U) : j*s/m=j*A/m+j*U := by
    have e : j*s=j*A+m*(j*U) := by rw [eq]; ring
    rw [e,Nat.add_mul_div_left _ _ mp]
  have d : j*(p*q)/m<p*q := (Nat.div_lt_iff_lt_mul mp).mpr
    (by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_right short (Nat.mul_pos pp.pos qp.pos))
  have eq := JacobiEighthParity.parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) (j*(p*q)/m)
  rw [FractionalNonunitPrefix.count_to pp qp ne _ d] at eq
  have lp : j*(p*q)/m/p=j*q/m := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm m p,←Nat.div_div_eq_div_mul]
    rw [show j*(p*q)=p*(j*q) by ring,Nat.mul_div_cancel_left _ pp.pos]
  have lq : j*(p*q)/m/q=j*p/m := by
    rw [Nat.div_div_eq_div_mul,Nat.mul_comm m q,←Nat.div_div_eq_div_mul]
    rw [←Nat.mul_assoc,Nat.mul_div_cancel _ qp.pos]
  rw [lp,lq,factors _ _ _ pe,factors _ _ _ qe] at eq
  conv_rhs at eq => rw [mult]
  push_cast at eq
  simp only [pa,qa,ma,mul_one,zero_mul,add_zero] at eq
  change _=((j*(a*b)/m:ℕ):ZMod 2)-((j*a/m:ℕ):ZMod 2)-((j*b/m:ℕ):ZMod 2)
  linear_combination eq

/-- The half containing ja modulo 2h. -/
def half (h j a : ℕ) := (j*a/h)%2

private theorem half_step (v : ℕ) {h : ℕ} (hp : 0<h) :
    (v+h)/(2*h)=v/(2*h)+(v/h)%2 := by
  rw [Nat.mul_comm 2 h,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,Nat.add_div_right _ hp]
  omega

private theorem factor_shift {h j : ℕ} (hp : 0<h) (odd : Odd j) (a : ℕ) (e : Bool) :
    j*lift h a e/(2*h)=j*a/(2*h)+e.toNat*(j/2+half h j a) := by
  cases e
  · simp [lift]
  · obtain ⟨k,eq⟩ := odd
    have numer : j*(a+h)=j*a+h+(2*h)*k := by rw [eq]; ring
    simp only [lift,Bool.toNat_true,mul_one,one_mul,numer,Nat.add_mul_div_left _ _ (by omega : 0<2*h),half_step _ hp,half]
    omega

private theorem split_score {h j a b : ℕ} (hp : 0<h) (four : 4∣h) (jo : Odd j)
    (ao : Odd a) (bo : Odd b) (g t : Bool) :
    scaledScore (2*h) j (candidate h a b g t) =
      ((j*(a*b+h*g.toNat)/(2*h):ℕ):ZMod 2)-((j*a/(2*h):ℕ):ZMod 2)-((j*b/(2*h):ℕ):ZMod 2)
      +(carry h a b g t:ZMod 2)
      -(t.toNat:ZMod 2)*((j/2+half h j a:ℕ):ZMod 2)
      -((t ^^ g).toNat:ZMod 2)*((j/2+half h j b:ℕ):ZMod 2) := by
  let c := candidate h a b g t
  have e : j*product c=j*(a*b+h*g.toNat)+(2*h)*(j*carry h a b g t) := by
    rw [show product c=_ from expansion four ao bo g t]
    ring
  change ((j*product c/(2*h):ℕ):ZMod 2)-((j*lift h a t/(2*h):ℕ):ZMod 2)-
    ((j*lift h b (t ^^ g)/(2*h):ℕ):ZMod 2)=_
  rw [e,Nat.add_mul_div_left _ _ (by omega : 0<2*h),factor_shift hp jo,factor_shift hp jo]
  push_cast
  rw [odd_cast jo]
  ring

/-- For an odd numerator, the change in discrimination from numerator one
is exactly the difference of the two half indicators. -/
theorem multiplier_difference {h j a b : ℕ} (hp : 0<h) (four : 4∣h) (jo : Odd j)
    (ao : Odd a) (bo : Odd b) (g : Bool) :
    scaledScore (2*h) j (candidate h a b g true)-scaledScore (2*h) j (candidate h a b g false) =
      (carry h a b g true:ZMod 2)-(carry h a b g false:ZMod 2)
      +(half h j a:ZMod 2)+(half h j b:ZMod 2) := by
  simp only [split_score hp four jo ao bo]
  cases g <;> simp only [Bool.true_xor,Bool.false_xor,Bool.not_false,Bool.not_true,
    Bool.toNat_true,Bool.toNat_false,Nat.cast_zero,Nat.cast_one,Nat.cast_add,one_mul,zero_mul]
  all_goals simp only [sub_eq_add_neg,CharTwo.neg_eq]
  all_goals abel_nf
  all_goals simp [CharTwo.two_eq_zero]

/-- Complementary odd residues always land in the same half after odd
multiplication. The two nonzero remainders sum to h. -/
theorem complementary_halves {h j a b : ℕ} (pos : 0<h) (four : 4∣h)
    (jo : Odd j) (ao : Odd a) (sum : a+b=h) : half h j a=half h j b := by
  have sumJ : j*a+j*b=j*h := by rw [←Nat.mul_add,sum]
  have rem (x : ℕ) : x%h<h := Nat.mod_lt _ pos
  have nz : (j*a)%h≠0 := by
    intro z
    have eq := Nat.mod_mod_of_dvd (j*a) (dvd_trans (by decide : 2∣4) four)
    rw [z] at eq
    have odd := Nat.odd_iff.mp (jo.mul ao)
    omega
  have zero : ((j*a)%h+(j*b)%h)%h=0 := by
    rw [←Nat.add_mod,sumJ,Nat.mul_mod_left]
  have equal : (j*a)%h+(j*b)%h=h := by
    have la := rem (j*a)
    have lb := rem (j*b)
    by_cases less : (j*a)%h+(j*b)%h<h
    · rw [Nat.mod_eq_of_lt less] at zero
      omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at zero
      omega
  have pe := Nat.mod_add_div (j*a) h
  have qe := Nat.mod_add_div (j*b) h
  have prod : h*((j*a)/h+(j*b)/h+1)=h*j := by nlinarith only [pe,qe,equal,sumJ]
  have divs := Nat.eq_of_mul_eq_mul_left pos prod
  have odd := Nat.odd_iff.mp jo
  unfold half
  omega

/-- No odd numerator at this denominator separates the common-bit lifts of
complementary lower residues. -/
theorem complementary_collision {h j a b : ℕ} (hp : 0<h) (four : 4∣h) (jo : Odd j)
    (ao : Odd a) (bo : Odd b) (sum : a+b=h) :
    scaledScore (2*h) j (candidate h a b false true)=scaledScore (2*h) j (candidate h a b false false) := by
  apply sub_eq_zero.mp
  rw [multiplier_difference hp four jo ao bo,complementary_halves hp four jo ao sum]
  have d : (a+b+h)/2=h := by omega
  simp [carry,d,cast_even (dvd_trans (by decide : 2∣4) four),CharTwo.add_self_eq_zero]

/-- All four common residues modulo eight give opposite one-sixteenth
prefix parities for their two common lifts. -/
theorem sixteenth_diagonal :
    [(1,0,1),(3,0,1),(5,1,0),(7,1,0)].all (fun z =>
      signature 8 (z.1,z.1)==z.2.1 && signature 8 (z.1+8,z.1+8)==z.2.2)=true := by
  decide +kernel

private theorem squared_difference {a b t c : ℕ} (ao : Odd a) (bo : Odd b)
    (same : a≡b [MOD 4]) (co : Odd c) (start : a=b+2^t*c) (s : ℕ) :
    ∃ d : ℕ, Odd d ∧ a^(2^s)=b^(2^s)+2^(t+s)*d := by
  induction s with
  | zero => exact ⟨c,co,by simpa using start⟩
  | succ s ih =>
    obtain ⟨d,od,e⟩ := ih
    let A := a^(2^s)
    let B := b^(2^s)
    have congr : A%4=B%4 := same.pow _
    have oa : A%2=1 := Nat.odd_iff.mp ao.pow
    have ob : B%2=1 := Nat.odd_iff.mp bo.pow
    have halfOdd : Odd ((A+B)/2) := Nat.odd_iff.mpr (by omega)
    have split : A+B=2*((A+B)/2) := by omega
    have plus : A=B+2^(t+s)*d := e
    have eq : A^2=B^2+(2^(t+s)*d)*(A+B) := by rw [plus]; ring
    rw [split] at eq
    refine ⟨d*((A+B)/2),od.mul halfOdd,?_⟩
    rw [pow_succ 2 s,pow_mul,pow_mul,show t+(s+1)=t+s+1 by omega,pow_succ]
    change A^2=B^2+_*(d*_)
    rw [eq]
    ring

private theorem half_congr {h x y : ℕ} (eq : x≡y [MOD 2*h]) :
    x/h%2=y/h%2 := by
  rw [←Nat.mod_mul_left_div_self x,←Nat.mod_mul_left_div_self y,show x%(2*h)=y%(2*h) from eq]

/-- Bisect between different endpoint values, retaining one cached value.
Each recursion level evaluates F once, even for a nonmonotone F. -/
def bisect (F : ℕ → ℕ) (start value : ℕ) : ℕ → ℕ
  | 0 => start
  | s+1 =>
    let mid := start+2^s
    let atMid := F mid
    if atMid=value then bisect F mid atMid s else bisect F start value s

theorem bisect_correct (F : ℕ → ℕ) (start s : ℕ) (diff : F start≠F (start+2^s)) :
    let i := bisect F start (F start) s
    start ≤ i ∧ i < start + 2^s ∧ F i ≠ F (i+1) := by
  induction s generalizing start with
  | zero => simpa [bisect] using diff
  | succ s ih =>
    dsimp only [bisect]
    by_cases eq : F (start+2^s)=F start
    · rw [if_pos eq]
      have last : start+2^s+2^s=start+2^(s+1) := by rw [pow_succ]; omega
      have sub := ih (start+2^s) (fun bad => diff (eq.symm.trans (last ▸ bad)))
      exact ⟨by omega,by simpa [last] using sub.2.1,sub.2.2⟩
    · rw [if_neg eq]
      have sub := ih start (Ne.symm eq)
      rw [pow_succ]
      exact ⟨sub.1,by omega,sub.2.2⟩

private theorem cross_ordered {k a b : ℕ} (bl : b<a) (hi : a<2^k)
    (ao : Odd a) (bo : Odd b) (same : a≡b [MOD 4]) :
    ∃ j<2*2^k, Odd j ∧ half (2^k) j a≠half (2^k) j b := by
  let h := 2^k
  have hp : 0<h := by dsimp [h]; positivity
  obtain ⟨t,c,co,twos⟩ := Nat.exists_eq_two_pow_mul_odd (show a-b≠0 by omega)
  have cpos : 0<c := by obtain ⟨r,hr⟩ := co; omega
  have tl : t≤k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((Nat.le_mul_of_pos_right _ cpos).trans (by omega : 2^t*c ≤ 2^k))
  let e := 2^(k-t)
  obtain ⟨d,od,eq⟩ := squared_difference ao bo same co (by omega : a=b+2^t*c) (k-t)
  rw [show t+(k-t)=k by omega] at eq
  change a^e=b^e+h*d at eq
  obtain ⟨u,hu⟩ := od
  have endRel : a^e ≡ b^e+h [MOD 2*h] := by
    rw [eq,hu,show b^e+h*(2*u+1)=(b^e+h)+(2*h)*u by ring]
    simp [Nat.ModEq]
  have ends : (a^e)/h%2≠(b^e)/h%2 := by
    rw [half_congr endRel,Nat.add_div_right _ hp]
    omega
  let F (i : ℕ) := (a^(e-i)*b^i)/h%2
  have change : F 0≠F e := by simpa [F] using ends
  let i := bisect F 0 (F 0) (k-t)
  have located := bisect_correct F 0 (k-t) (by simpa [e] using change)
  have il : i<e := by simpa [i,e] using located.2.1
  have diff : F i≠F (i+1) := located.2.2
  let z := a^(e-(i+1))*b^i
  have l : z*a=a^(e-i)*b^i := by
    rw [show e-i=(e-(i+1))+1 by omega,pow_succ]; dsimp [z]; ring
  have r : z*b=a^(e-(i+1))*b^(i+1) := by dsimp [z]; rw [pow_succ]; ring
  have odd : Odd z := Odd.mul ao.pow bo.pow
  have even : 2∣2*h := dvd_mul_right 2 h
  have modOdd : Odd (z%(2*h)) := Nat.odd_iff.mpr
    (by rw [Nat.mod_mod_of_dvd _ even]; exact Nat.odd_iff.mp odd)
  refine ⟨z%(2*h),Nat.mod_lt _ (by omega),modOdd,?_⟩
  rw [half,half,half_congr ((Nat.mod_modEq z (2*h)).mul_right a),
    half_congr ((Nat.mod_modEq z (2*h)).mul_right b),l,r]
  exact diff

private theorem cross_same {k a b : ℕ} (ne : a≠b) (al : a<2^k) (bl : b<2^k)
    (ao : Odd a) (bo : Odd b) (same : a≡b [MOD 4]) :
    ∃ j<2*2^k, Odd j ∧ half (2^k) j a≠half (2^k) j b := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨j,jl,jo,diff⟩ := cross_ordered lt bl bo ao same.symm
    exact ⟨j,jl,jo,diff.symm⟩
  · exact cross_ordered gt al ao bo same

/-- A separating odd multiplier for the two half indicators exists for every
distinct, noncomplementary dyadic pair. In the equal-mod-four case the
interpolation a^(E−i)b^i starts and ends in opposite halves. A binary search
between opposite endpoint values finds the needed adjacent change. -/
theorem separating_multiplier {k a b : ℕ} (depth : 2≤k) (ne : a≠b) (comp : a+b≠2^k)
    (al : a<2^k) (bl : b<2^k) (ao : Odd a) (bo : Odd b) :
    ∃ j<2*2^k, Odd j ∧ half (2^k) j a≠half (2^k) j b := by
  by_cases same : a≡b [MOD 4]
  · exact cross_same ne al bl ao bo same
  have four : 4∣2^k := pow_dvd_pow 2 depth
  have ea := Nat.odd_iff.mp ao
  have eb := Nat.odd_iff.mp bo
  have hp : 0<2^k := by positivity
  change ¬a%4=b%4 at same
  let c := 2^k-b
  have oddC : Odd c := Nat.odd_iff.mpr (by dsimp [c]; omega)
  have congr : a≡c [MOD 4] := by change a%4=(2^k-b)%4; omega
  obtain ⟨j,jl,jo,diff⟩ := cross_same (by dsimp [c]; omega : a≠c) al
    (by dsimp [c]; omega) ao oddC congr
  have csum : b+c=2^k := by dsimp [c]; omega
  exact ⟨j,jl,jo,by rw [complementary_halves hp four jo bo csum]; exact diff⟩

/-- Whenever numerator one misses a pair of genuinely distinct,
noncomplementary lower residues, some proper odd numerator separates the
two lifts. This is a choice from the supplied residues alone. -/
theorem rescue {k a b : ℕ} (depth : 2≤k) (ne : a≠b) (comp : a+b≠2^k)
    (al : a<2^k) (bl : b<2^k) (ao : Odd a) (bo : Odd b) (g : Bool)
    (miss : scaledScore (2*2^k) 1 (candidate (2^k) a b g true)=
      scaledScore (2*2^k) 1 (candidate (2^k) a b g false)) :
    ∃ j<2*2^k, Odd j ∧ scaledScore (2*2^k) j (candidate (2^k) a b g true)≠
      scaledScore (2*2^k) j (candidate (2^k) a b g false) := by
  have hp : 0<2^k := by positivity
  have four : 4∣2^k := pow_dvd_pow 2 depth
  have base := multiplier_difference hp four (by decide : Odd 1) ao bo g
  rw [miss,sub_self] at base
  simp only [half,one_mul,Nat.div_eq_of_lt al,Nat.div_eq_of_lt bl,Nat.zero_mod,Nat.cast_zero,
    add_zero] at base
  obtain ⟨j,js,jo,diff⟩ := separating_multiplier depth ne comp al bl ao bo
  refine ⟨j,js,jo,fun same => ?_⟩
  have eq := multiplier_difference hp four jo ao bo g
  rw [same,sub_self,←base,zero_add] at eq
  have cast : (half (2^k) j a:ZMod 2)=(half (2^k) j b:ZMod 2) :=
    sub_eq_zero.mp (by simpa only [CharTwo.sub_eq_add] using eq.symm)
  have parts := (ZMod.natCast_eq_natCast_iff ..).mp cast
  exact diff (by simpa [half,Nat.ModEq] using parts)

/-- Numerical controls where the first multiplier collides and the third
separates, and where every proper odd multiplier collides. -/
theorem multiplier_controls :
    (∀ n ∈ [323,451], n%128=67) ∧
    scaledScore 16 1 (1,3)=scaledScore 16 1 (9,11) ∧
    scaledScore 16 3 (1,3)≠scaledScore 16 3 (9,11) ∧
    (∀ j : Fin 16, j.val%2=1 → scaledScore 16 j.val (1,7)=scaledScore 16 j.val (9,15)) := by
  decide +kernel

/-- These collisions and separating parity values occur on actual products
of distinct odd primes, for every odd numerator in the complementary pair. -/
theorem prime_controls :
    (characterSum 323 (3*323/16):ZMod 2)=0 ∧
    (characterSum 451 (3*451/16):ZMod 2)=1 ∧
    (∀ j : Fin 16, j.val%2=1 →
      (characterSum 119 (j.val*119/16):ZMod 2)=(characterSum 1271 (j.val*1271/16):ZMod 2)) := by
  have A := scaled_prefix (p:=17) (q:=19) (m:=16) (j:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have B := scaled_prefix (p:=41) (q:=11) (m:=16) (j:=3) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨A.trans (by decide +kernel),B.trans (by decide +kernel),?_⟩
  intro j odd
  have C := scaled_prefix (p:=17) (q:=7) (m:=16) (j:=j.val) (by decide) (by decide) (by decide)
    (by decide) (by decide) j.isLt (by decide)
  have D := scaled_prefix (p:=41) (q:=31) (m:=16) (j:=j.val) (by decide) (by decide) (by decide)
    (by decide) (by decide) j.isLt (by decide)
  exact C.trans ((multiplier_controls.2.2.2 j odd).trans D.symm)

set_option exponentiation.threshold 4096 in
/-- Even the first numerator uses at least this many terms in a literal
sixteenth-prefix reading at 2048 bits. -/
theorem sixteenth_length {N : ℕ} (wide : 2^2047≤N) : 2^2043≤N/16 :=
  (Nat.le_div_iff_mul_le (by decide : 0<16)).mpr ((by decide +kernel : 2^2043*16=2^2047) ▸ wide)

end PrimeFactors.JacobiResidueLift
