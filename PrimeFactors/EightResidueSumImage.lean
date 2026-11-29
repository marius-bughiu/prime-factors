import PrimeFactors.EightResidueSumPrecision
import PrimeFactors.DyadicClueSquareBranch

/-! # All higher sum residues inside fixed factor classes modulo eight

A candidate is a pair of integer representatives at the requested power of
two. Their sum is set equal to the proposed representative. The regular
branches lift a root by one bit at each step. The six-bit branch is governed
by the square of a translated coordinate computed without lifting a square
root of the product. The general full classes and the count about such a
lifted root appear in `DyadicClueFullSumClass` and `DyadicClueSquareBranch`.
-/

namespace PrimeFactors.EightResidueSumImage
open EightResidueSumPrecision

/-- Integer representatives of two prescribed residue classes whose product
matches the observed modulus and whose sum equals the proposed integer. -/
def Attainable (k : ℕ) (N a b s : ℤ) : Prop :=
  ∃ x y : ℤ, x≡a [ZMOD 8] ∧ y≡b [ZMOD 8] ∧ x*y≡N [ZMOD (2:ℤ)^k] ∧ x+y=s

private def poly (A B C t : ℤ) : ℤ := A*t^2+B*t+C

private theorem parameterize {k : ℕ} {N a b s : ℤ} (compatible : s≡a+b [ZMOD 8]) :
    Attainable k N a b s ↔ ∃ t : ℤ, (2:ℤ)^k ∣ (a+8*t)^2-s*(a+8*t)+N := by
  constructor
  · rintro ⟨x,y,hx,_,prod,sum⟩
    obtain ⟨t,et⟩ := Int.modEq_iff_dvd.mp hx.symm
    have ex : x=a+8*t := by omega
    refine ⟨t,?_⟩
    rw [←ex,←sum,show x^2-(x+y)*x+N = N-x*y by ring]
    exact Int.modEq_iff_dvd.mp prod
  · rintro ⟨t,ht⟩
    let x := a+8*t
    have hx : x≡a [ZMOD 8] := by change (a+8*t)%8=a%8; omega
    have hy := compatible.sub hx
    refine ⟨x,s-x,hx,by simpa using hy,?_,by ring⟩
    apply Int.modEq_iff_dvd.mpr
    convert ht using 1
    dsimp [x]
    ring

/-- A root with odd derivative can be lifted by retaining t or adding 2^k.
The constant and all coefficients are arbitrary integers. -/
private theorem lift_root (A B C : ℤ) (odd : B%2=1) (base : ∃ t, (2:ℤ)∣poly A B C t) :
    ∀ k : ℕ, ∃ t : ℤ, (2:ℤ)^k ∣ poly A B C t := by
  have levels (j : ℕ) : ∃ t : ℤ, (2:ℤ)^(j+1) ∣ poly A B C t := by
    induction j with
    | zero => simpa using base
    | succ j ih =>
      obtain ⟨t,w,hw⟩ := ih
      let d := (2:ℤ)^(j+1)
      change poly A B C t = d*w at hw
      have even_d : d = 2*((2:ℤ)^j) := by simp [d,pow_succ,mul_comm]
      change ∃ t : ℤ, d*2 ∣ poly A B C t
      by_cases ev : 2∣w
      · obtain ⟨v,rfl⟩ := ev
        exact ⟨t,v,by rw [hw]; ring⟩
      · have parity : 2∣w+B := by omega
        obtain ⟨v,hv⟩ := parity
        refine ⟨t+d, v + A*t + A*(2:ℤ)^j,?_⟩
        unfold poly at hw ⊢
        linear_combination hw + d*hv + A*d*even_d
  intro k
  cases k with
  | zero => exact ⟨0,by simp⟩
  | succ j => exact levels j

private theorem linear_base (A B C : ℤ) (ea : 2∣A) (odd : B%2=1) :
    ∃ t, (2:ℤ)∣poly A B C t := by
  obtain ⟨a,rfl⟩ := ea
  obtain ⟨b,hb⟩ : 2∣B-1 := by omega
  exact ⟨-C,a*C^2-b*C,by unfold poly; linear_combination (-C)*hb⟩

private theorem linear_branch {p q v d A : ℤ} {m k : ℕ} (odd : d%2=1)
    (ea : 2∣A) (diff : p-q = d*(m:ℤ)) (scale : A*(m:ℤ)=8) :
    Attainable k (p*q) p q (p+q+8*(m:ℤ)*v) := by
  have compatible : p+q+8*(m:ℤ)*v ≡ p+q [ZMOD 8] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-(m:ℤ)*v,by ring⟩
  apply (parameterize compatible).mpr
  have odd' : (d-8*v)%2=1 := by omega
  obtain ⟨t,w,eq⟩ := lift_root A (d-8*v) (-p*v) odd'
    (linear_base A (d-8*v) (-p*v) ea odd') k
  refine ⟨t,8*(m:ℤ)*w,?_⟩
  unfold poly at eq
  linear_combination (8*(m:ℤ))*eq + 8*t*diff - 8*t^2*scale

/-- The two nonsingular branches fill every lift of the forced four or five bits. -/
theorem four_image {p q : ℕ} (po : p%2=1) (qo : q%2=1) (branch : bits p q=4)
    (k : ℕ) (v : ℤ) : Attainable k ((p:ℤ)*q) p q ((p:ℤ)+q+16*v) := by
  have ne : p%4≠q%4 := by unfold bits at branch; split_ifs at branch <;> omega
  let d := ((p:ℤ)-q)/2
  have odd : d%2=1 := by dsimp [d]; omega
  exact linear_branch (m:=2) (A:=4) odd (by decide) (by dsimp [d]; omega) (by decide)

theorem five_image {p q : ℕ} (branch : bits p q=5) (k : ℕ) (v : ℤ) :
    Attainable k ((p:ℤ)*q) p q ((p:ℤ)+q+32*v) := by
  have classes : p%4=q%4 ∧ p%8≠q%8 := by unfold bits at branch; split_ifs at branch <;> omega
  let d := ((p:ℤ)-q)/4
  have odd : d%2=1 := by dsimp [d]; omega
  exact linear_branch (m:=4) (A:=2) odd (by decide) (by dsimp [d]; omega) (by decide)

/-- The seven-bit branch also fills all lifts. At the reduced quadratic,
t=0 solves the equation modulo two and its derivative is odd. -/
theorem seven_image {p q : ℕ} (branch : bits p q=7) (k : ℕ) (v : ℤ) :
    Attainable k ((p:ℤ)*q) p q ((p:ℤ)+q+128*v) := by
  have classes : p%8=q%8 ∧ p%16≠q%16 := by unfold bits at branch; split_ifs at branch <;> omega
  let d := ((p:ℤ)-q)/8
  have diff : (p:ℤ)-q=8*d := by dsimp [d]; omega
  have odd : (d-16*v)%2=1 := by dsimp [d]; omega
  apply (parameterize (by change ((p:ℤ)+q+128*v)%8=(_+_)%8; omega)).mpr
  have base : ∃ t, (2:ℤ)∣poly 1 (d-16*v) (-2*p*v) t :=
    ⟨0,-(p:ℤ)*v,by unfold poly; ring⟩
  obtain ⟨t,w,eq⟩ := lift_root 1 (d-16*v) (-2*p*v) odd base k
  refine ⟨t,64*w,?_⟩
  unfold poly at eq
  linear_combination 64*eq + 8*t*diff

/-- For a six-bit candidate the two divisions yield C and E, computed
entirely from the supplied first class, product and proposed sum. -/
def center (a s : ℤ) := (2*a-s)/16
def errorTerm (N a s : ℤ) := (a^2-a*s+N)/64

/-- At depth k+6, the proposed sum is attainable precisely when C²−E
is a square modulo 2^k. Both integrality hypotheses are explicit. -/
theorem public_square {N a b s : ℤ} (compatible : s≡a+b [ZMOD 8])
    (center_div : 16∣2*a-s) (error_div : 64∣a^2-a*s+N) (k : ℕ) :
    Attainable (k+6) N a b s ↔
      IsSquare ((center a s^2-errorTerm N a s : ℤ) : ZMod (2^k)) := by
  have c : center a s*16=2*a-s := Int.ediv_mul_cancel center_div
  have e : errorTerm N a s*64=a^2-a*s+N := Int.ediv_mul_cancel error_div
  have factor (t : ℤ) :
      (a+8*t)^2-s*(a+8*t)+N = 64*((t+center a s)^2-(center a s^2-errorTerm N a s)) := by
    linear_combination (-8*t)*c-e
  have reduce (z : ℤ) : (2:ℤ)^(k+6)∣64*z ↔ (2:ℤ)^k∣z := by
    rw [pow_add,mul_comm ((2:ℤ)^k)]
    norm_num1
    constructor <;> rintro ⟨u,h⟩ <;> exact ⟨u,by linarith only [h]⟩
  rw [parameterize compatible]
  constructor
  · rintro ⟨t,ht⟩
    rw [factor,reduce] at ht
    refine ⟨((t+center a s:ℤ):ZMod (2^k)),?_⟩
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ((t+center a s)^2-(center a s^2-errorTerm N a s)) (2^k)).mpr
      (by exact_mod_cast ht)
    push_cast at eq ⊢
    linear_combination -eq
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    refine ⟨z-center a s,?_⟩
    rw [factor,reduce,sub_add_cancel]
    have eq : (((z^2-(center a s^2-errorTerm N a s):ℤ)):ZMod (2^k))=0 := by
      push_cast at hx ⊢
      linear_combination -hx
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2^k)).mp eq


/-- The square argument equals the discriminant after removing its fixed
factor 256. The dependence on the reference representative cancels. -/
theorem square_argument {N a s : ℤ} (cd : 16∣2*a-s) (ed : 64∣a^2-a*s+N) :
    center a s^2-errorTerm N a s = (s^2-4*N)/256 := by
  have c : center a s*16=2*a-s := Int.ediv_mul_cancel cd
  have e : errorTerm N a s*64=a^2-a*s+N := Int.ediv_mul_cancel ed
  have eq : s^2-4*N=256*(center a s^2-errorTerm N a s) := by
    linear_combination -(congrArg (fun t : ℤ => t^2) c) + 4*e
  rw [eq]
  omega

private theorem six_integral {p q : ℕ} (branch : bits p q=6) {s : ℤ}
    (low : s≡(p:ℤ)+q [ZMOD 64]) :
    let a : ℤ := (p%8:ℕ)
    16∣2*a-s ∧ 64∣a^2-a*s+(p:ℤ)*q := by
  let a : ℤ := (p%8:ℕ)
  have cls : p%16=q%16 := by unfold bits at branch; split_ifs at branch <;> omega
  obtain ⟨v,ev⟩ := Int.modEq_iff_dvd.mp low.symm
  have form : s=(p:ℤ)+q+64*v := by omega
  have ap : (8:ℤ)∣a-p := by dsimp [a]; omega
  have aq : (8:ℤ)∣a-q := by dsimp [a]; omega
  constructor
  · change 16∣2*a-s
    dsimp [a]
    omega
  · obtain ⟨h,eh⟩ := ap
    obtain ⟨i,ei⟩ := aq
    refine ⟨h*i-a*v,?_⟩
    change a^2-a*s+(p:ℤ)*q=64*(h*i-a*v)
    linear_combination (a-(q:ℤ))*eh+8*h*ei-a*form

/-- Specialization to an actual reference pair in the six-bit branch. The
center and error use only the low class a, N and the proposed s. -/
theorem six_image {p q : ℕ} (branch : bits p q=6) (k : ℕ) (v : ℤ) :
    let a : ℤ := (p%8:ℕ)
    let b : ℤ := (q%8:ℕ)
    let N := (p:ℤ)*q
    let s := (p:ℤ)+q+64*v
    Attainable (k+6) N a b s ↔ IsSquare ((center a s^2-errorTerm N a s:ℤ):ZMod (2^k)) := by
  let a : ℤ := (p%8:ℕ)
  let b : ℤ := (q%8:ℕ)
  have low : (p:ℤ)+q+64*v ≡ (p:ℤ)+q [ZMOD 64] := by
    change ((p:ℤ)+q+64*v)%64=((p:ℤ)+q)%64
    omega
  obtain ⟨cd,ed⟩ := six_integral branch low
  apply public_square _ cd ed
  change ((p:ℤ)+q+64*v)%8=(a+b)%8
  dsimp [a,b]
  omega

/-- Translating a compatible six-bit proposal by 64u maps the square
argument through a quadratic with odd linear and even quadratic coefficient. -/
private theorem translated {N a s : ℤ} (c : 16∣2*a-s) (e : 64∣a^2-a*s+N) (u : ℤ) :
    center a (s+64*u)^2 - errorTerm N a (s+64*u) =
      16*u^2 + (a-8*center a s)*u + (center a s^2-errorTerm N a s) := by
  have c0 : center a s*16=2*a-s := Int.ediv_mul_cancel c
  have e0 : errorTerm N a s*64=a^2-a*s+N := Int.ediv_mul_cancel e
  have c' : center a (s+64*u)=center a s-4*u := by
    unfold center
    omega
  have e' : errorTerm N a (s+64*u)=errorTerm N a s-a*u := by
    unfold errorTerm
    rw [show a^2-a*(s+64*u)+N=(a^2-a*s+N)-64*(a*u) by ring]
    omega
  rw [c',e']
  ring

private theorem quadratic_bijective (B C : ℤ) (odd : B%2=1) (k : ℕ) :
    Function.Bijective (fun x : ZMod (2^k) => 16*x^2+(B:ZMod (2^k))*x+C) := by
  have bOdd : Odd B := Int.odd_iff.mpr odd
  have prior := DyadicClueFullSumClass.quadratic_bijective (c:=B) (d:=16)
    bOdd (by decide) k
  have translatedMap := (Equiv.addRight (C:ZMod (2^k))).bijective.comp prior
  simpa only [Function.comp_def,Equiv.coe_addRight,Int.cast_ofNat,add_comm ((B:ZMod (2^k))*_) (16*_)] using translatedMap

/-- The finite suffixes attaining the observed product are in bijection with
the square residues k bits higher. Each suffix uses its canonical integer
representative while evaluating its proposed sum. -/
noncomputable def admissibleSuffixes (N a b s : ℤ) (k : ℕ) : Type :=
  {u : ZMod (2^k) // Attainable (k+6) N a b (s+64*(u.val:ℤ))}

theorem suffix_count {N a b s : ℤ} (odd : a%2=1) (compatible : s≡a+b [ZMOD 8])
    (c : 16∣2*a-s) (e : 64∣a^2-a*s+N) (k : ℕ) :
    Nat.card (admissibleSuffixes N a b s k) = Nat.card {w : ZMod (2^k) // IsSquare w} := by
  let B := a-8*center a s
  let C := center a s^2-errorTerm N a s
  let f := fun x : ZMod (2^k) => 16*x^2+(B:ZMod (2^k))*x+C
  have perm := quadratic_bijective B C (by dsimp [B]; omega) k
  have iff (u : ZMod (2^k)) :
      Attainable (k+6) N a b (s+64*(u.val:ℤ)) ↔ IsSquare (f u) := by
    have cmp : s+64*(u.val:ℤ) ≡ a+b [ZMOD 8] := by
      change (s+64*(u.val:ℤ))%8=(a+b)%8
      change s%8=(a+b)%8 at compatible
      omega
    have nc : 16∣2*a-(s+64*(u.val:ℤ)) := by omega
    have ne : 64∣a^2-a*(s+64*(u.val:ℤ))+N := by
      rw [show a^2-a*(s+64*(u.val:ℤ))+N = (a^2-a*s+N)-64*(a*(u.val:ℤ)) by ring]
      exact dvd_sub e (dvd_mul_right ..)
    rw [public_square cmp nc ne k,translated c e]
    simp [f,B,C]
  let equiv := Equiv.ofBijective f perm
  apply Nat.card_congr
  exact equiv.subtypeEquiv (fun u => iff u)

/-- Specializing the existing count of ordinary squares gives the exact
number of surviving suffixes for every depth k≥1. -/
theorem suffix_count_closed {N a b s : ℤ} (odd : a%2=1) (compatible : s≡a+b [ZMOD 8])
    (c : 16∣2*a-s) (e : 64∣a^2-a*s+N) {k : ℕ} (pos : 1≤k) :
    Nat.card (admissibleSuffixes N a b s k) = (2^k+(if k%2=0 then 8 else 10))/6 :=
  (suffix_count odd compatible c e k).trans (DyadicSquareValueCount.closed pos)

/-- With a compatible proposed sum, the two specified factor classes give
exactly the original one-class finite-depth predicate. -/
theorem prior_model {N a b s : ℤ} (comp : s≡a+b [ZMOD 8]) (k : ℕ) :
    Attainable k N a b s ↔ DyadicClueSquareBranch.AtLevel 3 k N a s := by
  constructor
  · rintro ⟨x,y,hx,_,prod,rfl⟩
    exact ⟨x,hx,by simpa using prod⟩
  · rintro ⟨x,hx,prod⟩
    exact ⟨x,s-x,hx,by simpa using comp.sub hx,prod,by ring⟩

/-- For N=17·97 the sum 114 is attainable, while 178 passes the same
six-bit test and fails the square test at depth eight. -/
theorem six_control : Attainable 8 1649 1 1 114 ∧ ¬Attainable 8 1649 1 1 178 := by
  constructor
  · exact ⟨17,97,by decide,by decide,by decide,by decide⟩
  · rw [show 8=2+6 by decide,public_square (by decide) (by decide) (by decide) 2]
    change ¬IsSquare (2:ZMod 4)
    decide +kernel


private theorem classes {a b r t N s : ℤ} {k : ℕ} (ac : a≡r [ZMOD 8]) (bc : b≡t [ZMOD 8]) :
    Attainable k N a b s ↔ Attainable k N r t s := by
  constructor
  · rintro ⟨x,y,hx,hy,prod,sm⟩
    exact ⟨x,y,hx.trans ac,hy.trans bc,prod,sm⟩
  · rintro ⟨x,y,hx,hy,prod,sm⟩
    exact ⟨x,y,hx.trans ac.symm,hy.trans bc.symm,prod,sm⟩

private theorem required {p q : ℕ} (po : p%2=1) (qo : q%2=1) {k : ℕ} {s : ℤ}
    (depth : bits p q≤k) (accept : Attainable k ((p:ℤ)*q) p q s) :
    s≡(p:ℤ)+q [ZMOD (2:ℤ)^(bits p q)] := by
  obtain ⟨x,y,hx,_,prod,rfl⟩ := accept
  let m : ℕ := 2^(bits p q)
  let rep := fun t : ℤ => (t:ZMod m).val
  have repr (t : ℤ) : (rep t:ℤ) ≡ t [ZMOD (m:ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    simp [rep]
  have low : 3≤bits p q := by unfold bits; split_ifs <;> decide
  have eight : (8:ℤ) ∣ (m:ℤ) := by exact_mod_cast (Nat.pow_dvd_pow 2 low)
  have factorClass : rep x ≡ p [MOD 8] := Int.natCast_modEq_iff.mp (((repr x).of_dvd eight).trans hx)
  have small : (m:ℤ)∣(2:ℤ)^k := by dsimp [m]; push_cast; exact pow_dvd_pow _ depth
  have eq := ((repr x).mul (repr y)).trans (prod.of_dvd small)
  have natProd : rep x*rep y ≡ p*q [MOD m] := Int.natCast_modEq_iff.mp (by push_cast; exact eq)
  have sum := Int.natCast_modEq_iff.mpr (agreement po qo factorClass natProd)
  push_cast at sum
  have r := ((repr x).add (repr y)).symm.trans (by simpa [m] using sum :
    (rep x:ℤ)+rep y ≡ (p:ℤ)+q [ZMOD (m:ℤ)])
  simpa [m] using r

/-- At every precision reaching the forced bits, an arbitrary proposed sum
in any regular branch passes exactly when those bits agree. -/
theorem regular_iff {p q : ℕ} (po : p%2=1) (qo : q%2=1) (regular : bits p q≠6)
    {k : ℕ} (depth : bits p q≤k) (s : ℤ) :
    Attainable k ((p:ℤ)*q) p q s ↔ s≡(p:ℤ)+q [ZMOD (2:ℤ)^(bits p q)] := by
  refine ⟨required po qo depth,?_⟩
  intro h
  obtain ⟨v,eq⟩ := Int.modEq_iff_dvd.mp h.symm
  have branches : bits p q=4 ∨ bits p q=5 ∨ bits p q=7 := by
    unfold bits at regular ⊢
    split_ifs at regular ⊢ <;> omega
  rcases branches with four | five | seven
  · rw [four] at eq
    exact (show s=(p:ℤ)+q+16*v by omega) ▸ four_image po qo four k v
  · rw [five] at eq
    exact (show s=(p:ℤ)+q+32*v by omega) ▸ five_image five k v
  · rw [seven] at eq
    exact (show s=(p:ℤ)+q+128*v by omega) ▸ seven_image seven k v

/-- In the six-bit branch, the forced class and the public square test
together characterize every proposed sum at the requested depth. -/
theorem singular_iff {p q : ℕ} (po : p%2=1) (qo : q%2=1) (branch : bits p q=6)
    (k : ℕ) (s : ℤ) :
    let a : ℤ := (p%8:ℕ)
    let b : ℤ := (q%8:ℕ)
    let N := (p:ℤ)*q
    Attainable (k+6) N a b s ↔ s≡(p:ℤ)+q [ZMOD 64] ∧
      IsSquare ((center a s^2-errorTerm N a s : ℤ):ZMod (2^k)) := by
  have agree (t : ℕ) : ((t%8:ℕ):ℤ)≡t [ZMOD 8] := Int.natCast_modEq_iff.mpr (Nat.mod_modEq ..)
  let a : ℤ := (p%8:ℕ)
  let b : ℤ := (q%8:ℕ)
  let N := (p:ℤ)*q
  have test (low : s≡(p:ℤ)+q [ZMOD 64]) : Attainable (k+6) N a b s ↔
      IsSquare ((center a s^2-errorTerm N a s : ℤ):ZMod (2^k)) := by
    obtain ⟨v,eq⟩ := Int.modEq_iff_dvd.mp low.symm
    have e : s=(p:ℤ)+q+64*v := by omega
    rw [e]
    exact six_image branch k v
  constructor
  · intro h
    have r := required po qo (by omega : bits p q≤k+6) ((classes (agree p) (agree q)).mp h)
    rw [branch] at r
    exact ⟨r,(test r).mp h⟩
  · rintro ⟨r,sq⟩
    exact (test r).mpr sq

/-- Once the forced six bits agree, the reduced discriminant alone decides
the remaining suffix; the factor classes enter only the preliminary congruence. -/
theorem discriminant_iff {p q : ℕ} (po : p%2=1) (qo : q%2=1) (branch : bits p q=6)
    (k : ℕ) (s : ℤ) :
    let N := (p:ℤ)*q
    Attainable (k+6) N (p%8:ℕ) (q%8:ℕ) s ↔ s≡(p:ℤ)+q [ZMOD 64] ∧
      IsSquare (((s^2-4*N)/256:ℤ):ZMod (2^k)) := by
  apply (singular_iff po qo branch k s).trans
  apply and_congr_right
  intro low
  obtain ⟨cd,ed⟩ := six_integral branch low
  rw [square_argument cd ed]

end PrimeFactors.EightResidueSumImage
