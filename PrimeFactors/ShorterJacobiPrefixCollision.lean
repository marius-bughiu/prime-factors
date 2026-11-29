import PrimeFactors.JacobiEighthParity
import PrimeFactors.LocalMidpointLanes
import PrimeFactors.WideResiduePrimeSupply
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Shorter dyadic Jacobi prefixes on the common-class branch

The factor quotients determine the parity of the character prefix by
inclusion-exclusion. For any denominator 2^k with k≥4, the same observed
parity and the same prescribed product suffix allow opposite answers for +2. -/

namespace PrimeFactors.ShorterJacobiPrefixCollision

open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout
open private PrimeFactors.SingleSquareSumModSixteen.square_local PrimeFactors.SingleSquareSumModSixteen.localBit
  from PrimeFactors.SingleSquareSumModSixteen

/-- A genuine product in a fixed product progression and an optional prime sample. -/
structure Row (W N : ℕ) (sample : ℕ → ℕ → Prop) where
  p : ℕ
  q : ℕ
  pp : p.Prime
  qp : q.Prime
  ne : p≠q
  prod : p*q ≡ N [MOD W]
  member : sample p q

/-- The first factor may occupy any odd class; its partner is set by the product. -/
def Supply (W N : ℕ) (sample : ℕ → ℕ → Prop) : Prop :=
  ∀ a : ℕ, Odd a → ∃ X : Row W N sample, X.p≡a [MOD W]

/-- The two hidden quotient low bits, added modulo two. -/
def factorBit (h p q : ℕ) := (p/h+q/h)%2

private def good (r : ℕ) : Prop := r%8=1 ∨ r%8=7

private theorem gate {p q : ℕ} (one : (p*q)%8=1) :
    p%8=q%8 ∧ p%2=1 ∧ q%2=1 := by
  let x : Fin 8 := ⟨p%8,Nat.mod_lt _ (by decide)⟩
  let y : Fin 8 := ⟨q%8,Nat.mod_lt _ (by decide)⟩
  have t : ∀ x y : Fin 8, (x.val*y.val)%8=1 → x.val=y.val ∧ x.val%2=1 ∧ y.val%2=1 := by
    decide +kernel
  rw [Nat.mul_mod] at one
  have := t x y one
  change p%8=q%8 ∧ p%8%2=1 ∧ q%8%2=1 at this
  omega

private theorem row_answer {W N : ℕ} {s} (X : Row W N s) (width : 8∣W) (one : N%8=1) :
    IsSquare (2:ZMod (X.p*X.q)) ↔ good X.p := by
  have eq : (X.p*X.q)%8=N%8 := X.prod.of_dvd width
  obtain ⟨same,po,qo⟩ := gate (eq.trans one)
  rw [PrimeFactors.DyadicSquareDecisionReadout.two_product X.pp X.qp X.ne (by omega) (by omega)]
  simp only [good,same,and_self]

private theorem row_negative {W N : ℕ} {s} (X : Row W N s) (width : 8∣W) (one : N%8=1) :
    IsSquare (-1:ZMod (X.p*X.q)) ↔ X.p%4≠3 := by
  have eight := (show (X.p*X.q)%8=N%8 from X.prod.of_dvd width).trans one
  obtain ⟨_,po,qo⟩ := gate eight
  have four : (X.p*X.q)%4=1 := by omega
  simpa only [SingleSquareSumModSixteen.SquareAnswer,SingleSquareSumModSixteen.radicand,
    PrimeFactors.SingleSquareSumModSixteen.localBit,four,if_true,Int.cast_neg,Int.cast_one,
    decide_eq_true_eq] using
    PrimeFactors.SingleSquareSumModSixteen.square_local X.pp X.qp X.ne (by omega) (by omega)

private theorem root {n e : ℕ} (one : n%8=1) :
    ∃ r : ℕ, r*r ≡ n [MOD 2^e] := by
  have eight : (8:ℤ) ∣ (n:ℤ)-1 := by omega
  have divides : (2:ℤ)^(min e 3) ∣ (n:ℤ)-1 :=
    (show (2:ℤ)^(min e 3) ∣ 2^3 from pow_dvd_pow _ (min_le_right ..)).trans eight
  obtain ⟨x,hx⟩ := LocalMidpointLanes.square_unit e divides
  refine ⟨x.natAbs,Int.natCast_modEq_iff.mp ?_⟩
  rw [Int.modEq_iff_dvd]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,←sq,Int.natAbs_sq] using hx

private theorem factor_bit_congr {h p q a b : ℕ}
    (pa : p≡a [MOD 2*h]) (qb : q≡b [MOD 2*h]) :
    factorBit h p q = factorBit h a b := by
  have left : p/h%2=a/h%2 := by
    rw [←Nat.mod_mul_left_div_self,←Nat.mod_mul_left_div_self]; exact congrArg (·/h) pa
  have right : q/h%2=b/h%2 := by
    rw [←Nat.mod_mul_left_div_self,←Nat.mod_mul_left_div_self]; exact congrArg (·/h) qb
  unfold factorBit
  omega

private theorem companion {W N t a b : ℕ} {s} (X : Row W N s)
    (sub : t∣W) (pa : X.p ≡ a [MOD W]) (unit : a.Coprime t) (prod : a*b≡N [MOD t]) :
    X.q≡b [MOD t] := by
  apply Nat.ModEq.cancel_left_of_coprime unit.symm
  exact (((pa.of_dvd sub).symm.mul_right X.q).trans (X.prod.of_dvd sub)).trans prod.symm

/-- Opposite +2 answers can share the factor-quotient bit for every fixed
dyadic product suffix of at least k+1 bits ending in 001. -/
theorem collision {e k N : ℕ} (depth : 4≤k) (room : k+1≤e) (one : N%8=1)
    {s} (supply : Supply (2^e) N s) :
    ∃ X Y : Row (2^e) N s, factorBit (2^k) X.p X.q = factorBit (2^k) Y.p Y.q ∧ X.p%4=Y.p%4 ∧
      (IsSquare (2:ZMod (X.p*X.q)) ↔ ¬IsSquare (2:ZMod (Y.p*Y.q))) := by
  classical
  let h := 2^(k-1)
  have hp : 0<h := by dsimp [h]; positivity
  have pow : 2^k=2*h := by
    rw [show k=(k-1)+1 by omega,pow_succ]; simp [h,mul_comm]
  have twice : 2^(k+1)=4*h := by rw [pow_succ,pow]; ring
  have base : 8∣h := pow_dvd_pow 2 (by omega : 3≤k-1)
  have width : 8∣2^e := pow_dvd_pow 2 (by omega : 3≤e)
  have short : 8∣2^(k+1) := pow_dvd_pow 2 (by omega : 3≤k+1)
  have sub := pow_dvd_pow 2 room
  obtain ⟨r,rr⟩ := root (e:=k+1) one
  have goodr := gate ((show (r*r)%8=N%8 from rr.of_dvd short).trans one)
  have ro := Nat.odd_iff.mpr goodr.2.1
  obtain ⟨A,ar⟩ := supply r ro
  have aq := companion A sub ar (ro.coprime_two_right.pow_right _) rr
  have am : 2^(k+1)=2*2^k := by rw [pow_succ,mul_comm]
  have az : factorBit (2^k) A.p A.q = 0 := by
    rw [factor_bit_congr (am ▸ ar.of_dvd sub) (am ▸ aq)]
    unfold factorBit; omega
  obtain ⟨v,hv⟩ := base
  have shifted : (r+h)*(r+3*h)≡N [MOD 2^(k+1)] := by
    apply Nat.ModEq.trans _ rr
    rw [twice]
    have expand : (r+h)*(r+3*h) = r*r+(4*h)*(r+6*v) := by rw [hv]; ring
    rw [expand]
    simp [Nat.ModEq]
  have ro' : Odd (r+h) := Nat.odd_iff.mpr (by omega)
  obtain ⟨B,br⟩ := supply (r+h) ro'
  have bq := companion B sub br (ro'.coprime_two_right.pow_right _) shifted
  have bz : factorBit (2^k) B.p B.q = 1 := by
    rw [factor_bit_congr (am ▸ br.of_dvd sub) (am ▸ bq)]
    unfold factorBit
    rw [show r+3*h=r+h+2^k by omega,Nat.add_div_right _ (by positivity)]
    omega
  obtain ⟨C,cr⟩ := supply (r+4) (Nat.odd_iff.mpr (by omega))
  have ar8 : A.p%8=r%8 := ar.of_dvd width
  have br8 : B.p%8=(r+h)%8 := br.of_dvd width
  have cr8 : C.p%8=(r+4)%8 := cr.of_dvd width
  have status : (good A.p ↔ good r) ∧ (good B.p ↔ good r) ∧ (good C.p ↔ ¬good r) := by
    unfold good; omega
  have cb := Nat.mod_lt (C.p/(2^k)+C.q/(2^k)) (by decide : 0<2)
  change factorBit (2^k) C.p C.q<2 at cb
  by_cases cz : factorBit (2^k) C.p C.q=0
  · refine ⟨A,C,az.trans cz.symm,by omega,?_⟩
    rw [row_answer A width one,row_answer C width one,status.1,status.2.2,not_not]
  · refine ⟨B,C,bz.trans (by omega),by omega,?_⟩
    rw [row_answer B width one,row_answer C width one,status.2.1,status.2.2,not_not]

/-- The product suffix, the parity of the actual shortened Jacobi prefix,
and even the square status of −1 agree. The square status of +2 differs. -/
abbrev Ambiguous (W N k : ℕ) (s : ℕ → ℕ → Prop) :=
  ∃ X Y : Row W N s,
    (JacobiEighthParity.characterSum (X.p*X.q) (X.p*X.q/2^k):ZMod 2) =
      (JacobiEighthParity.characterSum (Y.p*Y.q) (Y.p*Y.q/2^k):ZMod 2) ∧
    (IsSquare (-1:ZMod (X.p*X.q)) ↔ IsSquare (-1:ZMod (Y.p*Y.q))) ∧
    (IsSquare (2:ZMod (X.p*X.q)) ↔ ¬IsSquare (2:ZMod (Y.p*Y.q)))

theorem character_collision {e k N : ℕ} (depth : 4≤k) (room : k+1≤e) (one : N%8=1)
    {s} (supply : Supply (2^e) N s) : Ambiguous (2^e) N k s := by
  obtain ⟨X,Y,bit,four,answer⟩ := collision depth room one supply
  have width : 8∣2^e := pow_dvd_pow 2 (by omega : 3≤e)
  refine ⟨X,Y,?_,by rw [row_negative X width one,row_negative Y width one,four],answer⟩
  have proper : 1<2^k := one_lt_pow₀ (by decide) (by omega)
  have left := JacobiEighthParity.quotients X.pp X.qp X.ne proper
  have right := JacobiEighthParity.quotients Y.pp Y.qp Y.ne proper
  have factors := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show X.p/2^k+X.q/2^k ≡ Y.p/2^k+Y.q/2^k [MOD 2] from bit)
  have prod : (X.p*X.q) ≡ (Y.p*Y.q) [MOD 2^k*2] := by
    rw [←pow_succ]
    exact (X.prod.trans Y.prod.symm).of_dvd (pow_dvd_pow 2 room)
  have quot := congrArg (·/2^k) (show (X.p*X.q)%(2^k*2) = (Y.p*Y.q)%(2^k*2) from prod)
  simp only [Nat.mod_mul_right_div_self] at quot
  have same := (ZMod.natCast_eq_natCast_iff ..).mpr
    (show (X.p*X.q)/2^k ≡ (Y.p*Y.q)/2^k [MOD 2] from quot)
  rw [factors,same] at left
  exact add_right_cancel (left.trans right.symm)

private theorem supply_of_classes {e N : ℕ} {s} (one : N%8=1)
    (classes : ∀ a b : (ZMod (2^e))ˣ, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧
      s p q ∧ (p:ZMod (2^e))=a ∧ (q:ZMod (2^e))=b) : Supply (2^e) N s := by
  intro x xo
  have no : Odd N := Nat.odd_iff.mpr (by omega)
  let a := ZMod.unitOfCoprime x (xo.coprime_two_right.pow_right e)
  let n := ZMod.unitOfCoprime N (no.coprime_two_right.pow_right e)
  let b := n/a
  obtain ⟨p,q,pp,qp,ne,mem,pa,qb⟩ := classes a b
  have eq : (↑(p*q) : ZMod (2^e))=(N : ℕ) := by
    rw [Nat.cast_mul,pa,qb]
    change ((a*(n/a) : (ZMod (2^e))ˣ):ZMod (2^e))=_
    rw [mul_comm a,div_mul_cancel]; rfl
  exact ⟨⟨p,q,pp,qp,ne,(ZMod.natCast_eq_natCast_iff ..).mp eq,mem⟩,
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa only [a,ZMod.coe_unitOfCoprime] using pa)⟩

/-- Dirichlet's theorem realizes the collisions beyond any chosen size.
This version imposes no common fixed width on the prime factors. -/
theorem unbounded_supply {e N : ℕ} (one : N%8=1) (B : ℕ) :
    Supply (2^e) N (fun p q => B<p ∧ p<q) := by
  apply supply_of_classes one
  intro a b
  obtain ⟨p,big,pp,pa⟩ := Nat.forall_exists_prime_gt_and_eq_mod a.isUnit B
  obtain ⟨q,lt,qp,qb⟩ := Nat.forall_exists_prime_gt_and_eq_mod b.isUnit p
  exact ⟨p,q,pp,qp,lt.ne,⟨big,lt⟩,pa,qb⟩

/-- Both factors have 1024 bits and their product has 2048 bits. -/
def FullWidth (p q : ℕ) : Prop :=
  2^1023≤p ∧ p<2^1024 ∧ 2^1023≤q ∧ q<2^1024 ∧ 2^2047≤p*q ∧ p*q<2^2048

open private PrimeFactors.AdmissibleSumRealization.lift_two from PrimeFactors.AdmissibleSumRealization

set_option exponentiation.threshold 4096 in
/-- The quoted two-endpoint prime-count estimates supply two prime representatives
per unit class in the same top interval. They are an explicit hypothesis. -/
theorem full_width_supply {e N : ℕ} (low : 2≤e) (cap : e≤485) (one : N%8=1) (c : ℝ)
    (bounds : ∀ a<2^e, a.Coprime (2^e) → WideResiduePrimeSupply.Endpoints (2^e) a c) :
    Supply (2^e) N FullWidth := by
  have enough := WideResiduePrimeSupply.supply
    (show 3≤2^e from (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) low))
    (Nat.pow_le_pow_right (by decide) cap) c bounds
  apply supply_of_classes one
  intro a b
  obtain ⟨p,_,lp,ltp,tp,pp,_,pa,_⟩ :=
    PrimeFactors.AdmissibleSumRealization.lift_two enough a.isUnit
  obtain ⟨q₁,q₂,lq,ltq,tq,q₁p,q₂p,q₁b,q₂b⟩ :=
    PrimeFactors.AdmissibleSumRealization.lift_two enough b.isUnit
  have pick : ∃ q : ℕ, WideResiduePrimeSupply.L+1≤q ∧ q<WideResiduePrimeSupply.B ∧
      q.Prime ∧ p≠q ∧ (q:ZMod (2^e))=b := by
    by_cases same : p=q₁
    · exact ⟨q₂,lq.trans ltq.le,tq,q₂p,same ▸ ltq.ne,q₂b⟩
    · exact ⟨q₁,lq,ltq.trans tq,q₁p,same,q₁b⟩
  obtain ⟨q,lq,tq,qp,ne,qb⟩ := pick
  have topP := ltp.trans tp
  refine ⟨p,q,pp,qp,ne,?_,pa,qb⟩
  have floor : 2^1023≤WideResiduePrimeSupply.L+1 := by decide +kernel
  refine ⟨floor.trans lp,topP,floor.trans lq,tq,?_,?_⟩
  · exact (show 2^2047≤(WideResiduePrimeSupply.L+1)*(WideResiduePrimeSupply.L+1) by decide +kernel).trans
      (Nat.mul_le_mul lp lq)
  · exact (Nat.mul_lt_mul_of_pos_right topP qp.pos).trans_le
      ((Nat.mul_le_mul_left _ tq.le).trans_eq (by decide +kernel))

/-- Unconditional collisions among actual primes above any prescribed size. -/
theorem unbounded {e k N : ℕ} (depth : 4≤k) (room : k+1≤e) (one : N%8=1) (B : ℕ) :
    Ambiguous (2^e) N k (fun p q => B<p ∧ p<q) :=
  character_collision depth room one (unbounded_supply one B)

/-- Includes every fixed 160-bit suffix ending in 001 for 4≤k≤159.
The endpoint bound actually covers suffixes of up to 485 bits. -/
theorem full_width {e k N : ℕ} (depth : 4≤k) (room : k+1≤e) (cap : e≤485)
    (one : N%8=1) (c : ℝ)
    (bounds : ∀ a<2^e, a.Coprime (2^e) → WideResiduePrimeSupply.Endpoints (2^e) a c) :
    Ambiguous (2^e) N k FullWidth :=
  character_collision depth room one (full_width_supply (by omega) cap one c bounds)

/-- Both 16-bit products leave 137 modulo 256 and have even sixteenth-prefix
Jacobi excess. Exactly one admits a square root of +2. -/
theorem sixteenth_controls :
    151*223=33673 ∧ 163*227=37001 ∧ 33673%256=137 ∧ 37001%256=137 ∧
    (JacobiEighthParity.characterSum 33673 (33673/16):ZMod 2)=0 ∧
    (JacobiEighthParity.characterSum 37001 (37001/16):ZMod 2)=0 ∧
    IsSquare (2:ZMod 33673) ∧ ¬IsSquare (2:ZMod 37001) := by
  have a := JacobiEighthParity.quotients (p:=151) (q:=223) (m:=16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := JacobiEighthParity.quotients (p:=163) (q:=227) (m:=16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have u := PrimeFactors.DyadicSquareDecisionReadout.two_product (p:=151) (q:=223)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have v := PrimeFactors.DyadicSquareDecisionReadout.two_product (p:=163) (q:=227)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a b u v
  rw [show (22:ZMod 2)=0 by decide,add_zero,show (2104:ZMod 2)=0 by decide] at a
  rw [show (24:ZMod 2)=0 by decide,add_zero,show (2312:ZMod 2)=0 by decide] at b
  exact ⟨rfl,rfl,rfl,rfl,a,b,u,v⟩

end PrimeFactors.ShorterJacobiPrefixCollision
