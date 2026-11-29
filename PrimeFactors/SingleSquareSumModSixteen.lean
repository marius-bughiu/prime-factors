import PrimeFactors.OrderDivisorSumBits
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! # Selecting the factor sum modulo sixteen with one square-class decision

For a product of two distinct odd primes, the product chooses one of −1, −2
and 2. Whether this integer is a square modulo the product determines the sum
modulo 16. The composite quadratic-residuosity decision is supplied as input.
The Jacobi symbol of the selected integer is always +1.
[Supplementary reciprocity laws in mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.html)
-/

namespace PrimeFactors.SingleSquareSumModSixteen

open private PrimeFactors.OrderDivisorSumBits.sum_mod_iff from PrimeFactors.OrderDivisorSumBits

/-- The numerator of the quadratic-residuosity question, chosen from N alone. -/
def radicand (N : ℕ) : ℤ := if N%4=1 then -1 else if N%8=3 then -2 else 2

def SquareAnswer (N : ℕ) : Prop := IsSquare ((radicand N:ℤ) : ZMod N)

/-- The indicated integer is reduced modulo the desired precision. -/
def target (N : ℕ) (answer : Bool) : ℤ :=
  if answer then (N:ℤ)+1 else if N%4=1 then -((N:ℤ)+1) else (N:ℤ)+9

/-- The supplementary reciprocity laws give the local answer at an odd prime. -/
private def localBit (N p : ℕ) : Bool :=
  if N%4=1 then decide (p%4≠3)
  else if N%8=3 then decide (p%8=1 ∨ p%8=3)
  else decide (p%8=1 ∨ p%8=7)

private theorem local_test (N : ℕ) {p : ℕ} (prime : p.Prime) (odd : p≠2) :
    IsSquare ((radicand N:ℤ):ZMod p) ↔ localBit N p=true := by
  letI : Fact p.Prime := ⟨prime⟩
  by_cases one : N%4=1
  · simp [radicand,localBit,one,ZMod.exists_sq_eq_neg_one_iff]
  · by_cases three : N%8=3
    · simp [radicand,localBit,one,three,ZMod.exists_sq_eq_neg_two_iff odd]
    · simp [radicand,localBit,one,three,ZMod.exists_sq_eq_two_iff odd]

private theorem crt (d : ℤ) {p q : ℕ} (cop : p.Coprime q) :
    IsSquare (d : ZMod (p*q)) ↔ IsSquare (d : ZMod p) ∧ IsSquare (d : ZMod q) := by
  let e := ZMod.chineseRemainder cop
  constructor
  · intro h
    have h' : IsSquare (d : ZMod p × ZMod q) := by simpa only [map_intCast] using h.map e
    obtain ⟨z,eq⟩ := h'
    exact ⟨⟨z.1,congrArg Prod.fst eq⟩,⟨z.2,congrArg Prod.snd eq⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    have h : IsSquare (d : ZMod p × ZMod q) := ⟨(a,b),Prod.ext ha hb⟩
    simpa only [map_intCast] using h.map e.symm

private theorem local_congr {a b p q : ℕ} (ab : a ≡ b [MOD 32]) (pq : p ≡ q [MOD 32]) :
    localBit a p=localBit b q := by
  have four : 4∣32 := by decide
  have eight : 8∣32 := by decide
  simp only [localBit,show a%4=b%4 from ab.of_dvd four,show a%8=b%8 from ab.of_dvd eight,
    show p%4=q%4 from pq.of_dvd four,show p%8=q%8 from pq.of_dvd eight]

private theorem target_congr {a b : ℕ} (h : a ≡ b [MOD 32]) (bit : Bool) :
    target a bit ≡ target b bit [ZMOD 32] := by
  have ha : (a:ℤ) ≡ b [ZMOD 32] := Int.natCast_modEq_iff.mpr h
  have four : a%4=b%4 := h.of_dvd (by decide)
  cases bit with
  | true => exact ha.add_right 1
  | false =>
    by_cases aa : a%4=1
    · simpa [target,aa,←four] using (ha.add_right 1).neg
    · simpa [target,aa,←four] using ha.add_right 9

private theorem residue_table (p q : ℕ) (po : Odd p) (qo : Odd q) :
    localBit (p*q) p=localBit (p*q) q ∧
    (p:ℤ)+q ≡ target (p*q) (localBit (p*q) p) [ZMOD 16] ∧
    ((p*q)%8=5 → (p:ℤ)+q ≡ target (p*q) (localBit (p*q) p) [ZMOD 32]) := by
  let x : Fin 32 := ⟨p%32,Nat.mod_lt _ (by decide)⟩
  let y : Fin 32 := ⟨q%32,Nat.mod_lt _ (by decide)⟩
  have tab : ∀ a b : Fin 32, a.val%2=1 → b.val%2=1 →
      localBit (a.val*b.val) a.val=localBit (a.val*b.val) b.val ∧
      (a.val:ℤ)+b.val ≡ target (a.val*b.val) (localBit (a.val*b.val) a.val) [ZMOD 16] ∧
      (a.val*b.val%8=5 → (a.val:ℤ)+b.val ≡ target (a.val*b.val) (localBit (a.val*b.val) a.val) [ZMOD 32]) := by
    decide +kernel
  have xp : x.val ≡ p [MOD 32] := Nat.mod_modEq _ _
  have yq : y.val ≡ q [MOD 32] := Nat.mod_modEq _ _
  have prod := xp.mul yq
  have sum : (x.val:ℤ)+y.val ≡ (p:ℤ)+q [ZMOD 32] :=
    (Int.natCast_modEq_iff.mpr xp).add (Int.natCast_modEq_iff.mpr yq)
  have val := tab x y ((show x.val%2=p%2 from xp.of_dvd (by decide)).trans (Nat.odd_iff.mp po))
    ((show y.val%2=q%2 from yq.of_dvd (by decide)).trans (Nat.odd_iff.mp qo))
  rw [local_congr prod xp,local_congr prod yq] at val
  have targ := target_congr prod (localBit (p*q) p)
  have eight : x.val*y.val%8=(p*q)%8 := prod.of_dvd (by decide)
  exact ⟨val.1,(sum.symm.of_dvd (by decide)).trans (val.2.1.trans (targ.of_dvd (by decide))),
    fun five => sum.symm.trans ((val.2.2 (eight.trans five)).trans targ)⟩

private theorem square_local {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) : SquareAnswer (p*q) ↔ localBit (p*q) p=true := by
  rw [SquareAnswer,crt _ ((Nat.coprime_primes pp qp).mpr ne),local_test _ pp po,local_test _ qp qo,
    (residue_table _ _ (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo)).1,and_self]

/-- The same supplied answer works for every odd product residue. When the
product is 5 modulo 8 the precision increases to modulo 32. -/
theorem sum_residue {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) (answer : Bool) (measured : answer=true ↔ SquareAnswer (p*q)) :
    (p:ℤ)+q ≡ target (p*q) answer [ZMOD 16] ∧
    ((p*q)%8=5 → (p:ℤ)+q ≡ target (p*q) answer [ZMOD 32]) := by
  have eq := measured.trans (square_local pp qp ne po qo)
  have bits : answer=localBit (p*q) p := by cases answer <;> cases v : localBit (p*q) p <;> simp_all
  rw [bits]
  exact (residue_table _ _ (pp.odd_of_ne_two po) (qp.odd_of_ne_two qo)).2

private theorem target_distinct (N : ℕ) : ¬target N false ≡ target N true [ZMOD 16] := by
  by_cases h : N%4=1
  · have hi : (N:ℤ)%4=1 := by exact_mod_cast h
    simp only [target,Bool.false_eq_true,if_false,if_true,h,Int.ModEq]
    omega
  · simp only [target,Bool.false_eq_true,if_false,if_true,h,Int.ModEq]
    omega

/-- For every branch the decision is equivalent to testing whether 16 divides
the totient of the hidden semiprime. -/
theorem square_iff_totient {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) : SquareAnswer (p*q) ↔ 16∣(p*q).totient := by
  rw [Nat.totient_mul ((Nat.coprime_primes pp qp).mpr ne),Nat.totient_prime pp,Nat.totient_prime qp,
    ←PrimeFactors.OrderDivisorSumBits.sum_mod_iff pp.one_lt.le qp.one_lt.le]
  have bridge : p+q ≡ p*q+1 [MOD 16] ↔ (p:ℤ)+q ≡ target (p*q) true [ZMOD 16] := by
    simpa only [target,if_true,Nat.cast_add,Nat.cast_one] using
      (Int.natCast_modEq_iff (a:=p+q) (b:=p*q+1) (n:=16)).symm
  rw [bridge]
  constructor
  · intro yes
    exact (sum_residue pp qp ne po qo true (by simp [yes])).1
  · intro pos
    by_contra no
    have neg := (sum_residue pp qp ne po qo false (by simp [no])).1
    exact target_distinct _ (neg.symm.trans pos)

/-- The Jacobi symbol is fixed on every odd input, including inputs with
a negative answer to the composite square-class question. -/
theorem jacobi_one (N : ℕ) (odd : Odd N) : jacobiSym (radicand N) N=1 := by
  have bit := Nat.odd_iff.mp odd
  by_cases one : N%4=1
  · rw [radicand,if_pos one,jacobiSym.at_neg_one odd,ZMod.χ₄_nat_one_mod_four one]
  · by_cases three : N%8=3
    · rw [radicand,if_neg one,if_pos three,jacobiSym.at_neg_two odd,ZMod.χ₈'_nat_eq_if_mod_eight]
      simp [bit,three]
    · have seven : N%8=7 := by omega
      rw [radicand,if_neg one,if_neg three,jacobiSym.at_two odd,ZMod.χ₈_nat_eq_if_mod_eight]
      simp [bit,seven]

private noncomputable def control (r : Fin 16) (answer : Bool) : ℕ×ℕ :=
  let pairs : List (ℕ×ℕ) := if answer then
    [(5,13),(3,17),(5,17),(7,17),(13,29),(11,17),(13,17),(17,31)]
    else [(3,11),(5,7),(3,7),(3,13),(3,19),(5,31),(3,31),(3,5)]
  pairs[r.val/2]?.getD (0,0)

/-- Every odd product residue modulo sixteen admits both answers on genuine
pairs of distinct odd primes. All witnesses are at most 31. -/
theorem both_answers (r : Fin 16) (odd : r.val%2=1) (answer : Bool) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧ q≤31 ∧
      (p*q)%16=r.val ∧ (answer=true ↔ SquareAnswer (p*q)) := by
  have tab : ∀ r : Fin 16, r.val%2=1 → ∀ b : Bool, let (p,q) := control r b
      p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧ q≤31 ∧ (p*q)%16=r.val ∧ b=localBit (p*q) p := by decide +kernel
  let p := (control r answer).1
  let q := (control r answer).2
  have ⟨pp,qp,po,lt,hi,n,eq⟩ : p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧ q≤31 ∧
      (p*q)%16=r.val ∧ answer=localBit (p*q) p := tab r odd answer
  exact ⟨p,q,pp,qp,po,lt,hi,n,eq ▸ (square_local pp qp lt.ne (by omega) (by omega)).symm⟩

/-- First power of two beyond the precision selected by one answer. -/
def nextModulus (N : ℕ) : ℕ := if N%8=5 then 64 else 32

private noncomputable def changed (a b : Fin 64) : Fin 64 × Fin 64 :=
  let same := a.val*b.val%8=1
  (⟨((if same then 5 else 9)*a.val)%64,Nat.mod_lt _ (by decide)⟩,
   ⟨((if same then 13 else 57)*b.val)%64,Nat.mod_lt _ (by decide)⟩)

/-- Each multiplier pair has product 1 modulo 64. It preserves the selected
local sign and changes the next digit of the sum. -/
private theorem changed_spec (a b : Fin 64) (ao : a.val%2=1) (bo : b.val%2=1) :
    let u := (changed a b).1.val
    let v := (changed a b).2.val
    u%2=1 ∧ v%2=1 ∧ u*v ≡ a.val*b.val [MOD 64] ∧
      localBit (u*v) u=localBit (a.val*b.val) a.val ∧
      (u+v)%nextModulus (a.val*b.val)≠(a.val+b.val)%nextModulus (a.val*b.val) := by
  revert ao bo a b
  decide +kernel

/-- An explicit pair of small prime representatives for each odd residue
modulo 64. The disjoint ranges keep the eventual factors distinct. -/
private theorem prime_reps (r : Fin 64) (odd : r.val%2=1) :
    (∃ p : ℕ, p.Prime ∧ 2<p ∧ p≤313 ∧ p ≡ r.val [MOD 64]) ∧
    (∃ q : ℕ, q.Prime ∧ 313<q ∧ q≤661 ∧ q ≡ r.val [MOD 64]) := by
  have finite : ∀ r : Fin 64, r.val%2=1 →
      (∃ i : Fin 5, let p := r.val+64*i.val; p.Prime ∧ 2<p ∧ p≤313) ∧
      (∃ i : Fin 11, let q := r.val+64*i.val; q.Prime ∧ 313<q ∧ q≤661) := by decide +kernel
  obtain ⟨⟨i,pi,lo,hi⟩,⟨j,pj,lo',hi'⟩⟩ := finite r odd
  exact ⟨⟨_,pi,lo,hi,by simp [Nat.ModEq]⟩,⟨_,pj,lo',hi',by simp [Nat.ModEq]⟩⟩

/-- Even with N modulo 64 supplied, the selected Boolean leaves the next sum
bit ambiguous. For every input there is an actual pair of distinct odd primes
with the same product residue and answer and a different next sum bit. -/
theorem next_bit_collision {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q)
    (po : p≠2) (qo : q≠2) :
    ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ 2<u ∧ u<v ∧ v≤661 ∧ u*v ≡ p*q [MOD 64] ∧
      (SquareAnswer (u*v) ↔ SquareAnswer (p*q)) ∧
      (u+v)%nextModulus (p*q) ≠ (p+q)%nextModulus (p*q) := by
  let a : Fin 64 := ⟨p%64,Nat.mod_lt _ (by decide)⟩
  let b : Fin 64 := ⟨q%64,Nat.mod_lt _ (by decide)⟩
  let x := (changed a b).1
  let y := (changed a b).2
  have ap : a.val ≡ p [MOD 64] := Nat.mod_modEq p 64
  have bq : b.val ≡ q [MOD 64] := Nat.mod_modEq q 64
  have ao := (show a.val%2=p%2 from ap.of_dvd (by decide)).trans (Nat.odd_iff.mp (pp.odd_of_ne_two po))
  have bo := (show b.val%2=q%2 from bq.of_dvd (by decide)).trans (Nat.odd_iff.mp (qp.odd_of_ne_two qo))
  obtain ⟨xo,yo,prod,bit,other⟩ := changed_spec a b ao bo
  obtain ⟨u,up,ul,uh,ux⟩ := (prime_reps x xo).1
  obtain ⟨v,vp,vl,vh,vy⟩ := (prime_reps y yo).2
  have eq := ap.mul bq
  have factor := ux.mul vy
  have total := factor.trans (prod.trans eq)
  have dvd : 32∣64 := by decide
  have first := local_congr (factor.of_dvd dvd) (ux.of_dvd dvd)
  have last := local_congr (eq.of_dvd dvd) (ap.of_dvd dvd)
  have reading : SquareAnswer (u*v) ↔ SquareAnswer (p*q) := by
    rw [square_local up vp (by omega) (by omega) (by omega),square_local pp qp ne po qo,
      first,bit,last]
  have next : nextModulus (a.val*b.val) = nextModulus (p*q) := by
    simp only [nextModulus,show a.val*b.val%8=(p*q)%8 from eq.of_dvd (by decide)]
  rw [next] at other
  have modulus : nextModulus (p*q)∣64 := by unfold nextModulus; split <;> decide
  have left : (u+v)%nextModulus (p*q)=(x.val+y.val)%nextModulus (p*q) := (ux.add vy).of_dvd modulus
  have right : (a.val+b.val)%nextModulus (p*q)=(p+q)%nextModulus (p*q) := (ap.add bq).of_dvd modulus
  exact ⟨u,v,up,vp,ul,by omega,vh,total,reading,fun h => other (left.symm.trans (h.trans right.symm))⟩

end PrimeFactors.SingleSquareSumModSixteen
