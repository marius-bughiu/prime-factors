import PrimeFactors.FiniteRationalPrefixAmbiguity
import Mathlib.Data.Nat.Bitwise

/-! # An ambiguity in the eighth bit of the sum at every dyadic depth

The modular pairs (1,25) and (73+128t,81+128t) have the same
coordinatewise binary XOR. A lift in t can make both products 25
modulo an arbitrarily high power of two. Their sums always differ
by 128 modulo 256. Prime progression supplies arbitrarily large
genuine prime pairs satisfying the same finite specifications. -/

namespace PrimeFactors.DyadicPrefixSumCeiling

open JacobiEighthParity
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- A quadratic with odd linear coefficient and even quadratic coefficient
can be made divisible by any power of two. -/
theorem lift_quadratic (A B C : ℕ) (bo : B%2=1) (ce : C%2=0) (k : ℕ) :
    ∃ t u, A+B*t+C*t^2=2^k*u := by
  induction k with
  | zero => exact ⟨0,A,by simp⟩
  | succ k ih =>
    obtain ⟨t,u,eq⟩:=ih
    by_cases even : u%2=0
    · refine ⟨t,u/2,?_⟩
      rw [eq,pow_succ,mul_assoc,show 2*(u/2)=u by omega]
    · let c:=B+2*C*t+C*2^k
      have co : c%2=1 := by simp [c,Nat.add_mod,Nat.mul_mod,bo,ce]
      have twice : 2*((u+c)/2)=u+c := by omega
      refine ⟨t+2^k,(u+c)/2,?_⟩
      calc
        A+B*(t+2^k)+C*(t+2^k)^2=(A+B*t+C*t^2)+2^k*c := by dsimp [c]; ring
        _=2^(k+1)*((u+c)/2) := by rw [eq,pow_succ,mul_assoc,twice]; ring

/-- XOR separates into independent lower and upper blocks at a power of two. -/
theorem xor_blocks {a b h : ℕ} (ha : a<2^h) (hb : b<2^h) (s t : ℕ) :
    ((a+2^h*s) ^^^ (b+2^h*t))=(a ^^^ b)+2^h*(s ^^^ t) := by
  let z:=(a+2^h*s) ^^^ (b+2^h*t)
  have lo : z%2^h=(a ^^^ b) := by
    rw [show z%2^h=_ from Nat.xor_mod_two_pow]
    simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  have hi : z/2^h=(s ^^^ t) := by
    rw [show z/2^h=_ from Nat.xor_div_two_pow]
    simp [Nat.add_mul_div_left,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]
  have split:=Nat.mod_add_div z (2^h)
  rw [lo,hi] at split
  exact split.symm

theorem common_high_xor {a b h : ℕ} (ha : a<2^h) (hb : b<2^h) (t : ℕ) :
    ((a+2^h*t) ^^^ (b+2^h*t))=a ^^^ b := by
  simpa using xor_blocks ha hb t t

/-- Both representatives have the same high binary digits and low-bit XOR 24. -/
theorem xor_pair (t : ℕ) : ((73+128*t) ^^^ (81+128*t))=24 := by
  exact (common_high_xor (h:=7) (a:=73) (b:=81) (by decide) (by decide) t).trans (by decide)

theorem aligned (k : ℕ) : ∃ t, (73+128*t)*(81+128*t)≡25 [MOD 2^(k+8)] := by
  obtain ⟨t,u,eq⟩:=lift_quadratic 23 77 64 (by decide) (by decide) k
  refine ⟨t,?_⟩
  have calcP : (73+128*t)*(81+128*t) = 25+256*(23+77*t+64*t^2) := by ring
  rw [calcP,eq,pow_add]
  change 25+256*(2^k*u)≡25 [MOD 2^k*256]
  rw [show 256*(2^k*u)=2^k*256*u by ring]
  simp [Nat.ModEq]

private theorem prime_pair (k B x y : ℕ) (xo : Odd x) (yo : Odd y) :
    ∃ p q, B<p ∧ p<q ∧ p.Prime ∧ q.Prime ∧ p≡x [MOD 2^k] ∧ q≡y [MOD 2^k] := by
  have unit (z : ℕ) (o : Odd z) : IsUnit (z:ZMod (2^k)) :=
    (ZMod.isUnit_iff_coprime ..).mpr ((Nat.coprime_two_right.mpr o).pow_right k)
  obtain ⟨p,gt,pp,pc⟩:=Nat.forall_exists_prime_gt_and_eq_mod (unit x xo) B
  obtain ⟨q,lt,qp,qc⟩:=Nat.forall_exists_prime_gt_and_eq_mod (unit y yo) p
  exact ⟨p,q,gt,lt,pp,qp,(ZMod.natCast_eq_natCast_iff ..).mp pc,(ZMod.natCast_eq_natCast_iff ..).mp qc⟩

private theorem xor_congr {p q a b k : ℕ} (pa : p≡a [MOD 2^k]) (qb : q≡b [MOD 2^k]) :
    (p ^^^ q) ≡ (a ^^^ b) [MOD 2^k] := by
  change (p ^^^ q)%2^k=(a ^^^ b)%2^k
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,show p%2^k=a%2^k from pa,show q%2^k=b%2^k from qb]

private theorem digit (p q j : ℕ) :
    ((p/2^j:ℕ):ZMod 2)+((q/2^j:ℕ):ZMod 2)=(((p ^^^ q)/2^j:ℕ):ZMod 2) := by
  rw [←Nat.cast_add,Nat.xor_div_two_pow]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr Nat.xor_mod_two_eq.symm

/-- Every finite initial list of reciprocal-power-of-two prefix parities
and any finite number of public low product bits can be identical, with
either 26 or 154 for the signed prime sum modulo 256. -/
theorem ceiling (k B : ℕ) :
    let m:=2^(k+8)
    ∃ p q a b, B<p ∧ p<q ∧ B<a ∧ a<b ∧ p.Prime ∧ q.Prime ∧ a.Prime ∧ b.Prime ∧
      p*q≡25 [MOD m] ∧ a*b≡25 [MOD m] ∧
      (p ^^^ q)≡24 [MOD m] ∧ (a ^^^ b)≡24 [MOD m] ∧
      (p+q)%256=26 ∧ (a+b)%256=154 ∧
      ∀ j<k+8, (characterSum (p*q) ((p*q)/2^j):ZMod 2) =
        (characterSum (a*b) ((a*b)/2^j):ZMod 2) := by
  obtain ⟨t,aligned'⟩:=aligned k
  have odd (a : ℕ) (o : Odd a) : Odd (a+128*t) := Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp o; omega)
  obtain ⟨p,q,gt,lt,pp,qp,pc,qc⟩:=prime_pair (k+8) B 1 25 (by decide) (by decide)
  obtain ⟨a,b,ga,ab,ap,bb,ac,bc⟩:=prime_pair (k+8) B _ _ (odd 73 (by decide)) (odd 81 (by decide))
  have first : p*q≡25 [MOD 2^(k+8)] := by simpa using pc.mul qc
  have second:=(ac.mul bc).trans aligned'
  have x1 : (p ^^^ q)≡24 [MOD 2^(k+8)] := xor_congr pc qc
  have x2:=xor_congr ac bc
  rw [xor_pair] at x2
  have sub : 256∣2^(k+8):=pow_dvd_pow 2 (by omega : 8≤k+8)
  have sum1:=(pc.add qc).of_dvd sub
  have sum2:=(ac.add bc).of_dvd sub
  refine ⟨p,q,a,b,gt,lt,ga,ab,pp,qp,ap,bb,first,second,x1,x2,sum1,?_,?_⟩
  · change (a+b)%256=(73+128*t+(81+128*t))%256 at sum2
    omega
  · intro j small
    have md : 2^j*2∣2^(k+8):=pow_dvd_pow 2 (by omega : j+1≤k+8)
    have term {u v : ℕ} (h : u≡v [MOD 2^(k+8)]) :
        ((u/2^j:ℕ):ZMod 2)=((v/2^j:ℕ):ZMod 2) := by
      simpa only [one_mul] using PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (h.of_dvd md) 1
    have num:=term (first.trans second.symm)
    have xor:=term (x1.trans x2.symm)
    have h1:=FiniteRationalPrefixAmbiguity.raw_four_floors pp qp lt.ne 1 (2^j)
    have h2:=FiniteRationalPrefixAmbiguity.raw_four_floors ap bb ab.ne 1 (2^j)
    simp only [one_mul,CharTwo.sub_eq_add] at h1 h2
    rw [h1,h2,num,add_assoc _ _ ((q/2^j:ℕ):ZMod 2),add_assoc _ _ ((b/2^j:ℕ):ZMod 2),digit p q j,digit a b j,xor]

end PrimeFactors.DyadicPrefixSumCeiling
