import PrimeFactors.DyadicPrefixSumCeiling
import PrimeFactors.DyadicPrefixSignedSum

/-! # How sharp is the precision from the first two unequal factor digits?

For each pair of positions a < b with a ≥ 3 we construct residue pairs
whose XOR is 2^a+2^b and whose products agree to any prescribed
2-adic precision. Their sums differ at the bit of weight 2^(a+b).
Dirichlet's theorem realizes each finite specification by primes. -/

namespace PrimeFactors.DyadicDifferenceSharpness

open DyadicPrefixSumCeiling
open private PrimeFactors.DyadicPrefixSumCeiling.prime_pair
  PrimeFactors.DyadicPrefixSumCeiling.xor_congr PrimeFactors.DyadicPrefixSumCeiling.digit from PrimeFactors.DyadicPrefixSumCeiling

private theorem base_xors {a b : ℕ} (lo : 1<2^a) (hi : 1+2^a<2^b) :
    (1 ^^^ (1+2^a+2^b))=2^a+2^b ∧ ((1+2^a) ^^^ (1+2^b))=2^a+2^b := by
  have one : (1 ^^^ (1+2^a))=2^a := by
    simpa using xor_blocks lo lo 0 1
  have small : 1<2^b := by omega
  constructor
  · simpa [one] using xor_blocks small hi 0 1
  · simpa [Nat.xor_comm (1+2^a) 1,one] using xor_blocks hi small 0 1

/-- Odd primes can be required to exceed the chosen bound. Outputs expose
their product and XOR residues at full precision and the next sum bit. -/
theorem sharp (i j k bound : ℕ) :
    let a := i+3
    let b := a+j+1
    let A := 2^a
    let B := 2^b
    let X := A+B
    let P := A*B
    let m := 2^(a+b+(k+1))
    ∃ p q r s : ℕ, bound<p ∧ p<q ∧ bound<r ∧ r<s ∧
      p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧
      p*q≡1+X [MOD m] ∧ r*s≡1+X [MOD m] ∧
      (p ^^^ q)≡X [MOD m] ∧ (r ^^^ s)≡X [MOD m] ∧
      p+q≡2+X [MOD 2*P] ∧ r+s≡2+X+P [MOD 2*P] := by
  let a:=i+3
  let b:=a+j+1
  let A:=2^a
  let B:=2^b
  let P:=A*B
  let U:=2^i
  let V:=2^j
  let H:=4*U*B
  let D:=1+4*U+8*U*V
  let C:=2*U*B
  let e:=a+b+(k+1)
  let m:=2^e
  have Af : A=8*U := by dsimp [A,a,U]; rw [pow_add]; ring
  have Bf : B=16*U*V := by dsimp [B,b,V]; rw [pow_succ,pow_add]; change A*2^j*2=_; rw [Af]; ring
  have powP : 2^(a+b)=P := pow_add ..
  have pm : m=P*2^(k+1) := by dsimp [m,e]; rw [pow_add,powP]
  have dh : 2*H=P := by dsimp [H,P]; rw [Af]; ring
  have oddD : D%2=1 := by simp [D,Nat.add_mod,Nat.mul_mod]
  have evenC : C%2=0 := by simp [C,Nat.mul_mod]
  obtain ⟨t,u,eq⟩:=lift_quadratic 1 D C oddD evenC (k+1)
  have todd : t%2=1 := by
    have h:=congrArg (fun z : ℕ=>z%2) eq
    simp [Nat.add_mod,Nat.mul_mod,oddD,evenC,pow_succ] at h
    omega
  let x:=1+A+H*t
  let y:=1+B+H*t
  have prod : x*y≡1+(A+B) [MOD m] := by
    have exp : x*y=1+(A+B)+P*(1+D*t+C*t^2) := by
      dsimp [x,y,P,H,D,C]
      rw [Af,Bf]
      ring
    rw [exp,eq,pm,←Nat.mul_assoc]
    simp [Nat.ModEq]
  have up : 0<U := by dsimp [U]; positivity
  have vp : 0<V := by dsimp [V]; positivity
  have AB : 1+A<B := by rw [Af,Bf]; nlinarith [Nat.mul_le_mul_left U (show 1≤V by omega)]
  have Al : 1<A := by omega
  have Bl : 1<B := by omega
  obtain ⟨ex1,ex2⟩:=base_xors (a:=a) (b:=b) Al AB
  have common : (x ^^^ y)=A+B := by
    have xlo : 1+A<2^(b+1) := by rw [pow_succ]; change 1+A<B*2; omega
    have ylo : 1+B<2^(b+1) := by rw [pow_succ]; change 1+B<B*2; omega
    have shift : H*t=2^(b+1)*(2*U*t) := by dsimp [H]; rw [pow_succ]; change _=B*2*(2*U*t); ring
    simpa only [x,y,shift,ex2] using (common_high_xor xlo ylo (2*U*t)).trans ex2
  have md : 2*P∣m := by
    refine ⟨2^k,?_⟩
    rw [pm,pow_succ]; ring
  have o1 : Odd (1+(A+B)) := by rw [Af,Bf]; exact Nat.odd_iff.mpr (by simp [Nat.add_mod,Nat.mul_mod])
  have ox : Odd x := by dsimp [x,H]; rw [Af]; exact Nat.odd_iff.mpr (by simp [Nat.add_mod,Nat.mul_mod])
  have oy : Odd y := by dsimp [y,H]; rw [Bf]; exact Nat.odd_iff.mpr (by simp [Nat.add_mod,Nat.mul_mod])
  obtain ⟨p,q,pb,pq,pp,qp,p1,q1⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair e bound 1 (1+(A+B)) (by decide) o1
  obtain ⟨r,s,rb,rs,rp,sp,r1,s1⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair e bound x y ox oy
  refine ⟨p,q,r,s,pb,pq,rb,rs,pp,qp,rp,sp,?_,(r1.mul s1).trans prod,?_,?_,?_,?_⟩
  · simpa using p1.mul q1
  · have := PrimeFactors.DyadicPrefixSumCeiling.xor_congr p1 q1
    rwa [show 1+(A+B)=1+A+B by omega,ex1] at this
  · have := PrimeFactors.DyadicPrefixSumCeiling.xor_congr r1 s1
    rwa [common] at this
  · change p+q≡2+(A+B) [MOD 2*P]
    simpa only [←Nat.add_assoc 1 1] using (p1.add q1).of_dvd md
  · have sum : x+y=2+(A+B)+P+(2*P)*(t/2) := by
      have split : t=1+2*(t/2) := by omega
      dsimp [x,y]
      conv_lhs => rw [split]
      rw [←dh]
      ring
    have := (r1.add s1).of_dvd md
    simpa only [sum,Nat.ModEq,Nat.add_mul_mod_self_left] using this

/-- Matching these two public/hidden residues gives exactly the same
ordinary Jacobi prefix parity at every queried digit below the modulus. -/
theorem matching_readings {p q r s e : ℕ}
    (pp : p.Prime) (qp : q.Prime) (pq : p≠q) (rp : r.Prime) (sp : s.Prime) (rs : r≠s)
    (prod : p*q≡r*s [MOD 2^e]) (xor : (p ^^^ q)≡(r ^^^ s) [MOD 2^e])
    {j : ℕ} (pos : 0<j) (lt : j<e) :
    DyadicPrefixSignedSum.reading (p*q) j=DyadicPrefixSignedSum.reading (r*s) j := by
  have dig {x y : ℕ} (h : x≡y [MOD 2^e]) :
      DyadicPrefixSignedSum.digit x j=DyadicPrefixSignedSum.digit y j := by
    have md : 2^j*2∣2^e := pow_dvd_pow 2 (by omega : j+1≤e)
    have eq : x%(2^j*2)=y%(2^j*2) := h.of_dvd md
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change x/2^j%2=y/2^j%2
    rw [←Nat.mod_mul_right_div_self x,←Nat.mod_mul_right_div_self y,eq]
  rw [DyadicPrefixSignedSum.reading_eq pp qp pq pos,DyadicPrefixSignedSum.reading_eq rp sp rs pos,
    dig prod,add_assoc,add_assoc]
  apply congrArg (fun x : ZMod 2=>DyadicPrefixSignedSum.digit (r*s) j+x)
  change ((p/2^j:ℕ):ZMod 2)+((q/2^j:ℕ):ZMod 2) =
    ((r/2^j:ℕ):ZMod 2)+((s/2^j:ℕ):ZMod 2)
  rw [PrimeFactors.DyadicPrefixSumCeiling.digit p q j,PrimeFactors.DyadicPrefixSumCeiling.digit r s j]
  exact dig xor

end PrimeFactors.DyadicDifferenceSharpness
