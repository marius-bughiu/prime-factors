import PrimeFactors.DyadicDifferenceSharpness

/-! # Prime witnesses for the precision of an unfinished digit window

The two residue pairs (1,uv) and (u,v) have exactly the same prototype
product. Their sums differ by (u−1)(v−1). Prime lifts preserve any finite
public precision and the required ordinary prefix readings. -/

namespace PrimeFactors.IncompleteDyadicSharpness

open DyadicPrefixSumCeiling
open private PrimeFactors.DyadicPrefixSumCeiling.prime_pair
  PrimeFactors.DyadicPrefixSumCeiling.xor_congr from PrimeFactors.DyadicPrefixSumCeiling

/-- Possible sums disagree at weight 2^w even with all observations j<h. -/
def Ambiguous (h w e bound X : ℕ) : Prop :=
  ∃ p q r s : ℕ, bound<p ∧ p<q ∧ bound<r ∧ r<s ∧
    p.Prime ∧ q.Prime ∧ r.Prime ∧ s.Prime ∧ p*q≡r*s [MOD 2^e] ∧
    (p ^^^ q)≡X [MOD 2^h] ∧ (r ^^^ s)≡X [MOD 2^h] ∧
    (p+q)%8=2 ∧ (r+s)%8=2 ∧ p+q≡r+s+2^w [MOD 2^(w+1)] ∧
    ∀ j, 0<j → j<h → DyadicPrefixSignedSum.reading (p*q) j=DyadicPrefixSignedSum.reading (r*s) j

private theorem realize {u v h w e X : ℕ} (bound : ℕ) (ou : Odd u) (ov : Odd v)
    (obs : h≤e) (width : w+1≤e) (size : 3≤e)
    (first : (1 ^^^ (u*v))≡X [MOD 2^h]) (second : (u ^^^ v)≡X [MOD 2^h])
    (sign : (1+u*v)%8=2) (same : (u+v)%8=2)
    (gap : 1+u*v≡u+v+2^w [MOD 2^(w+1)]) : Ambiguous h w e bound X := by
  obtain ⟨p,q,pb,pq,pp,qp,pc,qc⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair e bound 1 (u*v)
    (by decide) (ou.mul ov)
  obtain ⟨r,s,rb,rs,rp,sp,rc,sc⟩:=PrimeFactors.DyadicPrefixSumCeiling.prime_pair e bound u v ou ov
  have prod : p*q≡r*s [MOD 2^e] := (by simpa using pc.mul qc : p*q≡u*v [MOD 2^e]).trans (rc.mul sc).symm
  have div := pow_dvd_pow 2 obs
  have left := ((PrimeFactors.DyadicPrefixSumCeiling.xor_congr pc qc).of_dvd div).trans first
  have right := ((PrimeFactors.DyadicPrefixSumCeiling.xor_congr rc sc).of_dvd div).trans second
  have eight : 8∣2^e := pow_dvd_pow 2 size
  have wm := pow_dvd_pow 2 width
  refine ⟨p,q,r,s,pb,pq,rb,rs,pp,qp,rp,sp,prod,left,right,?_,?_,?_,?_⟩
  · exact Eq.trans (show (p+q)%8=(1+u*v)%8 from (pc.add qc).of_dvd eight) sign
  · exact Eq.trans (show (r+s)%8=(u+v)%8 from (rc.add sc).of_dvd eight) same
  · exact (((pc.add qc).of_dvd wm).trans gap).trans (((rc.add sc).of_dvd wm).add_right _).symm
  · intro j pos lt
    exact DyadicDifferenceSharpness.matching_readings pp qp pq.ne rp sp rs.ne
      (prod.of_dvd div) (left.trans right.symm) pos lt

private theorem first_xor {h x X : ℕ} (eq : x≡1+X [MOD 2^h]) (control : (1 ^^^ (1+X))=X) :
    (1 ^^^ x)≡X [MOD 2^h] := by
  simpa only [control] using (PrimeFactors.DyadicPrefixSumCeiling.xor_congr (Nat.ModEq.refl 1) eq)

/-- No differing digit in a window of h≥3 bits. Its 2h−2 bit precision is sharp. -/
theorem zero_window (i e bound : ℕ) (deep : 2*(i+2)+1≤e) :
    Ambiguous (i+3) (2*(i+2)) e bound 0 := by
  let d:=i+2
  let D:=2^d
  let U:=2^i
  let u:=1+D
  have de : D=4*U := by dsimp [D,d,U]; rw [pow_add]; ring
  have hme : 2^(i+3)=2*D := by change 2^(d+1)=_; rw [pow_succ]; ring
  have we : 2^(2*(i+2))=D*D := by change 2^(2*d)=_; rw [two_mul,pow_add]
  have prod : u*u≡1 [MOD 2^(i+3)] := by
    have eq : u*u=1+(2*D)*(1+2*U) := by dsimp [u]; rw [de]; ring
    rw [hme,eq]; simp [Nat.ModEq]
  have ou : Odd u := Nat.odd_iff.mpr (by simp [u,de,Nat.mul_mod,Nat.add_mod])
  apply realize (u:=u) (v:=u) bound ou ou (by omega) deep (by omega)
  · exact first_xor (by simpa using prod) (by decide)
  · simp [Nat.ModEq]
  · have e8 : u*u=1+8*(U+2*U^2) := by dsimp [u]; rw [de]; ring
    rw [e8]; omega
  · dsimp [u]; rw [de]; omega
  · rw [we,show 1+u*u=u+u+D*D by dsimp [u]; ring]

/-- A single observed differing index a, with d ≥ a+1 and h ≤ d+1.
The least such d gives the sharp bound a+max(a+1,h−1). -/
theorem single_window {a h : ℕ} (low : 3≤a) (inside : a<h) (e bound : ℕ)
    (deep : a+max (a+1) (h-1)+1≤e) : Ambiguous h (a+max (a+1) (h-1)) e bound (2^a) := by
  let d:=max (a+1) (h-1)
  have ad : a+1≤d := le_max_left ..
  have hd : h≤d+1 := by have:=le_max_right (a+1) (h-1); omega
  let T:=2^a
  let D:=2^d
  let z:=2^(d-(a+1))
  let u:=1+D
  let v:=1+T+D
  have Tf : T=8*2^(a-3) := by
    change 2^a=2^3*2^(a-3)
    rw [←pow_add]; congr 1; omega
  have Df : D=2*T*z := by
    dsimp [D,T,z]
    rw [←pow_succ',←pow_add]; congr 1; omega
  have Tbig : 1<T := Nat.one_lt_two_pow (by omega : a≠0)
  have zpos : 0<z := by dsimp [z]; positivity
  have small : 1+T<D := by rw [Df]; nlinarith only [Nat.mul_le_mul_left T (show 1≤z by omega), Tbig]
  have one : (1 ^^^ (1+T))=T := by
    simpa using xor_blocks (h:=a) (a:=1) (b:=1) Tbig Tbig 0 1
  have prod : u*v≡1+T [MOD 2^h] := by
    have eq : u*v=1+T+2^(d+1)*(1+T*z+4*2^(a-3)) := by
      dsimp [u,v]; rw [pow_succ]; change _=1+T+D*2*_; rw [Df,Tf]; ring
    rw [eq]
    apply Nat.ModEq.of_dvd (pow_dvd_pow 2 hd)
    simp [Nat.ModEq]
  have xor : (u ^^^ v)=T := by
    simpa [u,v] using (common_high_xor (h:=d) (a:=1) (b:=1+T) (by omega) small 1).trans one
  have ou : Odd u := Nat.odd_iff.mpr (by simp [u,Df,Nat.mul_mod,Nat.add_mod])
  have ov : Odd v := Nat.odd_iff.mpr (by simp [v,Df,Tf,Nat.mul_mod,Nat.add_mod])
  apply realize (u:=u) (v:=v) bound ou ov (by omega) deep (by omega)
  · exact first_xor prod one
  · rw [xor]
  · simp [u,v,Df,Tf,Nat.mul_mod,Nat.add_mod]
  · simp [u,v,Df,Tf,Nat.mul_mod,Nat.add_mod]
  · change 1+u*v≡u+v+2^(a+d) [MOD 2^(a+d+1)]
    have w : 2^(a+d)=T*D := pow_add ..
    have eq : 1+u*v=u+v+T*D+(T*D*2)*z := by dsimp [u,v]; rw [Df]; ring
    rw [eq,pow_succ,w]; simp [Nat.ModEq]

end PrimeFactors.IncompleteDyadicSharpness
