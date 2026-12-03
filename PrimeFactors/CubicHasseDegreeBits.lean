import PrimeFactors.CubicHasseDegreeMeasurement

/-! Supplied low bits of the difference order can determine prime bits
directly or by a unique odd lift of a quadratic. -/
namespace PrimeFactors.CubicHasseDegreeBits
open CubicHasseDegreeDecoder

theorem odd_order {p q a : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q)
    (odd : Odd (order p q)) : p=2*(order p q)+1 := by
  obtain ⟨i,hi⟩:=odd
  rcases alternatives hp split band with eq|eq|eq <;> omega

private theorem unique_odd {w u v d : ℕ} (ou : Odd u) (ov : Odd v) (ed : Even d)
    (same : u*(u+d+1)≡v*(v+d+1) [MOD 2^w]) : u≡v [MOD 2^w] := by
  let R:=ZMod (2^w)
  have unit : IsUnit ((u+v+d+1:ℕ):R):=(ZMod.isUnit_iff_coprime ..).mpr <|
    Nat.Coprime.pow_right w (Nat.coprime_two_right.mpr (by
      obtain ⟨i,hi⟩:=ou;obtain ⟨j,hj⟩:=ov;obtain ⟨k,hk⟩:=ed;exact ⟨i+j+k+1,by omega⟩))
  have E:=(ZMod.natCast_eq_natCast_iff ..).mpr same
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul] at E
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  apply sub_eq_zero.mp
  apply unit.mul_left_eq_zero.mp
  push_cast
  linear_combination E

/-- At width w+1 the odd root is refined by testing one possible next bit. -/
def liftOdd (n d : ℕ) : ℕ→ℕ
  | 0 => 1
  | w+1 =>
    let x:=liftOdd n d w
    let m:=2^(w+1)
    if x*(x+d+1)%(2*m)=(2*n)%(2*m) then x else x+m

private theorem lifts (p m : ℕ) (pos : 0<m) :
    p%(2*m)=p%m ∨ p%(2*m)=p%m+m := by
  have rem := Nat.mod_mod_of_dvd p (show m∣2*m from dvd_mul_left ..)
  have cap := Nat.mod_lt p (show 0<2*m by omega)
  by_cases small : p%(2*m)<m
  · rw [Nat.mod_eq_of_lt small] at rem;exact Or.inl rem
  · rw [Nat.mod_eq_sub_mod (by omega : m≤p%(2*m)),Nat.mod_eq_of_lt (by omega : p%(2*m)-m<m)] at rem
    exact Or.inr (by omega)

/-- If the weighted quadratic is true modulo the target width, the root
can be obtained using one bit test at each successive width. -/
theorem lift_correct {p n d : ℕ} (odd : Odd p) (even : Even d) (w : ℕ)
    (root : p*(p+d+1)≡2*n [MOD 2^(w+1)]) : liftOdd n d w=p%2^(w+1) := by
  induction w with
  | zero => simpa [liftOdd,Nat.odd_iff] using (Nat.odd_iff.mp odd).symm
  | succ w ih =>
    let m:=2^(w+1)
    have pos : 0<m:=by dsimp only [m];positivity
    have twice : 2^(w+1+1)=2*m := by rw [pow_succ,Nat.mul_comm]
    rw [twice] at root ⊢
    have reduced : p*(p+d+1)≡2*n [MOD m] := root.of_dvd (dvd_mul_left ..)
    have old := ih reduced
    have op : Odd (p%m):=by
      rw [Nat.odd_iff,Nat.mod_mod_of_dvd _ (by dsimp only [m];exact dvd_pow_self 2 (by omega))]
      exact Nat.odd_iff.mp odd
    have bound := Nat.mod_lt p pos
    change (if liftOdd n d w*(liftOdd n d w+d+1)%(2*m)=(2*n)%(2*m) then liftOdd n d w else liftOdd n d w+m)=_
    rw [old];change (if (p%m)*((p%m)+d+1)%(2*m)=(2*n)%(2*m) then p%m else p%m+m)=_
    split
    · rename_i pass
      have eq := unique_odd (w:=w+1+1) op odd even (by rw [twice];exact (show (p%m)*((p%m)+d+1)≡2*n [MOD 2*m] from pass).trans root.symm)
      change (p%m)%2^(w+1+1)=p%2^(w+1+1) at eq
      rwa [twice,Nat.mod_eq_of_lt (by omega : p%m<2*m)] at eq
    · rename_i fail
      rcases lifts p m pos with eq|eq
      · have congr : p%m≡p [MOD 2*m]:=by change (p%m)%(2*m)=_;rw [Nat.mod_eq_of_lt (by omega : p%m<2*m),eq]
        exact (fail ((congr.mul ((congr.add_right d).add_right 1)).trans root)).elim
      · exact eq.symm

/-- When the order and N do not have the residues modulo four forced by
an ordinary prime gap, there are at most two possible low-bit strings. -/
theorem two_words {p q a : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q)
    (even : Even (order p q)) (off : (order p q)%4≠(p*q-1)%4) (w : ℕ) :
    let d:=order p q
    p%2^(w+1)=(2*d+1)%2^(w+1) ∨ p%2^(w+1)=liftOdd (p*q) d w := by
  let d:=order p q
  rcases alternatives hp split band with eq|eq|eq
  · exact Or.inl (congrArg (·%2^(w+1)) eq)
  · exfalso;apply off
    have p4 : p%4=1 ∨ p%4=3:=by omega
    have q4 : q%4=1 ∨ q%4=3:=by omega
    have rem := Nat.mul_mod p q 4
    rcases p4 with h|h <;> rcases q4 with j|j <;> rw [h,j] at rem <;> norm_num at rem <;> omega
  · right
    apply (lift_correct (show Odd p from ⟨3*a+2,by omega⟩) even w _).symm
    have exactRoot : p*(p+d+1)=2*(p*q) := by
      change 2*q=p+(d+1) at eq
      rw [show p+d+1=2*q by omega];ring
    rw [exactRoot]

end PrimeFactors.CubicHasseDegreeBits
