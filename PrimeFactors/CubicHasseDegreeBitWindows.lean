import PrimeFactors.CubicHasseDegreeBits

/-! Precisely which low bits enter the odd quadratic lift, and one
case where the other quadratic has many compatible low-bit words. -/
namespace PrimeFactors.CubicHasseDegreeBitWindows
open CubicHasseDegreeDecoder CubicHasseDegreeBits

theorem lift_congr {n n' d d' : ℕ} (w : ℕ) (hn : n≡n' [MOD 2^(w+1)])
    (hd : d≡d' [MOD 2^(w+1)]) : liftOdd n d w=liftOdd n' d' w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    let m:=2^(w+1)
    have twice : 2^(w+1+1)=2*m := by rw [pow_succ,Nat.mul_comm]
    rw [twice] at hn hd
    have prev:=ih (hn.of_dvd (dvd_mul_left ..)) (hd.of_dvd (dvd_mul_left ..))
    let x:=liftOdd n' d' w
    have congr : x*(x+d+1)≡x*(x+d'+1) [MOD 2*m]:=(hd.add_left x |>.add_right 1).mul_left x
    have test : (x*(x+d+1)%(2*m)=(2*n)%(2*m)) ↔ (x*(x+d'+1)%(2*m)=(2*n')%(2*m)) :=
      ⟨fun h=>congr.symm.trans ((show x*(x+d+1)≡2*n [MOD 2*m] from h).trans (hn.mul_left 2)),
       fun h=>congr.trans ((show x*(x+d'+1)≡2*n' [MOD 2*m] from h).trans (hn.mul_left 2).symm)⟩
    simp only [liftOdd,prev]
    change (if x*(x+d+1)%(2*m)=(2*n)%(2*m) then x else x+m)=_
    rw [if_congr test rfl rfl]

theorem extra_bit {p q a r w : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q)
    (odd : Odd (order p q)) (bits : order p q≡r [MOD 2^w]) : p≡2*r+1 [MOD 2^(w+1)] := by
  rw [odd_order hp split band odd,pow_succ']
  exact (bits.mul_left' 2).add_right 1

/-- The order word can be supplied already reduced. Its higher bits are
irrelevant to the two candidate words at this width. -/
theorem supplied {p q a r : ℕ} (hp : p=6*a+5) (split : q%6=1) (band : p<2*q) (w : ℕ)
    (bits : order p q≡r [MOD 2^(w+2)]) (even : r%2=0) (off : r%4≠(p*q-1)%4) :
    p%2^(w+2)=(2*r+1)%2^(w+2) ∨ p%2^(w+2)=liftOdd (p*q) r (w+1) := by
  have four : 4∣2^(w+2):=by rw [pow_add];exact dvd_mul_left ..
  have two : 2∣2^(w+2):=dvd_trans (by decide : 2∣4) four
  have low : (order p q)%4=r%4:=bits.of_dvd four
  have parity : (order p q)%2=r%2:=bits.of_dvd two
  have ed : Even (order p q):=Nat.even_iff.mpr (parity.trans even)
  rcases two_words hp split band ed (by rwa [low]) (w+1) with first|second
  · exact Or.inl (first.trans ((bits.mul_left 2).add_right 1))
  · exact Or.inr (second.trans (lift_congr _ Nat.ModEq.rfl bits))

/-- For D=2u and N≡−u² modulo m², the gap branch reduces exactly to
one congruence modulo m. This can leave m different words modulo m². -/
theorem singular_gap {n u m x : ℕ} (sing : n+u^2≡0 [MOD m^2]) :
    x*(x+2*u)≡n [MOD m^2] ↔ m∣x+u := by
  have complete : (x+u)^2=x*(x+2*u)+u^2:=by ring
  rw [←Nat.pow_dvd_pow_iff (n:=2) (by decide : 2≠0),←Nat.modEq_zero_iff_dvd,complete]
  constructor
  · intro root;exact (root.add_right (u^2)).trans sing
  · intro root;exact Nat.ModEq.add_right_cancel' _ (root.trans sing.symm)

end PrimeFactors.CubicHasseDegreeBitWindows
