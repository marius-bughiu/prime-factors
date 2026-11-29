import Mathlib.NumberTheory.Pell
import PrimeFactors.PellCycles
import PrimeFactors.RealQuadraticClassFour
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic

/-! # What the least positive Pell solution reads

For n equal to one or two modulo four, halving the two neighbors of the first
coordinate gives consecutive coprime integers. Minimality excludes putting
the entire radicand on the smaller neighbor. Putting it on the larger
neighbor supplies a negative Pell solution. An intermediate gcd is a
proper divisor. All coordinates here are in the order ℤ[√n].
-/

namespace PrimeFactors.FundamentalPellReading

private theorem square_parts {a b n z : ℕ} (pos : 0<n) (cop : a.Coprime b)
    (eq : a*b=n*z^2) (div : n∣a) :
    ∃ u v : ℕ, a=n*u^2 ∧ b=v^2 := by
  obtain ⟨c,rfl⟩ := div
  have cCop : c.Coprime b := cop.coprime_dvd_left (dvd_mul_left c n)
  have small : c*b=z^2 := Nat.eq_of_mul_eq_mul_left pos (by simpa [Nat.mul_assoc] using eq)
  have sq : IsSquare (c*b) := (isSquare_iff_exists_sq _).mpr ⟨z,small⟩
  obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq _).mp (pellCycles_private cCop sq)
  obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq _).mp
    (pellCycles_private cCop.symm (by simpa [Nat.mul_comm] using sq))
  exact ⟨u,v,by rw [hu],hv⟩

private theorem parity {x y n : ℕ} (one : n%4=1 ∨ n%4=2) (eq : x^2=1+n*y^2) :
    x%2=1 ∧ y%2=0 := by
  have h := congrArg (·%4) eq
  simp only [Nat.add_mod 1 _, Nat.mul_mod n _, Nat.mod_mod,
    Nat.pow_mod x, Nat.pow_mod y] at h
  have hx := Nat.mod_lt x (by decide : 0<4)
  have hy := Nat.mod_lt y (by decide : 0<4)
  have xs : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
  have ys : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
  rcases one with br|br <;> rcases xs with h₁|h₁|h₁|h₁ <;> rcases ys with h₂|h₂|h₂|h₂ <;>
    norm_num [br,h₁,h₂] at h <;> omega

/-- On the least positive solution a gcd on the smaller half is proper, or
the larger half yields an explicit solution of x² − n y² = −1. -/
theorem descent {n : ℕ} (one : n%4=1 ∨ n%4=2) (size : 1<n)
    {a : Pell.Solution₁ (n:ℤ)} (fund : Pell.IsFundamental a) :
    let h := a.x.toNat/2
    (1 < h.gcd n ∧ h.gcd n < n) ∨
      (h.Coprime n ∧ ∃ u v : ℕ, h=u^2 ∧ h+1=n*v^2) := by
  set x := a.x.toNat
  set y := a.y.toNat
  have hx : (x:ℤ)=a.x := Int.toNat_of_nonneg fund.x_pos.le
  have hy : (y:ℤ)=a.y := Int.toNat_of_nonneg fund.2.1.le
  have xp : 1<x := by exact_mod_cast (show (1:ℤ)<x by rw [hx]; exact fund.1)
  have eq : x^2=1+n*y^2 := by
    exact_mod_cast (show (x:ℤ)^2=1+(n:ℤ)*(y:ℤ)^2 by rw [hx,hy]; exact a.prop_x)
  obtain ⟨xo,ye⟩ := parity one eq
  set h := x/2
  set z := y/2
  have xform : x=2*h+1 := by dsimp [h]; omega
  have yform : y=2*z := by dsimp [z]; omega
  have prod : h*(h+1)=n*z^2 := by rw [xform,yform] at eq; nlinarith only [eq]
  have cop : h.Coprime (h+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right h)
  have nd : n∣h*(h+1) := prod ▸ dvd_mul_right ..
  change (1<h.gcd n ∧ h.gcd n<n) ∨ (h.Coprime n ∧ _)
  by_cases c : h.Coprime n
  · right
    obtain ⟨v,u,hu,hv⟩ := square_parts (by omega) cop.symm
      (by rw [Nat.mul_comm (h+1) h]; exact prod) (c.symm.dvd_of_dvd_mul_left nd)
    exact ⟨c,u,v,hv,hu⟩
  · left
    have gp := Nat.gcd_pos_of_pos_right h (by omega : 0<n)
    have gn := Nat.le_of_dvd (by omega : 0<n) (Nat.gcd_dvd_right h n)
    refine ⟨by change h.gcd n≠1 at c; omega, lt_of_le_of_ne gn ?_⟩
    intro all
    have nh : n∣h := all ▸ Nat.gcd_dvd_left h n
    obtain ⟨u,v,hu,hv⟩ := square_parts (by omega) cop prod nh
    have pos : 1<v := by by_contra! bad; interval_cases v <;> omega
    have why : (v:ℤ)^2-(n:ℤ)*(u:ℤ)^2=1 := by
      have heq : v^2=n*u^2+1 := by omega
      exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show v^2=1+n*u^2 by omega))
    let b := Pell.Solution₁.mk (v:ℤ) (u:ℤ) why
    have smaller := fund.x_le_x (a := b) (by change (1:ℤ)<v; exact_mod_cast pos)
    change a.x≤(v:ℤ) at smaller
    rw [←hx] at smaller
    have big : x≤v := by exact_mod_cast smaller
    nlinarith only [hv,xform,big,pos,Nat.one_le_iff_ne_zero.mpr (by omega : v≠0),
      Nat.mul_le_mul_right v (show 1≤v by omega)]

/-- When minus one is a nonsquare modulo the radicand, the fundamental
solution always has an intermediate gcd. This leaves the cost of obtaining
a fundamental unit explicit. -/
theorem nonresidue {n : ℕ} (one : n%4=1 ∨ n%4=2) (size : 1<n) (no : ¬IsSquare (-1:ZMod n))
    {a : Pell.Solution₁ (n:ℤ)} (fund : Pell.IsFundamental a) :
    let g := (a.x.toNat/2).gcd n
    1<g ∧ g<n ∧ g∣n := by
  rcases descent one size fund with proper | ⟨_,u,v,h₁,h₂⟩
  · exact ⟨proper.1,proper.2,Nat.gcd_dvd_right ..⟩
  · have eq : (u:ZMod n)^2+1=(n:ZMod n)*(v:ZMod n)^2 := by
      simpa using congrArg (fun t:ℕ => (t:ZMod n)) (show u^2+1=n*v^2 by omega)
    rw [ZMod.natCast_self,zero_mul] at eq
    exact (no ⟨u,by rw [←sq]; exact (eq_neg_of_add_eq_zero_left eq).symm⟩).elim

/-- Modulo the radicand the first coordinate of a product is the product of
first coordinates. The cross term is a multiple of the radicand. -/
theorem power_x (n : ℕ) (a : Pell.Solution₁ (n:ℤ)) (k : ℕ) :
    ((a^k).x:ZMod n)=(a.x:ZMod n)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Pell.Solution₁.x_mul]
    push_cast
    simp [ih]

/-- Even powers erase the reading and odd powers preserve it. Only one
residue of the first coordinate is needed for this comparison. -/
theorem power_parity (n : ℕ) (a : Pell.Solution₁ (n:ℤ)) (j : ℕ) :
    ((a^(2*j)).x:ZMod n)=1 ∧ ((a^(2*j+1)).x:ZMod n)=(a.x:ZMod n) := by
  have ident : (a.x:ZMod n)^2=1 := by
    have e := congrArg (fun t:ℤ => (t:ZMod n)) a.prop_x
    push_cast at e
    simpa using e
  rw [power_x,power_x,pow_succ,pow_mul,ident,one_pow,one_mul]
  exact ⟨rfl,rfl⟩

private theorem base_even {n : ℕ} (br : n%4=1 ∨ n%4=2)
    {a : Pell.Solution₁ (n:ℤ)} (fund : Pell.IsFundamental a) : Even a.y := by
  have hx := Int.toNat_of_nonneg fund.x_pos.le
  have hy := Int.toNat_of_nonneg fund.2.1.le
  have eq : a.x.toNat^2=1+n*a.y.toNat^2 := by
    exact_mod_cast (show (a.x.toNat:ℤ)^2=1+(n:ℤ)*(a.y.toNat:ℤ)^2 by
      rw [hx,hy]; exact a.prop_x)
  have ev := (parity br eq).2
  obtain ⟨u,hu⟩ := Nat.even_iff.mpr ev
  exact ⟨u,by rw [←hy,hu]; push_cast; rfl⟩

private theorem n_times_y {n : ℕ} {a : Pell.Solution₁ (n:ℤ)} (ev : Even a.y) :
    (n:ZMod (2*n))*(a.y:ZMod (2*n))=0 := by
  obtain ⟨v,hv⟩ := ev
  calc
    _ = ((2*n:ℕ):ZMod (2*n))*(v:ZMod (2*n)) := by rw [hv]; push_cast; ring
    _ = 0 := by rw [ZMod.natCast_self,zero_mul]

private theorem power_twice {n : ℕ} {a : Pell.Solution₁ (n:ℤ)} (ev : Even a.y) (k : ℕ) :
    ((a^k).x:ZMod (2*n))=(a.x:ZMod (2*n))^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Pell.Solution₁.x_mul]
    push_cast
    rw [ih]
    linear_combination ((a^k).y:ZMod (2*n))*n_times_y ev

/-- The least positive solution in the order ℤ[√n] decides negative Pell
from a residue modulo 2n, even when n is even. -/
theorem negative_iff {n : ℕ} (br : n%4=1 ∨ n%4=2) (size : 1<n)
    {a : Pell.Solution₁ (n:ℤ)} (fund : Pell.IsFundamental a) :
    (∃ u v : ℕ, u^2+1=n*v^2) ↔ (a.x:ZMod (2*n)) = -1 := by
  have ev := base_even br fund
  have baseSq : (a.x:ZMod (2*n))^2=1 := by
    have eq := congrArg (fun t:ℤ => (t:ZMod (2*n))) a.prop_x
    push_cast at eq
    linear_combination eq + (a.y:ZMod (2*n))*n_times_y ev
  constructor
  · rintro ⟨u,v,eq⟩
    let x : ℤ := 2*(u:ℤ)^2+1
    let y : ℤ := 2*(u:ℤ)*(v:ℤ)
    have norm : (u:ℤ)^2+1=(n:ℤ)*(v:ℤ)^2 := by exact_mod_cast eq
    have sq : x^2-(n:ℤ)*y^2=1 := by
      dsimp [x,y]
      linear_combination 4*(u:ℤ)^2*norm
    let b := Pell.Solution₁.mk x y sq
    obtain ⟨k,hk⟩ := fund.eq_pow_of_nonneg (a := b)
      (by change 0<2*(u:ℤ)^2+1; positivity) (by change 0≤2*(u:ℤ)*(v:ℤ); positivity)
    have residue : (b.x:ZMod (2*n)) = -1 := by
      have id : x = (2*n:ℕ)*(v:ℤ)^2-1 := by dsimp [x]; push_cast; linarith only [norm]
      change (x:ZMod (2*n)) = -1
      rw [id,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,Int.cast_one,zero_sub]
    rw [hk,power_twice ev] at residue
    rcases Nat.even_or_odd k with ⟨j,hj⟩|⟨j,hj⟩
    · rw [show k=2*j by omega,pow_mul,baseSq,one_pow] at residue
      have two : ((2:ℕ):ZMod (2*n))=0 := by
        norm_num; linear_combination residue
      have dvd := (ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp two
      exact False.elim ((not_le.mpr (by omega : 2<2*n)) (Nat.le_of_dvd (by decide) dvd))
    · simpa [show k=2*j+1 by omega,pow_succ,pow_mul,baseSq] using residue
  · intro residue
    have hx := Int.toNat_of_nonneg fund.x_pos.le
    have c : 2*n∣a.x.toNat+1 := by
      rw [←ZMod.natCast_zmod_eq_zero_iff_dvd]
      push_cast
      have co := congrArg (fun t:ℤ => (t:ZMod (2*n))) hx
      have cast : (a.x.toNat:ZMod (2*n))=(a.x:ZMod (2*n)) := by simpa only [Int.cast_natCast] using co
      rw [cast,residue,neg_add_cancel]
    have xo : a.x.toNat%2=1 := by
      have hy := Int.toNat_of_nonneg fund.2.1.le
      have eq : a.x.toNat^2=1+n*a.y.toNat^2 := by
        exact_mod_cast (show (a.x.toNat:ℤ)^2=1+(n:ℤ)*(a.y.toNat:ℤ)^2 by rw [hx,hy]; exact a.prop_x)
      exact (parity br eq).1
    have dv : n∣a.x.toNat/2+1 := by
      apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
      convert c using 1; omega
    have cop : (a.x.toNat/2).Coprime n :=
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).coprime_dvd_right dv
    rcases descent br size fund with proper|⟨_,u,v,h₁,h₂⟩
    · exact False.elim (by have one := cop.gcd_eq_one; omega)
    · exact ⟨u,v,by omega⟩

/-- An arbitrary positive norm-one solution with first coordinate outside
the two signs modulo 2n rules out every integral solution of negative Pell.
The witness itself need not be fundamental. -/
theorem positive_excludes_negative {n : ℕ} (br : n%4=1 ∨ n%4=2) (size : 1<n)
    (b : Pell.Solution₁ (n:ℤ)) (bx : 1<b.x) (byy : 0≤b.y)
    (nontrivial : (b.x:ZMod (2*n))≠1 ∧ (b.x:ZMod (2*n))≠-1) :
    ¬∃ u v : ℕ, u^2+1=n*v^2 := by
  rintro neg
  obtain ⟨a,fund⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (b.d_pos_of_one_lt_x bx) (b.d_nonsquare_of_one_lt_x bx)
  have sign := (negative_iff br size fund).mp neg
  obtain ⟨k,hk⟩ := fund.eq_pow_of_nonneg (a := b) (lt_trans (by decide) bx) byy
  rw [hk,power_twice (base_even br fund),sign] at nontrivial
  rcases Nat.even_or_odd k with even|odd
  · exact nontrivial.1 even.neg_one_pow
  · exact nontrivial.2 odd.neg_one_pow

private theorem natural_negative (N : ℕ) :
    RealQuadraticClassFour.negativePell N ↔ ∃ u v : ℕ, u^2+1=(2*N)*v^2 := by
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x.natAbs,y.natAbs,?_⟩
    have eq : (x.natAbs:ℤ)^2+1=(2*(N:ℤ))*(y.natAbs:ℤ)^2 := by
      rw [Int.natAbs_sq,Int.natAbs_sq]; linarith only [h]
    exact_mod_cast eq
  · rintro ⟨u,v,h⟩
    exact ⟨u,v,by
      have eq : (u:ℤ)^2+1=2*(N:ℤ)*(v:ℤ)^2 := by exact_mod_cast h
      linarith only [eq]⟩

/-- In the second real field the unit-index correction can be read from
one residue of the first norm-one coordinate and the ordinary class number. -/
theorem narrow_from_residue {N : ℕ} (one : N%8=1) (size : 1<N)
    {a : Pell.Solution₁ ((2*N:ℕ):ℤ)} (fund : Pell.IsFundamental a) :
    RealQuadraticClassFour.narrow N =
      (if (a.x:ZMod (2*(2*N))) = -1 then 1 else 2)*RealQuadraticClassFour.ordinary N := by
  classical
  have neg : RealQuadraticClassFour.negativePell N ↔ (a.x:ZMod (2*(2*N))) = -1 :=
    (natural_negative N).trans (negative_iff (Or.inr (by omega)) (by omega) fund)
  simp only [RealQuadraticClassFour.narrow,neg]

/-- At 697 an ordinary positive solution alone rules out negative norm;
at 985 one explicit negative solution proves it. -/
theorem controls :
    ¬RealQuadraticClassFour.negativePell 697 ∧ RealQuadraticClassFour.negativePell 985 := by
  constructor
  · rw [natural_negative]
    let b : Pell.Solution₁ (1394:ℤ) := Pell.Solution₁.mk 12545 336 (by decide)
    exact positive_excludes_negative (n:=1394) (by decide) (by decide) b
      (by decide) (by decide) (by decide +kernel)
  · exact ⟨577,13,by decide⟩

end PrimeFactors.FundamentalPellReading
