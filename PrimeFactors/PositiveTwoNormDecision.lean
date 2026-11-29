import PrimeFactors.ShortQuadraticRepresentatives
import PrimeFactors.SingleSquareSumModSixteen

/-! # A finite two-form test for the positive-two square decision

On the product branch n=7 modulo 8, a bounded linear relation to a square
root produces n=2y²−x². Multiplication by a unit of norm −1 gives the second
form n=u²−2v². Keeping the shorter portions of their coordinate ranges
gives a decision using only the public integer.
-/

namespace PrimeFactors.PositiveTwoNormDecision

open SingleSquareSumModSixteen

private theorem square_residue : ∀ i : Fin 8, i.val^2%8≠7 := by decide +kernel

private theorem not_square {n a : ℕ} (branch : n%8=7) : a^2≠n := by
  intro eq
  have forbidden := square_residue ⟨a%8,Nat.mod_lt _ (by decide)⟩
  have r := (Nat.mod_modEq a 8).pow 2
  exact forbidden ((show (a%8)^2%8=a^2%8 from r).trans (eq ▸ branch))

private theorem irrational {a b : ℕ} (nz : a≠0 ∨ b≠0) : a^2≠2*b^2 := by
  intro e
  have bn : b≠0 := by
    rintro rfl
    simp only [Nat.zero_pow (by decide : 0<2),mul_zero,pow_eq_zero_iff (by decide : 2≠0)] at e
    tauto
  have h := congrArg (fun v : ℕ => v.factorization 2) e
  simp only [Nat.factorization_mul (by decide : 2≠0) (pow_ne_zero 2 bn),Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Nat.prime_two.factorization_self] at h
  omega

/-- A short relation to the supplied root must have norm exactly −n.
The bounds exclude all other nonzero multiples of n. -/
theorem reduced {n : ℕ} (branch : n%8=7) (square : IsSquare (2:ZMod n)) :
    ∃ x y : ℕ, x<y ∧ y≤n.sqrt ∧ x^2+n=2*y^2 := by
  obtain ⟨r,hr⟩ := square
  have root : r^2=2 := by simpa only [pow_two] using hr.symm
  have np : 0<n := by omega
  obtain ⟨x,y,nz,xb,yb,rel⟩ := ShortQuadraticRepresentatives.short_relation np r
  have strict := lt_of_le_of_ne (Nat.sqrt_le' n) (not_square branch)
  have xs := (Nat.pow_le_pow_left xb 2).trans_lt strict
  have ys := (Nat.pow_le_pow_left yb 2).trans_lt strict
  have xi : x^2<(n:ℤ) := by
    have e : (x.natAbs:ℤ)^2<n := by exact_mod_cast xs
    simpa only [Int.natCast_natAbs,sq_abs] using e
  have yi : y^2<(n:ℤ) := by
    have e : (y.natAbs:ℤ)^2<n := by exact_mod_cast ys
    simpa only [Int.natCast_natAbs,sq_abs] using e
  have divides : (n:ℤ)∣x^2-2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    push_cast
    rw [rel,mul_pow,root]
    ring
  obtain ⟨k,hk⟩ := divides
  have pn : (0:ℤ)<n := by exact_mod_cast np
  have lower : (n:ℤ)*(-2)<n*k := by nlinarith only [hk,yi,sq_nonneg x]
  have upper : (n:ℤ)*k<n*1 := by nlinarith only [hk,xi,sq_nonneg y]
  have kl := (mul_lt_mul_left pn).mp lower
  have ku := (mul_lt_mul_left pn).mp upper
  have ne : x.natAbs≠0 ∨ y.natAbs≠0 := by simpa only [ne_eq,Int.natAbs_eq_zero] using nz
  have irr := irrational ne
  have kk : k= -1 := by
    apply (show k= -1 ∨ k=0 by omega).resolve_right
    intro zero
    have zi : x^2=2*y^2 := by rw [zero,mul_zero] at hk; omega
    apply irr
    exact_mod_cast (show (x.natAbs:ℤ)^2=2*(y.natAbs:ℤ)^2 by simpa only [Int.natCast_natAbs,sq_abs] using zi)
  have e : x.natAbs^2+n=2*y.natAbs^2 := by
    rw [kk,mul_neg_one] at hk
    exact_mod_cast (show (x.natAbs:ℤ)^2+n=2*(y.natAbs:ℤ)^2 by
      simp only [Int.natCast_natAbs,sq_abs]; omega)
  exact ⟨_,_,(Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp (by omega : x.natAbs^2<y.natAbs^2),yb,e⟩

/-- The two chart coordinates are bounded above and below using only n. -/
def EvenChart (n : ℕ) : Prop := ∃ y x : ℕ,
    (n/2).sqrt<y ∧ y≤(4*n/7).sqrt ∧ y%2=0 ∧ x^2+n=2*y^2

def OddChart (n : ℕ) : Prop := ∃ u v : ℕ,
    n.sqrt<u ∧ u≤(9*n/7).sqrt ∧ u^2%16=(n+2)%16 ∧ u^2=n+2*v^2

private theorem mod_table : ∀ x y : Fin 8,
    (x.val^2+7)%8=(2*y.val^2)%8 → x.val%2=1 ∧ y.val%2=0 := by decide +kernel

private theorem parities {x y n : ℕ} (br : n%8=7) (eq : x^2+n=2*y^2) :
    x%2=1 ∧ y%2=0 := by
  have lx := Nat.mod_modEq x 8
  have ly := Nat.mod_modEq y 8
  have n7 : n≡7 [MOD 8] := br
  have e := ((lx.pow 2).add n7.symm).trans (((congrArg (fun k : ℕ => k%8) eq)).trans
    (((ly.pow 2).mul_left 2).symm))
  have t := mod_table ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩ e
  simpa only [show x%8%2=x%2 from lx.of_dvd (by decide),show y%8%2=y%2 from ly.of_dvd (by decide)] using t

private theorem odd_square {v : ℕ} (odd : v%2=1) : v^2≡1 [MOD 8] := by
  have table : ∀ i : Fin 8, i.val%2=1 → i.val^2%8=1 := by decide +kernel
  have r := Nat.mod_modEq v 8
  have evenMod : (v%8)%2=v%2 := r.of_dvd (by decide)
  exact (r.pow 2).symm.trans (table ⟨v%8,Nat.mod_lt _ (by decide)⟩ (evenMod.trans odd))

private theorem split {n x y : ℕ} (br : n%8=7) (xy : x<y) (eq : x^2+n=2*y^2) :
    EvenChart n ∨ OddChart n := by
  have ⟨xp,yp⟩ := parities br eq
  have pos : 0<x^2 := pow_pos (by omega : 0<x) 2
  by_cases small : 2*x≤y
  · have bound := Nat.pow_le_pow_left small 2
    exact Or.inl ⟨y,x,Nat.sqrt_lt'.mpr (by omega),Nat.le_sqrt'.mpr (by
      rw [Nat.le_div_iff_mul_le (by decide : 0<7)]
      nlinarith only [eq,bound]),yp,eq⟩
  obtain ⟨v,hy⟩ := Nat.exists_eq_add_of_le xy.le
  let u := y+v
  have vv : 0<v := by omega
  have vo : v%2=1 := by omega
  have form : u^2=n+2*v^2 := by
    dsimp [u]; rw [hy] at eq ⊢; nlinarith only [eq]
  have cap : 7*u^2≤9*n := by
    have gap : v≤x := by omega
    have nval : n=x^2+4*x*v+2*v^2 := by rw [hy] at eq; nlinarith only [eq]
    have w₁ := Nat.mul_le_mul_right x gap
    have w₂ := Nat.mul_le_mul_left v gap
    dsimp [u]; rw [hy,nval]; nlinarith only [w₁,w₂]
  have odd := (odd_square vo).mul_left' 2
  have r : u^2≡n+2 [MOD 16] := by
    rw [form]; simpa using odd.add_left n
  exact Or.inr ⟨u,v,Nat.sqrt_lt'.mpr (by have p := pow_pos vv 2; omega),
    Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le (by decide : 0<7)).mpr (by omega)),r,form⟩

/-- On this residue class the union of both bounded charts is equivalent to
the modular square decision for squarefree n. Each accepted point gives a norm
certificate independently of how it was found. -/
theorem square_iff {n : ℕ} (sf : Squarefree n) (br : n%8=7) :
    IsSquare (2:ZMod n) ↔ EvenChart n ∨ OddChart n := by
  constructor
  · intro square
    obtain ⟨x,y,xy,_,h⟩ := reduced br square
    exact split br xy h
  · rintro (⟨y,x,_,_,_,e⟩|⟨u,v,_,_,_,e⟩)
    · have norm : ((x:ℤ)^2-2*(y:ℤ)^2).natAbs=n := by
        have h : (x:ℤ)^2-2*(y:ℤ)^2= -(n:ℤ) := by zify at e; omega
        rw [h,Int.natAbs_neg,Int.natAbs_natCast]
      simpa using (ShortQuadraticRepresentatives.of_norm sf norm).2
    · have norm : ((u:ℤ)^2-2*(v:ℤ)^2).natAbs=n := by
        have h : (u:ℤ)^2-2*(v:ℤ)^2=n := by zify at e; omega
        rw [h,Int.natAbs_natCast]
      simpa using (ShortQuadraticRepresentatives.of_norm sf norm).2

end PrimeFactors.PositiveTwoNormDecision
