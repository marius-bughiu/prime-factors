import PrimeFactors.ShortOddBilinearRelations

/-! # Clearing the common factor two in odd bilinear resultants -/

namespace PrimeFactors.OddBilinearCoefficientHeight

open Finset BilinearRelationIntersection ShortOddBilinearRelations
open Polynomial hiding eval
open private PrimeFactors.ShortOddBilinearRelations.minor_bound PrimeFactors.ShortOddBilinearRelations.cast_ne
  from PrimeFactors.ShortOddBilinearRelations

private theorem minor_even {f g : Form ℤ} (fo : OddEntries f) (go : OddEntries g) (i j k l : Fin 4) :
    Even (f i*g j-g k*f l):=((fo i).mul (go j)).sub_odd ((go k).mul (fo l))

private theorem double_half {n : ℤ} (even : Even n) : 2*(n/2)=n := by obtain ⟨k,e⟩:=even; omega

private theorem half_bound {n a : ℤ} (even : Even n) (cap : |n|≤2*a) : |n/2|≤a := by
  obtain ⟨lo,hi⟩:=abs_le.mp cap; have:=double_half even; rw [abs_le]; omega

theorem halving {f g : Form ℤ} (fo : OddEntries f) (go : OddEntries g) :
    2*(constant f g/2)=constant f g ∧ 2*(linear f g/2)=linear f g ∧ 2*(leading f g/2)=leading f g := by
  refine ⟨double_half (minor_even fo go 0 3 0 3),double_half ?_,double_half (minor_even fo go 2 1 2 1)⟩
  rw [linear,show f 0*g 1+f 2*g 3-g 0*f 1-g 2*f 3=
    (f 0*g 1-g 0*f 1)+(f 2*g 3-g 2*f 3) by ring]
  exact (minor_even fo go 0 1 0 1).add (minor_even fo go 2 3 2 3)

theorem half_heights {R : ℕ} {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (fo : OddEntries f) (go : OddEntries g) :
    |constant f g/2|≤(R:ℤ)^2 ∧ |linear f g/2|≤2*(R:ℤ)^2 ∧ |leading f g/2|≤(R:ℤ)^2 := by
  obtain ⟨a,b,c⟩:=heights fs gs
  obtain ⟨A,B,C⟩:=halving fo go
  exact ⟨half_bound (even_iff_two_dvd.mpr ⟨_,A.symm⟩) a,
    half_bound (even_iff_two_dvd.mpr ⟨_,B.symm⟩) (by linarith only [b]),
    half_bound (even_iff_two_dvd.mpr ⟨_,C.symm⟩) c⟩

private theorem two_ne {p : ℕ} (pbig : 2<p) : (2:ZMod p)≠0 := by
  intro zero
  have div : p∣2:=(ZMod.natCast_zmod_eq_zero_iff_dvd 2 p).mp (by norm_cast at zero ⊢)
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) pbig) div

/-- All minors are even. A nonzero integer minor remains nonzero after halving
and reduction as soon as the odd prime exceeds R². -/
theorem rank {p R : ℕ} [Fact p.Prime] {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (fo : OddEntries f) (go : OddEntries g) (ind : Independent f g) (pbig : 2<p) (room : R^2<p) :
    Independent (reduce p f) (reduce p g) := by
  obtain ⟨i,j,ne⟩:=ind
  let m:=f i*g j-g i*f j
  have nz : m≠0:=sub_ne_zero.mpr (by simpa only [mul_comm (g i) (f j)] using ne)
  have parity : Even m:=minor_even fo go i j i j
  have twice:=double_half parity
  have bs:=half_bound parity (PrimeFactors.ShortOddBilinearRelations.minor_bound fs gs i j i j)
  have small : |m/2|<p := bs.trans_lt (by exact_mod_cast room)
  have hn : m/2≠0:=fun z=>nz (by rw [←twice,z,mul_zero])
  have cast:=(PrimeFactors.ShortOddBilinearRelations.cast_ne hn small)
  have nonzero : (m:ZMod p)≠0 := by
    rw [←twice,Int.cast_mul,Int.cast_ofNat]; exact mul_ne_zero (two_ne pbig) cast
  refine ⟨i,j,fun same=>nonzero ?_⟩
  dsimp only [m]; push_cast; dsimp only [reduce] at same; rw [same,mul_comm (g i:ZMod p),sub_self]

noncomputable def halfEliminant (f g : Form ℤ) : ℤ[X] :=
  C (constant f g/2)+C (linear f g/2)*X+C (leading f g/2)*X^2

/-- The half-height polynomial is a genuine prime-field coordinate constraint. -/
theorem half_root {p : ℕ} [Fact p.Prime] {f g : Form ℤ} (fo : OddEntries f) (go : OddEntries g)
    (pbig : 2<p) {x y : ZMod p} (sol : Common (reduce p f) (reduce p g) x y) :
    ((halfEliminant f g).map (Int.castRingHom (ZMod p))).IsRoot x := by
  obtain ⟨a,b,c⟩:=halving fo go
  have a' : (2:ZMod p)*((constant f g/2:ℤ):ZMod p)=constant (reduce p f) (reduce p g):=by
    simpa only [constant,reduce,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ→ZMod p) a
  have b' : (2:ZMod p)*((linear f g/2:ℤ):ZMod p)=linear (reduce p f) (reduce p g):=by
    simpa only [linear,reduce,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ→ZMod p) b
  have c' : (2:ZMod p)*((leading f g/2:ℤ):ZMod p)=leading (reduce p f) (reduce p g):=by
    simpa only [leading,reduce,Int.cast_mul,Int.cast_sub,Int.cast_ofNat] using congrArg (Int.cast : ℤ→ZMod p) c
  have root:=(BilinearRelationIntersection.root sol).1
  simp only [IsRoot,eliminant,Polynomial.eval_add,eval_C,eval_mul,eval_X,eval_pow] at root
  simp only [IsRoot,halfEliminant,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    map_C,map_X,Polynomial.eval_add,eval_mul,eval_C,eval_X,eval_pow,Int.coe_castRingHom]
  apply (mul_eq_zero.mp (show (2:ZMod p)*_=0 from ?_)).resolve_left (two_ne pbig)
  linear_combination root+a'+x*b'+x^2*c'

theorem isolated {p R : ℕ} [Fact p.Prime] {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (fo : OddEntries f) (go : OddEntries g) (ind : Independent f g) (pbig : 2<p) (room : R^2<p)
    (S : Finset (ZMod p×ZMod p)) (inside : ∀z∈S, Common (reduce p f) (reduce p g) z.1 z.2)
    (away : ∀z∈S, ¬ShortRatio p R z.1 ∧ ¬ShortRatio p R z.2) : S.card≤2 := by
  have rr:=Nat.le_self_pow (by decide : 2≠0) R
  have nz : f 1≠0:=by obtain ⟨j,hj⟩:=fo 1;omega
  exact isolated_at_field_rank fs (rank fs gs fo go ind pbig room)
    (PrimeFactors.ShortOddBilinearRelations.cast_ne nz ((fs 1).trans_lt (by exact_mod_cast rr.trans_lt room)))
    S inside away

end PrimeFactors.OddBilinearCoefficientHeight
