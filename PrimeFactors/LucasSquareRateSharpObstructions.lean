import PrimeFactors.LucasSquareRateSharp
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Infinite

/-! Simultaneous nonsquare values on an arithmetic progression for any
finite family of nondegenerate integer quadratics. -/
namespace PrimeFactors.LucasSquareRateSharpObstructions

open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private theorem nat_nonzero {n : ℕ} (hn : 0<n) (bound : n<p) : (n:ZMod p)≠0 := by
  intro zero
  exact (not_le_of_gt bound) (Nat.le_of_dvd hn ((ZMod.natCast_zmod_eq_zero_iff_dvd n p).mp zero))

/-- The nonzero translation of a scaled square cannot always be a square
over a prime field of cardinality greater than three. -/
private theorem shifted {A C : ZMod p} (big : 3<p) (an : A≠0) (cn : C≠0) :
    ∃x : ZMod p, ¬IsSquare (A*x^2+C) := by
  classical
  let S:=univ.image fun x : ZMod p=>x^2
  have mem (z : ZMod p) : z∈S ↔ IsSquare z:=by
    simp only [S,mem_image,mem_univ,true_and,IsSquare,pow_two,eq_comm]
  have sum_rule (f : ZMod p→ZMod p) (inj : Function.Injective f) (into : ∀x∈S, f x∈S) :
      ∑x∈S,f x=∑x∈S,x:=by
    have eq : S.image f=S:=eq_of_subset_of_card_le (image_subset_iff.mpr into) (by rw [card_image_of_injective _ inj])
    conv_rhs => rw [←eq,sum_image (fun _ _ _ _ e=>inj e)]
  have three : (3:ZMod p)≠0:=nat_nonzero (by decide : 0<3) big
  have two : (2:ZMod p)≠0:=nat_nonzero (n:=2) (by decide) (lt_trans (by decide : 2<3) big)
  have four : (4:ZMod p)≠0:=by rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero two two
  have four_in (x : ZMod p) (hx : x∈S) : 4*x∈S:=by
    obtain ⟨y,hy⟩:=(mem x).mp hx
    exact (mem _).mpr ⟨2*y,by rw [hy];ring⟩
  have balance:=sum_rule (fun x=>4*x) (fun _ _ eq=>mul_left_cancel₀ four eq) four_in
  rw [←mul_sum] at balance
  have zero : ∑x∈S,x=0:=(mul_eq_zero.mp (show 3*(∑x∈S,x)=0 by linear_combination balance)).resolve_left three
  have all_nonempty : S.Nonempty:=⟨0,(mem _).mpr IsSquare.zero⟩
  obtain ⟨y,hy⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n];omega)
  have proper : S⊂univ:=ssubset_univ_iff.mpr fun eq=>hy ((mem _).mp (eq ▸ mem_univ y))
  have card : S.card<p:=by simpa only [card_univ,ZMod.card] using card_lt_card proper
  have nonzero:=nat_nonzero (card_pos.mpr all_nonempty) card
  by_contra absent
  have all_sq (x : ZMod p) : IsSquare (A*x^2+C):=not_not.mp (fun no=>absent ⟨x,no⟩)
  have into (x : ZMod p) (hx : x∈S) : A*x+C∈S:=by
    obtain ⟨y,hy⟩:=(mem _).mp hx
    apply (mem _).mpr
    simpa only [hy,pow_two] using all_sq y
  have bp:=sum_rule (fun x=>A*x+C) (fun _ _ eq=>mul_left_cancel₀ an (add_right_cancel eq)) into
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,zero,mul_zero,zero_add] at bp
  rw [←mul_sum,zero,mul_zero,zero_add] at bp
  exact (mul_ne_zero nonzero cn) bp

structure Quadratic where
  a : ℤ
  b : ℤ
  c : ℤ

def Quadratic.eval (f : Quadratic) (x : ℤ) : ℤ := f.a*x^2+f.b*x+f.c
def Quadratic.disc (f : Quadratic) : ℤ := f.b^2-4*f.a*f.c

private theorem residue (f : Quadratic) (big : 3<p) (an : (f.a:ZMod p)≠0)
    (dn : (f.disc:ZMod p)≠0) : ∃x : ZMod p, ¬IsSquare ((f.a:ZMod p)*x^2+f.b*x+f.c) := by
  let A:ZMod p:=f.a
  let B:ZMod p:=f.b
  let C:ZMod p:=f.c
  let d:=C-B^2/(4*A)
  have two : (2:ZMod p)≠0:=nat_nonzero (n:=2) (by decide) (lt_trans (by decide : 2<3) big)
  have four : (4:ZMod p)≠0:=by rw [show (4:ZMod p)=2*2 by norm_num];exact mul_ne_zero two two
  have nz : d≠0:=by
    intro eq
    apply dn
    change C-B^2/(4*A)=0 at eq
    have az : A≠0:=an
    field_simp [az,four] at eq
    simp only [Quadratic.disc,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    change B^2-4*A*C=0
    linear_combination -eq
  obtain ⟨y,hy⟩:=shifted big an nz
  refine ⟨y-B/(2*A),?_⟩
  change ¬IsSquare (A*(y-B/(2*A))^2+B*(y-B/(2*A))+C)
  have az : A≠0:=an
  have eq : A*(y-B/(2*A))^2+B*(y-B/(2*A))+C=A*y^2+d:=by
    dsimp only [d];field_simp [az,two,four];ring
  rwa [eq]

private theorem int_nonzero {z : ℤ} (nz : z≠0) (small : z.natAbs<p) : (z:ZMod p)≠0 := by
  intro zero
  have dvd:=(ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp zero
  have nat : p∣z.natAbs:=by simpa using Int.natAbs_dvd_natAbs.mpr dvd
  exact (not_le_of_gt small) (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) nat)

/-- All earlier exclusions can be retained when blocking one more quadratic.
The common difference is positive, so the resulting natural inputs are unbounded. -/
theorem progression (fs : List Quadratic) (nondeg : ∀f∈fs, f.a≠0 ∧ f.disc≠0) :
    ∃c M : ℕ, 0<c ∧ 0<M ∧ ∀t : ℕ,∀f∈fs,¬IsSquare (f.eval (c+M*t:ℕ)) := by
  classical
  induction fs with
  | nil => exact ⟨1,1,by decide,by decide,by simp⟩
  | cons f fs ih =>
    obtain ⟨c,M,cp,mp,old⟩:=ih (fun g hg=>nondeg g (List.mem_cons_of_mem _ hg))
    obtain ⟨an,dn⟩:=nondeg f (by simp)
    obtain ⟨l,lb,lp⟩:=Nat.exists_infinite_primes (5+M+f.a.natAbs+f.disc.natAbs)
    letI : Fact l.Prime:=⟨lp⟩
    obtain ⟨x,block⟩:=residue (p:=l) f (by omega) (int_nonzero an (by omega)) (int_nonzero dn (by omega))
    have unit : (M:ZMod l)≠0:=nat_nonzero mp (by omega)
    let v:ZMod l:=(x-c)/M
    have reach : (c:ZMod l)+M*v=x:=by dsimp only [v];field_simp
    refine ⟨c+M*v.val,M*l,by positivity,Nat.mul_pos mp lp.pos,?_⟩
    intro t g hg
    rcases List.mem_cons.mp hg with rfl|prior
    · rintro ⟨w,hw⟩
      have red : ((c+M*v.val+M*l*t:ℕ):ZMod l)=x:=by push_cast;simpa using reach
      apply block
      refine ⟨(w:ZMod l),?_⟩
      have eq:=congrArg (Int.castRingHom (ZMod l)) hw
      simpa only [Quadratic.eval,map_add,map_mul,map_pow,Int.coe_castRingHom,Int.cast_natCast,red] using eq
    · simpa only [show c+M*v.val+M*l*t=c+M*(v.val+l*t) by ring] using old (v.val+l*t) g prior

end PrimeFactors.LucasSquareRateSharpObstructions
