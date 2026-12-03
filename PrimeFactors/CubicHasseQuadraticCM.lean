import PrimeFactors.CubicHasseQuadraticCMField
import Mathlib.RingTheory.AdjoinRoot

/-! Two integer coordinates for a translated cubic above the Hilbert class
polynomial of discriminant -15. Both root evaluations occur only in the proof. -/
noncomputable section
namespace PrimeFactors.CubicHasseQuadraticCM

open Polynomial Finset CubicHasseCoefficient
open scoped Polynomial Classical
open private product_half from PrimeFactors.TranslatedHasse
open private combine from PrimeFactors.CubicHasseContent

/-- Hilbert class polynomial of the maximal order of discriminant -15. -/
def H : ℤ[X] := X^2+(C 191025*X+C (-121287375))

theorem monic_H : H.Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt _ (show (1:WithBot ℕ)<↑(2:ℕ) by decide)
  compute_degree
theorem degree_H : H.natDegree=2 := by unfold H; compute_degree <;> norm_num

abbrev R := AdjoinRoot H
noncomputable def j : R := AdjoinRoot.root H

/-- The equation has the specified j-invariant whenever j and 1728-j are units. -/
noncomputable def curve : R[X] :=
  X^3+C (3*j*(1728-j))*X+C (2*j*(1728-j)^2)

/-- The two coordinates of x in the order with basis 1,j. -/
noncomputable def coord (x : R) (i : ℕ) := (AdjoinRoot.modByMonicHom monic_H x).coeff i

noncomputable def coordinateGcd (x : R) :=
  (coord x 0).natAbs.gcd (coord x 1).natAbs

noncomputable def reading (N : ℕ) (s : ℤ) := value curve ((N-1)/2) (s:R)

noncomputable def window (N : ℕ) (s : ℤ) (last : ℕ) :=
  N.gcd ((range (last+1)).gcd fun i=>coordinateGcd (reading N (s+i)))

variable {K : Type*} [Field K]

def IsJ (u : K) := H.eval₂ (Int.castRingHom K) u=0

noncomputable def atRoot (u : K) (hr : IsJ u) : R→+*K :=
  AdjoinRoot.lift (Int.castRingHom K) u hr

private theorem eq_linear (x : R) (u : K) (hr : IsJ u) :
    atRoot u hr x=(coord x 1:K)*u+(coord x 0:K) := by
  let r:=AdjoinRoot.modByMonicHom monic_H x
  have sm : r.natDegree≤1 := by
    obtain ⟨t,rfl⟩:=AdjoinRoot.mk_surjective x
    have low:=natDegree_modByMonic_lt t monic_H
      (show H≠1 by intro e; have h:=degree_H; rw [e,natDegree_one] at h; contradiction)
    change (AdjoinRoot.modByMonicHom monic_H (AdjoinRoot.mk H t)).natDegree ≤ 1
    rw [AdjoinRoot.modByMonicHom_mk]; rw [degree_H] at low; omega
  calc
    _ = r.eval₂ (Int.castRingHom K) u := by
      nth_rw 1 [←AdjoinRoot.mk_leftInverse monic_H x]
      exact AdjoinRoot.lift_mk _ _
    _ = _ := by
      nth_rw 1 [eq_X_add_C_of_natDegree_le_one sm]
      simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
      rfl

private theorem cast_zero {p : ℕ} [CharP K p] (x : ℤ) :
    p∣x.natAbs ↔ (x:K)=0 := by
  rw [CharP.intCast_eq_zero_iff K p,←Int.natAbs_dvd_natAbs];simp

/-- An element is zero in both geometric reductions exactly when both
integer coordinates are divisible by p, whether the quadratic splits or is inert. -/
theorem coordinate_test {p : ℕ} [CharP K p] {u v : K}
    (hu : IsJ u) (hv : IsJ v) (ne : u≠v) (x : R) :
    p∣coordinateGcd x ↔ atRoot u hu x=0 ∧ atRoot v hv x=0 := by
  rw [coordinateGcd,Nat.dvd_gcd_iff,cast_zero (K:=K),cast_zero (K:=K),
    eq_linear x u hu,eq_linear x v hv]
  constructor
  · rintro ⟨a,b⟩;simp [a,b]
  · rintro ⟨a,b⟩
    have z : (coord x 1:K)*(u-v)=0 := by linear_combination a-b
    have z1:=(mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr ne)
    exact ⟨by simpa only [z1,zero_mul,zero_add] using a,z1⟩

abbrev Geometric (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

/-- The class equation is étale away from its explicit integer discriminant. -/
theorem two_roots {p : ℕ} [Fact p.Prime] (etale : ¬p∣36975700125) :
    ∃u v : Geometric p, IsJ u ∧ IsJ v ∧ u≠v := by
  let K:=Geometric p
  let Q:=H.map (Int.castRingHom K)
  have dn : Q.natDegree=2 := (monic_H.natDegree_map ..).trans degree_H
  obtain ⟨u,root⟩:=IsAlgClosed.exists_root Q (by
    intro e
    have low:=natDegree_eq_zero_iff_degree_le_zero.mpr e.le
    omega)
  have eq (z:K) : IsJ z ↔ z^2+191025*z-121287375=0 := by
    simp [IsJ,H,sub_eq_add_neg,add_assoc]
  have hu : IsJ u := by simpa only [IsJ,←eval_map] using root
  have a:=(eq u).mp hu
  refine ⟨u,-191025-u,hu,(eq _).mpr ?_,?_⟩
  · linear_combination a
  · intro same
    have z : (36975700125:K)=0 := by
      linear_combination -4*a+(2*u+191025)*(same)
    apply etale
    exact (CharP.cast_eq_zero_iff K p 36975700125).mp z

/-- Classical good reduction and CM identification at both geometric
roots. This is the explicit arithmetic-geometric input. -/
def GoodCM (p : ℕ) [Fact p.Prime] := ∀ (u : Geometric p) (hu : IsJ u),
  let F:=curve.map (atRoot u hu)
  F.natDegree=3 ∧ F.Separable ∧
  ((F^((p-1)/2)).coeff (p-1)=0 ↔ jacobiSym (-15) p = -1)

private theorem local_window {p q h k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p=2*h+1) (hq : q=2*k+1) (ne : p≠q) (band : q<2*p)
    (etale : ¬p∣36975700125) (good : GoodCM p) (s : ℤ) {last : ℕ}
    (long : CubicHasseContent.cutoff (p*q)≤last) :
    p∣window (p*q) s last ↔ jacobiSym (-15) p = -1 := by
  obtain ⟨u,v,hu,hv,uv⟩:=two_roots etale
  have localtest (z : Geometric p) (hz : IsJ z) :
      (∀i≤last,atRoot z hz (reading (p*q) (s+i))=0) ↔ jacobiSym (-15) p= -1 := by
    obtain ⟨deg,sep,cm⟩:=good z hz
    simp only [reading,map_value,map_intCast,map_natCast,map_add,Int.cast_add,Int.cast_natCast,product_half hp hq]
    rw [CubicHasseQuadraticCMField.local_window hp hq ne band deg sep s long]
    simpa only [show p-1=2*h by omega,show 2*h/2=h by omega] using cm
  rw [window,Nat.dvd_gcd_iff,and_iff_right (dvd_mul_right p q),Finset.dvd_gcd_iff]
  simp only [mem_range,Nat.lt_succ_iff,coordinate_test hu hv uv,forall_and]
  rw [localtest u hu,localtest v hv,and_self]

/-- The proper divisor from this integer-coordinate measurement is selected
by the public Jacobi sign, with the two usual unramified good-CM inputs. -/
theorem spectrum {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p≠q) (pq : p<2*q) (qp : q<2*p) (ep : ¬p∣36975700125) (eq : ¬q∣36975700125)
    (gp : GoodCM p) (gq : GoodCM q) (s : ℤ) {last : ℕ} (long : CubicHasseContent.cutoff (p*q)≤last) :
    window (p*q) s last =
      (if jacobiSym (-15) p = -1 then p else 1)*(if jacobiSym (-15) q = -1 then q else 1) := by
  obtain ⟨h,hp⟩:=po
  obtain ⟨k,hq⟩:=qo
  apply combine ne (Nat.gcd_dvd_left ..)
  · exact local_window hp hq ne qp ep gp s long
  · simpa only [Nat.mul_comm q p] using
      local_window hq hp ne.symm pq eq gq s (last:=last) (by simpa only [Nat.mul_comm q p] using long)

end PrimeFactors.CubicHasseQuadraticCM
