import PrimeFactors.CubicDiscriminantPopulation

/-! Singular inverse-trace coefficients above a supplied cubic trace. -/
namespace PrimeFactors.CubicDiscriminantFiber

open Finset CubicDiscriminantGate CubicRegularCoefficientCount
open scoped Classical
open private not_regular_iff from PrimeFactors.CubicRegularCoefficientCount

variable {p : ℕ} [Fact p.Prime]

def first {F : Type*} [Field F] (x : F) := x^2+2/x
def second {F : Type*} [Field F] (x : F) := 2*x+(x^2)⁻¹

noncomputable def singular (r : ZMod p) := univ.filter fun s=>disc r s=0
noncomputable def keys (r : ZMod p) := univ.filter fun x=>x^3-r*x+2=0

theorem mem_keys (r x : ZMod p) : x∈keys r ↔ x^3-r*x+2=0 := by simp [keys]

theorem key_iff (odd : p≠2) (r x : ZMod p) :
    x∈keys r ↔ x≠0 ∧ first x=r := by
  rw [mem_keys];constructor
  · intro h
    have nz : x≠0:=by rintro rfl;simp [two_ne odd] at h
    refine ⟨nz,?_⟩;unfold first;field_simp;linear_combination h
  · rintro ⟨nz,rfl⟩;unfold first;field_simp;ring

private theorem as_repeated {x : ZMod p} (nz : x≠0) :
    repeated (Units.mk0 x⁻¹ (inv_ne_zero nz))=(first x,second x) := by
  apply Prod.ext <;> simp only [repeated,Units.val_mk0,first,second,←mul_inv,inv_inv] <;> field_simp <;> ring

/-- Distinct inverse repeated roots in a fixed trace give distinct coefficients. -/
private theorem unique {x y : ZMod p} (nx : x≠0) (ny : y≠0)
    (trace : first x=first y) (coef : second x=second y) : x=y := by
  have E:=(as_repeated nx).trans ((Prod.ext trace coef).trans (as_repeated ny).symm)
  exact inv_injective (congrArg (fun u : (ZMod p)ˣ=>u.val) (repeated_injective E))

theorem singular_image (odd : p≠2) (r : ZMod p) : singular r=(keys r).image second := by
  ext s
  change s∈univ.filter (fun y=>disc r y=0) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  have zero : disc r s=0 ↔ (r,s)∉regular p:=by simp [regular_iff]
  rw [zero,not_regular_iff]
  constructor
  · rintro ⟨u,eq⟩
    let x:=(u:ZMod p)⁻¹
    have nx : x≠0:=inv_ne_zero u.ne_zero
    have back : Units.mk0 x⁻¹ (inv_ne_zero nx)=u:=Units.ext (inv_inv _)
    have E:=as_repeated nx
    rw [back,eq] at E
    exact mem_image.mpr ⟨x,(key_iff odd ..).mpr ⟨nx,(congrArg Prod.fst E).symm⟩,(congrArg Prod.snd E).symm⟩
  · intro h
    obtain ⟨x,hx,rfl⟩:=mem_image.mp h
    obtain ⟨nx,E⟩:=(key_iff odd ..).mp hx
    exact ⟨_,(as_repeated nx).trans (Prod.ext E rfl)⟩

theorem singular_card (odd : p≠2) (r : ZMod p) : (singular r).card=(keys r).card := by
  rw [singular_image odd]
  apply card_image_of_injOn
  intro x hx y hy eq
  obtain ⟨nx,ex⟩:=(key_iff odd ..).mp hx
  obtain ⟨ny,ey⟩:=(key_iff odd ..).mp hy
  exact unique nx ny (ex.trans ey.symm) eq

theorem at_most_three (r : ZMod p) : (keys r).card≤3 := by
  let C:Cubic (ZMod p):=⟨1,0,-r,2⟩
  have degree:=C.natDegree_of_a_ne_zero (show C.a≠0 from one_ne_zero)
  have nz : C.toPoly≠0:=by intro e;simp [e] at degree
  have e : keys r=C.roots.toFinset:=by
    ext x;rw [mem_keys,Multiset.mem_toFinset,Cubic.mem_roots_iff nz]
    simp [C,sub_eq_add_neg]
  rw [e];exact C.card_roots_le

/-- Three times a cube root of unity supplies the two-root trace.
The depressed cubic then factors as (z−x)²(z+2x). -/
theorem critical {x : ZMod p} (cube : x^3=1) :
    keys (3*x^2)={x,-2*x} := by
  ext y
  rw [mem_keys,show y^3-3*x^2*y+2=(y-x)^2*(y+2*x) by linear_combination -2*cube]
  simp [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

private theorem three_ne (ne : p≠3) : (3:ZMod p)≠0 := by
  intro eq;exact ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
    ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp eq))

private theorem critical_distinct (ne : p≠3) {x : ZMod p} (cube : x^3=1) : x≠ -2*x := by
  have nx : x≠0:=by rintro rfl;simp at cube
  intro eq
  exact mul_ne_zero (three_ne ne) nx (by linear_combination eq)

/-- Exactly two distinct roots forces a repeated root x³=1. -/
theorem two_iff (odd : p≠2) (ne : p≠3) (r : ZMod p) :
    (keys r).card=2 ↔ ∃x : ZMod p, x^3=1 ∧ r=3*x^2 := by
  constructor
  · intro two
    obtain ⟨x,y,xy,E⟩:=card_eq_two.mp two
    have hx:=(mem_keys r x).mp (by rw [E];simp)
    have hy:=(mem_keys r y).mp (by rw [E];simp)
    have fac : (x-y)*(x^2+x*y+y^2-r)=0:=by linear_combination hx-hy
    have quad:=(mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr xy)
    have third : -x-y∈keys r:=(mem_keys ..).mpr (by linear_combination hx-(2*x+y)*quad)
    rw [E,mem_insert,mem_singleton] at third
    have branch {a b : ZMod p} (root : a^3-r*a+2=0) (h : a^2+a*b+b^2-r=0) (eq : -a-b=a) :
        a^3=1 ∧ r=3*a^2 := by
      have be : b= -2*a:=by linear_combination -eq
      rw [be] at h
      have ra : r=3*a^2:=by linear_combination -h
      rw [ra] at root
      have eq' : 2*(a^3-1)=0:=by linear_combination -root
      exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp eq').resolve_left (two_ne odd)),ra⟩
    rcases third with left|right
    · exact ⟨x,branch hx quad left⟩
    · exact ⟨y,branch (b:=x) hy (by linear_combination quad) (by linear_combination right)⟩
  · rintro ⟨x,cube,rfl⟩;rw [critical cube,card_pair (critical_distinct ne cube)]

theorem trace_three (odd : p≠2) (ne : p≠3) : (singular (3:ZMod p)).card=2 := by
  rw [singular_card odd,two_iff odd ne]
  exact ⟨1,by simp,by simp⟩

end PrimeFactors.CubicDiscriminantFiber
