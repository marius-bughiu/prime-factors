import PrimeFactors.PascalReadingGlobalLabels

/-! The second moment of the reading fiber size is the number of ordered
pairs of surviving candidates when every true input is used once. -/
namespace PrimeFactors.PascalReadingSurvivors
open Finset PascalReadingCurve PascalReadingValueSet
open private PrimeFactors.PascalReadingValueSet.fiber_at PrimeFactors.PascalReadingValueSet.triple from PrimeFactors.PascalReadingValueSet

/-- This finite identity also applies to a product-dependent interval of
integer candidates. The reading map and the starting set fix the score. -/
theorem sum_survivors {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (D : Finset ι) (r : ι→κ) :
    (∑ x∈D,(D.filter (fun y => r y=r x)).card)=
      ∑ c:κ,(D.filter (fun y => r y=c)).card^2 := by
  classical
  let size := fun c : κ => (D.filter (fun y => r y=c)).card
  have maps : Set.MapsTo r (↑D) (↑(univ : Finset κ)) := fun x _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to maps (fun y => size (r y))]
  apply sum_congr rfl
  intro c _
  exact (sum_const_nat (fun y hy => congrArg size (mem_filter.mp hy).2)).trans (by simp only [size,pow_two])

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def mass (a : F) := ∑ c:F,(inputs a c).card^2
noncomputable def tangents (a : F) := univ.filter (fun x : Fˣ => (x:F)^2*(3-2*x)=a)

private theorem tangent_iff (a x : Fˣ) :
    x∈tangents (a:F) ↔ (x:F)∈companions (a:F) x := by
  simp only [tangents,companions,mem_filter,mem_univ,true_and]
  have pay : (x:F)*partner (a:F) x x=a-(x:F)^2*(3-2*x) := by
    unfold partner; field_simp; ring
  rw [←mul_eq_zero_iff_left x.ne_zero,pay,sub_eq_zero,eq_comm]

theorem input_mass (a : Fˣ) :
    (∑ x:Fˣ,(inputs (a:F) (reading (a:F) x)).card)=mass (a:F) := by
  rw [sum_units_domain (fun x : F => (inputs (a:F) (reading (a:F) x)).card)]
  exact sum_survivors (domain : Finset F) (reading (a:F))

/-- Uniformly sample the true unit class, observe its reading and retain
all unit classes accepting it. The displayed average charges each fiber
in proportion to its number of possible true inputs. -/
theorem expected_fraction (a : Fˣ) :
    (∑ x:Fˣ, ((inputs (a:F) (reading (a:F) x)).card:ℝ)/(Fintype.card Fˣ))/
      Fintype.card Fˣ=(mass (a:F):ℝ)/(Fintype.card Fˣ:ℝ)^2 := by
  rw [←sum_div,←Nat.cast_sum,input_mass,div_div,pow_two]

/-- Every input contributes the baseline candidate and its companions.
A tangent is counted twice in that description, including the triple
root in the singular fiber. -/
theorem tangent_mass (a : Fˣ) :
    mass (a:F)+(tangents (a:F)).card+3=Fintype.card Fˣ+pointCount (a:F) := by
  classical
  let f := fun x:F => (inputs (a:F) (reading (a:F) x)).card
  have total : (∑ x:Fˣ,f x)=mass (a:F) := input_mass a
  have per (x : Fˣ) : f x+(if x∈tangents (a:F) then 1 else 0)=(companions (a:F) x).card+1 := by
    dsimp only [f]
    rw [PrimeFactors.PascalReadingValueSet.fiber_at a x.ne_zero]
    by_cases inside : x∈tangents (a:F)
    · rw [if_pos inside,insert_eq_of_mem ((tangent_iff a x).mp inside)]
    · rw [if_neg inside,Nat.add_zero,card_insert_of_not_mem (fun h => inside ((tangent_iff a x).mpr h))]
  have sum := congrArg (fun g : Fˣ→ℕ => ∑ x,g x) (funext per)
  dsimp only at sum
  simp only [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one,card_univ,total] at sum
  rw [point_count]
  omega

private theorem next_ne_zero (a x : Fˣ) (hx : x∈tangents (a:F)) : 3-2*(x:F)≠0 := by
  intro zero
  have h := (mem_filter.mp hx).2
  rw [zero,mul_zero] at h; exact a.ne_zero h.symm

/-- Each self-companion root x pairs with a one-point companion fiber at
y=3−2x. In the triple-root case x=y=1. -/
theorem tangent_count (a : Fˣ) (two : (2:F)≠0) : (tangents (a:F)).card=(branches (a:F)).card := by
  classical
  apply card_bij (fun (x:Fˣ) hx => Units.mk0 (3-2*(x:F)) (next_ne_zero a x hx))
  · intro x hx
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    change (companions (a:F) (3-2*(x:F))).card=1
    have product := (mem_filter.mp hx).2
    have comp := PrimeFactors.PascalReadingValueSet.triple (x:=3-2*(x:F)) (y:=(x:F)) (z:=(x:F))
      (next_ne_zero a x hx) (by ring) (show (3-2*(x:F))*x*x=a by linear_combination product)
    rw [comp,insert_eq_of_mem (mem_singleton_self _),card_singleton]
  · intro x _ y _ same
    have eq := congrArg Units.val same
    change 3-2*(x:F)=3-2*(y:F) at eq
    exact Units.ext (mul_left_cancel₀ two (by linear_combination -eq))
  · intro y hy
    have one := (mem_filter.mp hy).2
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<(companions (a:F) y).card)
    have root := (mem_filter.mp hx).2
    have nx : x≠0 := by rintro rfl; simp [partner,a.ne_zero,y.ne_zero] at root
    have mate : 3-(y:F)-x∈companions (a:F) y :=
      mem_filter.mpr ⟨mem_univ _,by unfold partner at *; linear_combination root⟩
    have same := card_le_one.mp one.le _ mate _ hx
    have sum : (y:F)=3-2*x := by linear_combination -same
    have product : x^2*(3-2*x)=(a:F) := by
      unfold partner at root
      field_simp [y.ne_zero] at root
      rw [←sum]; linear_combination -root-(x*(y:F))*same
    let u := Units.mk0 x nx
    have mem : u∈tangents (a:F) := mem_filter.mpr ⟨mem_univ _,product⟩
    exact ⟨u,mem,Units.ext sum.symm⟩

/-- Point count plus the public branch count determines the exact score,
without a smoothness assumption. Divide by the square of the number of
unit classes for the expected surviving fraction. -/
theorem point_score (a : Fˣ) (two : (2:F)≠0) :
    mass (a:F)+(branches (a:F)).card+3=Fintype.card Fˣ+pointCount (a:F) := by
  rw [←tangent_count a two]
  exact tangent_mass a

/-- Sum of the survivor masses across all nonzero local parameters.
Dividing by the cube of the unit-group size gives the uniform mean
surviving fraction at a single prime. -/
theorem uniform_mass {l : ℕ} [Fact l.Prime] (large : 3<l) :
    (∑ a:(ZMod l)ˣ,mass (a:ZMod l))+6*l=2*l^2+6 := by
  classical
  have three : (3:ZMod l)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) large) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have two : (2:ZMod l)≠0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<l)) ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  let u := Units.mk0 ((3:ZMod l)/2) (div_ne_zero three two)
  have col (x : (ZMod l)ˣ) : (∑ a:(ZMod l)ˣ, if x∈tangents (a:ZMod l) then 1 else 0)=
      if x=u then 0 else 1 := by
    rw [sum_units_domain (fun a:ZMod l => if x∈tangents a then 1 else 0)]
    simp only [tangents,mem_filter,mem_univ,true_and,sum_ite_eq]
    have nz : (x:ZMod l)^2*(3-2*x)∈(domain : Finset (ZMod l)) ↔ x≠u := by
      simp only [domain,mem_erase,mem_univ,and_true,mul_ne_zero_iff]
      have eq : 3-2*(x:ZMod l)=0 ↔ x=u := by
        change 3-2*(x:ZMod l)=0 ↔ x=Units.mk0 ((3:ZMod l)/2) _
        constructor
        · intro h; apply Units.ext; apply (eq_div_iff two).mpr; linear_combination -h
        · intro h
          have val := congrArg Units.val h
          change (x:ZMod l)=3/2 at val
          have hmul := (eq_div_iff two).mp val
          linear_combination -hmul
      exact ⟨fun h => (not_congr eq).mp h.2, fun h => ⟨pow_ne_zero 2 x.ne_zero,(not_congr eq).mpr h⟩⟩
    by_cases h : x=u
    · rw [if_pos h,if_neg (fun mem => nz.mp mem h)]
    · rw [if_neg h,if_pos (nz.mpr h)]
  have total : (∑ a:(ZMod l)ˣ,(tangents (a:ZMod l)).card)+1=l-1 := by
    have columns := congrArg (fun f:(ZMod l)ˣ→ℕ => ∑ x,f x) (funext col)
    dsimp only at columns
    rw [sum_comm] at columns
    simp only [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,mul_one] at columns
    have rest : (∑ x:(ZMod l)ˣ,if x=u then 0 else 1)=(univ.erase u).card := by
      rw [←sum_erase_add _ _ (mem_univ u)]
      simp only [if_true,add_zero]
      rw [←Nat.mul_one (univ.erase u).card]
      apply sum_const_nat
      intro x hx; exact if_neg (mem_erase.mp hx).1
    have card := card_erase_add_one (mem_univ u)
    rw [card_univ,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)] at card
    omega
  have rows := congrArg (fun f:(ZMod l)ˣ→ℕ => ∑ a,f a) (funext (tangent_mass (F:=ZMod l)))
  dsimp only at rows
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,PascalReadingGlobalLabels.point_total three,
    ZMod.card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : l.Prime)] at rows
  change (∑ a:(ZMod l)ˣ,mass (a:ZMod l))+6*l=2*l^2+6
  have eq : l=(l-1)+1 := by omega
  nlinarith only [rows,total,eq,congrArg (·^2) eq]

end PrimeFactors.PascalReadingSurvivors
