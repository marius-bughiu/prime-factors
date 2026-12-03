import PrimeFactors.OddGridRankOneThird
import PrimeFactors.OddBilinearCoefficientHeight
import PrimeFactors.BilinearRelationMenu
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Lifting the rank of the odd frequency box

A surviving coefficient row has entries in ±1, ±3, …, ±25. The even-minor
bound transfers independence from the integers to any prime field wider
than 625. Integer rows with vanishing minors share a primitive generator. -/
namespace PrimeFactors.OddGridBilinearRankBridge

open Finset BilinearRelationIntersection ShortOddBilinearRelations
open OddGridRankOneSpectrum OddGridRankOneCoefficientBound OddGridResonantCoefficientSum OddPrefixShiftKernel
open scoped Classical

def integerForm (f : Fin 4→Mode) : Form ℤ := fun i=>index (f i)

noncomputable def form (p : ℕ) (f : Fin 4→Mode) : Form (ZMod p) := reduce p (integerForm f)

noncomputable def menu (p : ℕ) : Finset (Form (ZMod p)) := univ.image (form p)

theorem short (f : Fin 4→Mode) : Short 25 (integerForm f) := by
  intro i
  have bound := (f i).2.isLt
  simp only [integerForm,←Int.natCast_natAbs,index_abs]; omega

theorem odd_entries (f : Fin 4→Mode) : OddEntries (integerForm f) := fun i=>index_odd (f i)

theorem menu_data {d : ℕ} (f : Form (ZMod d)) (h : f∈menu d) :
    ∃ g : Form ℤ, Short 25 g ∧ OddEntries g ∧ reduce d g=f := by
  obtain ⟨k,_,rfl⟩:=mem_image.mp h
  exact ⟨integerForm k,short k,odd_entries k,rfl⟩

/-- All integral points on the rational line through v are integral
multiples of an integral vector with coordinate gcd one. -/
theorem primitive_direction (v : Form ℤ) (nz : v 0≠0) :
    ∃ A : Form ℤ, univ.gcd A=1 ∧ ∀ w : Form ℤ, ¬Independent v w → ∃ t : ℤ, ∀ i,w i=t*A i := by
  obtain ⟨A,scale,prim⟩:=univ.extract_gcd v univ_nonempty
  have eq (i) := scale i (mem_univ i)
  have gcd_ne : univ.gcd v≠0:=by intro zero; exact nz (by rw [eq 0,zero,zero_mul])
  have pivot : A 0≠0:=by intro zero; exact nz (by rw [eq 0,zero,mul_zero])
  refine ⟨A,prim,?_⟩
  intro w dep
  have minor (i) : A 0*w i=A i*w 0 := by
    have m : v 0*w i=v i*w 0 := by by_contra bad; exact dep ⟨0,i,bad⟩
    rw [eq 0,eq i,mul_assoc,mul_assoc] at m
    exact mul_left_cancel₀ gcd_ne m
  have div : A 0 ∣ w 0 := by
    have h : A 0 ∣ univ.gcd (fun i=>A i*w 0) := dvd_gcd (fun i _=>⟨w i,(minor i).symm⟩)
    rwa [Finset.gcd_mul_right,prim,one_mul,dvd_normalize_iff] at h
  obtain ⟨t,wt⟩:=div
  refine ⟨t,fun i=>mul_left_cancel₀ pivot ?_⟩
  rw [minor i,wt]; ring

/-- Field dependence of every pair of surviving signed frequencies implies
a single primitive integer direction, even for an empty resonance set. -/
theorem on_line {d : ℕ} [Fact d.Prime] (wide : 625<d) (v : Fin 4→ZMod d)
    (dep : ∀ f∈resonances v,∀ g∈resonances v,¬Independent (form d f) (form d g)) :
    ∃ A : Form ℤ, univ.gcd A=1 ∧ OnLine v A := by
  by_cases existsRow : (resonances v).Nonempty
  · obtain ⟨f,hf⟩:=existsRow
    have nz : integerForm f 0≠0:=by obtain ⟨t,ht⟩:=odd_entries f 0; omega
    obtain ⟨A,primitive,all⟩:=primitive_direction (integerForm f) nz
    refine ⟨A,primitive,fun g hg=>all (integerForm g) ?_⟩
    intro ind
    exact dep f hf g hg (OddBilinearCoefficientHeight.rank (short f) (short g)
      (odd_entries f) (odd_entries g) ind (by omega) (by norm_num; exact wide))
  · exact ⟨fun _=>1,by rw [gcd_eq_gcd_image,image_const univ_nonempty,gcd_singleton,id,normalize_one],fun f hf=>False.elim (existsRow ⟨f,hf⟩)⟩

/-- The order of the four Fourier coordinates agrees with the coefficients
of 1, xy, x and y after dividing the endings by a. -/
theorem hit_iff {d : ℕ} [Fact d.Prime] {a b c e : ZMod d} (unit : a≠0)
    (prod : a*b=c*e) (f : Fin 4→Mode) :
    f∈resonances ![a,b,c,e] ↔ eval (form d f) (c/a) (e/a)=0 := by
  rw [←ShortOddBilinearRelations.normalize (form d f) unit prod]
  simp [resonances,Fin.sum_univ_succ,integerForm,form,reduce,add_assoc]

/-- Every first-third collision at fixed product yields the independent-pair
clause of BilinearRelationMenu.Exceptional for its normalized shape. -/
theorem collision_rank {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 625<d)
    (a b c e : (ZMod d)ˣ) (prod : a.val*b.val=c.val*e.val)
    (inequivalent : ¬Equivalent a.val b.val c.val e.val)
    (equal : ∀ j : ℕ, 0<j → j≤(d+2)/3 →
      column a (j:ZMod d)+column b j=column c j+column e j) :
    ∃f∈menu d, ∃g∈menu d, Independent f g ∧ Common f g (c.val/a.val) (e.val/a.val) := by
  by_contra fail
  let v : Fin 4→ZMod d:=![a.val,b.val,c.val,e.val]
  have dep (f) (hf : f∈resonances v) (g) (hg : g∈resonances v) : ¬Independent (form d f) (form d g) :=
    fun ind=>fail ⟨_,mem_image_of_mem _ (mem_univ f),_,mem_image_of_mem _ (mem_univ g),ind,
      (hit_iff a.ne_zero prod f).mp hf,(hit_iff a.ne_zero prod g).mp hg⟩
  obtain ⟨A,_,line⟩:=on_line wide v dep
  obtain ⟨j,positive,early,diff⟩:=OddGridRankOneThird.first_third odd (by omega) a b c e prod inequivalent A line
  exact diff (equal j positive early)

end PrimeFactors.OddGridBilinearRankBridge
