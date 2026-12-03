import PrimeFactors.CubicSplitExactCount
import PrimeFactors.CubicDiscriminantPopulation

/-! Exact split counts attached to the observable local coefficient plane. -/
namespace PrimeFactors.CubicSplitCanonical

open Finset CubicIrreducibleFamily CubicPermutationTypeCoverage CubicDiscriminantGate
open private eval_mem from PrimeFactors.CubicIrreducibleFamily
open private roots_unique split_landing unitsAt split_map embedBase from PrimeFactors.CubicPermutationTypeCoverage
open private frobBase from PrimeFactors.LucasNormExactCount
open scoped Classical
variable {p q : ℕ} [Fact p.Prime]

noncomputable def baseRows (p q : ℕ) [Fact p.Prime] :=
  (regularRows p q).filter fun r=>∀x∈roots r,x^p=x

private theorem realize {S : Finset (ZMod p)ˣ} (split : S∈CubicSplitPermutationCount.split (ZMod p)ˣ q) :
    ∃r∈baseRows p q,unitsAt r=S := by
  let f:=embedBase p
  let a:=algebraMap (ZMod p) (Ext p)
  have inj : Function.Injective f:=a.injective.comp fun _ _ h=>Units.ext h
  obtain ⟨size,norm,per⟩:=(mem_filter.mp split).2
  obtain ⟨u,v,w,uv,uw,vw,E⟩:=card_eq_three.mp size
  have C : (u:ZMod p)*v*w=1:=by
    rw [E] at norm
    simp [uv,uw,vw,←mul_assoc] at norm
    exact congrArg Units.val norm
  let r : Row p:=((u:ZMod p)+v+w,(u:ZMod p)*v+u*w+v*w)
  have rootsImage : roots r=S.image f := by
    ext x;rw [eval_mem,E,image_insert,image_insert,image_singleton]
    have factored : x^3-a r.1*x^2+a r.2*x-1=(x-f u)*(x-f v)*(x-f w) := by
      have prod : f u*f v*f w=1 := by exact (map_mul a _ _ ▸ map_mul a _ _ ▸ congrArg a C)
      change x^3-a ((u:ZMod p)+v+w)*x^2+a ((u:ZMod p)*v+u*w+v*w)*x-1=_
      simp only [map_add,map_mul]
      change x^3-(f u+f v+f w)*x^2+(f u*f v+f u*f w+f v*f w)*x-1=_
      linear_combination prod
    rw [factored]
    simp only [mul_eq_zero,sub_eq_zero,mem_insert,mem_singleton];tauto
  have comp : ((S.image f).image (·^q))=(S.image (·^q)).image f:=by
    simp only [image_image,Function.comp_def,map_pow]
  have base : ∀x∈roots r,x^p=x:=by
    intro x hx;rw [rootsImage] at hx
    obtain ⟨z,_,rfl⟩:=mem_image.mp hx
    exact frobBase _
  have ok : r∈baseRows p q:=by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_,?_⟩,base⟩
    · rw [rootsImage,card_image_of_injective _ inj,size]
    · rw [rootsImage,comp,per]
  exact ⟨r,ok,image_injective inj ((split_map r base).trans rootsImage)⟩

theorem count : (baseRows p q).card=(CubicSplitPermutationCount.split (ZMod p)ˣ q).card := by
  classical
  apply card_bij (fun r _=>unitsAt r)
  · intro r hr
    exact split_landing (mem_filter.mp hr).2 (mem_filter.mp hr).1
  · intro r hr s hs eq
    obtain ⟨ok,R⟩:=mem_filter.mp hr
    obtain ⟨_,S⟩:=mem_filter.mp hs
    apply roots_unique (mem_filter.mp ok).2.1
    rw [←split_map r R,←split_map s S,eq]
  · intro S hs
    obtain ⟨r,hr,eq⟩:=realize hs
    exact ⟨r,hr,eq⟩

theorem exact_count (qp : 0<q) :
    let m:=p-1
    let g:=(q-1).gcd m
    6*(baseRows p q).card+6*g=g^2+3*((q^2-1).gcd m)+2*((q^2+q+1).gcd m) := by
  rw [count]
  simpa only [ZMod.card_units] using CubicSplitExactCount.exact_count (G:=(ZMod p)ˣ) qp

end PrimeFactors.CubicSplitCanonical
