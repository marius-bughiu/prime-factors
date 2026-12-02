import PrimeFactors.OddPrefixShiftKernel
import Mathlib.Algebra.BigOperators.Expect

/-! # Exact two-site collisions and arbitrary-site Hamming second moments
Two rows are sampled independently with replacement from one finite population.
All means are rational and all counts concern the furnished binary entries. -/

namespace PrimeFactors.BinaryRowHammingMoments

open Finset OddPrefixShiftKernel
open scoped BigOperators

noncomputable def sign (b : Bit) : ℚ := if b=0 then 1 else -1
noncomputable def hit (a b : Bit) : ℚ := if a=b then 1 else 0
noncomputable def miss (a b : Bit) : ℚ := if a=b then 0 else 1

theorem sign_add (a b : Bit) : sign (a+b)=sign a*sign b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem hit_eq (a b : Bit) : hit a b=(1+sign a*sign b)/2 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem miss_eq (a b : Bit) : miss a b=(1-sign a*sign b)/2 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

variable {α ι : Type*} [Fintype α] [Nonempty α]

noncomputable def meanSign (f : α→Bit) : ℚ := 𝔼 x,sign (f x)
noncomputable def joint (f g : α→Bit) : ℚ := 𝔼 x,sign (f x)*sign (g x)
noncomputable def collision (f g : α→Bit) : ℚ := 𝔼 x,𝔼 y,hit (f x) (f y)*hit (g x) (g y)

omit [Nonempty α] in
private theorem separate (F : α→ℚ) : (𝔼 x,𝔼 y,F x*F y)=(𝔼 x,F x)^2 := by
  simp only [←mul_expect,←expect_mul,pow_two]

private theorem expand (f g : α→Bit) (u : ℚ) :
    (𝔼 x,𝔼 y,(1+u*sign (f x)*sign (f y))*(1+u*sign (g x)*sign (g y)))=
      1+u*(meanSign f)^2+u*(meanSign g)^2+u^2*(joint f g)^2 := by
  have point (x y : α) : (1+u*sign (f x)*sign (f y))*(1+u*sign (g x)*sign (g y))=
      1+u*(sign (f x)*sign (f y))+u*(sign (g x)*sign (g y))+
        u^2*((sign (f x)*sign (g x))*(sign (f y)*sign (g y))) := by ring
  simp_rw [point]
  simp only [expect_add_distrib,Fintype.expect_const]
  simp only [←mul_expect,←expect_mul,meanSign,joint,pow_two]

/-- A two-bit collision is determined by the three nonconstant signed
moments. Separate one-site marginals do not specify the third term. -/
theorem collision_formula (f g : α→Bit) :
    4*collision f g=1+(meanSign f)^2+(meanSign g)^2+(joint f g)^2 := by
  have eq:=expand f g 1
  simp only [one_mul,one_pow] at eq
  have point (x y : α) : 4*(hit (f x) (f y)*hit (g x) (g y))=
      (1+sign (f x)*sign (f y))*(1+sign (g x)*sign (g y)):=by rw [hit_eq,hit_eq]; ring
  change 4*(𝔼 x,𝔼 y,_) = _
  simp_rw [mul_expect,point]; exact eq

private theorem both_miss (f g : α→Bit) :
    (𝔼 x,𝔼 y,miss (f x) (f y)*miss (g x) (g y))=
      (1-(meanSign f)^2-(meanSign g)^2+(joint f g)^2)/4 := by
  have eq:=expand f g (-1)
  have point (x y : α) : miss (f x) (f y)*miss (g x) (g y)=
      ((1+(-1)*sign (f x)*sign (f y))*(1+(-1)*sign (g x)*sign (g y)))/4 := by
    rw [miss_eq,miss_eq]; ring
  simp_rw [point,←expect_div,eq]; ring

noncomputable def distance (I : Finset ι) (f : ι→α→Bit) (x y : α) : ℚ :=
  ∑ j∈I,miss (f j x) (f j y)

theorem mean_distance (I : Finset ι) (f : ι→α→Bit) :
    (𝔼 x,𝔼 y,distance I f x y)=∑j∈I,(1-(meanSign (f j))^2)/2 := by
  simp only [distance,expect_sum_comm]
  apply sum_congr rfl; intro j _
  simp_rw [miss_eq,←expect_div,expect_sub_distrib,Fintype.expect_const,separate]
  rfl

theorem second_distance (I : Finset ι) (f : ι→α→Bit) :
    (𝔼 x,𝔼 y,(distance I f x y)^2)=
      ∑i∈I,∑j∈I,(1-(meanSign (f i))^2-(meanSign (f j))^2+(joint (f i) (f j))^2)/4 := by
  simp only [distance,pow_two,sum_mul,mul_sum,expect_sum_comm]
  simp_rw [both_miss,pow_two]
  rw [sum_comm]

/-- Variance of the finite Hamming distance in terms of normalized joint
sign moments. This includes diagonal and off-diagonal site pairs. -/
theorem variance_distance (I : Finset ι) (f : ι→α→Bit) :
    (𝔼 x,𝔼 y,(distance I f x y)^2)-(𝔼 x,𝔼 y,distance I f x y)^2=
      ∑i∈I,∑j∈I,((joint (f i) (f j))^2-(meanSign (f i))^2*(meanSign (f j))^2)/4 := by
  let B:=fun i=>(1-(meanSign (f i))^2)/2
  have sq : (∑i∈I,B i)^2=∑i∈I,∑j∈I,B i*B j:=by
    simp only [pow_two,sum_mul,mul_sum]; rw [sum_comm]
  rw [mean_distance,second_distance,sq,←sum_sub_distrib]
  apply sum_congr rfl; intro i _; rw [←sum_sub_distrib]
  apply sum_congr rfl; intro j _; dsimp [B]; ring

/-- Divide by the squared mean when it is positive for an upper bound on
the probability of a completely identical transcript. -/
theorem collision_tail (I : Finset ι) (f : ι→α→Bit) :
    let mu:=𝔼 x,𝔼 y,distance I f x y
    (𝔼 x,𝔼 y,if distance I f x y=0 then (1:ℚ) else 0)*mu^2 ≤
      (𝔼 x,𝔼 y,(distance I f x y)^2)-mu^2 := by
  let D:=distance I f
  let mu:=𝔼 x,𝔼 y,D x y
  have each (x y) : (if D x y=0 then (1:ℚ) else 0)*mu^2≤(D x y-mu)^2:=by
    split_ifs with h
    · rw [h]; simp
    · simpa only [zero_mul] using sq_nonneg (D x y-mu)
  have m:=expect_le_expect (s:=univ) (fun x _=>expect_le_expect (s:=univ) (fun y _=>each x y))
  have pt (x y) : (D x y-mu)^2=(D x y)^2-(2*mu)*D x y+mu^2:=by ring
  simp only [←expect_mul,pt,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←mul_expect] at m
  change _≤(𝔼 x,𝔼 y,(D x y)^2)-mu^2
  change _≤(𝔼 x,𝔼 y,(D x y)^2)-2*mu*mu+mu^2 at m
  linarith only [m]

/-- Transfer a uniform error on each joint sign moment and a bound on the
sum of squares of the comparison terms into a collision-tail bound. -/
theorem approximate_tail (I : Finset ι) (f : ι→α→Bit) (t : ι→ι→ℚ)
    (E V : ℚ) (err : ∀ i∈I, ∀ j∈I, |joint (f i) (f j)-t i j|≤E)
    (total : (∑i∈I,∑j∈I,(t i j)^2)≤V) :
    let mu:=𝔼 x,𝔼 y,distance I f x y
    2*(𝔼 x,𝔼 y,if distance I f x y=0 then (1:ℚ) else 0)*mu^2 ≤
      V+I.card^2*E^2 := by
  let m:=fun i=>meanSign (f i)
  have each (i) (hi : i∈I) (j) (hj : j∈I) :
      ((joint (f i) (f j))^2-(m i)^2*(m j)^2)/4≤((t i j)^2+E^2)/2:=by
    obtain ⟨neg,pos⟩:=abs_le.mp (err i hi j hj)
    let e:=joint (f i) (f j)-t i j
    have le : e^2≤E^2:=by
      dsimp [e]
      nlinarith only [mul_nonneg (sub_nonneg.mpr pos) (by linarith only [neg] : 0≤E+(joint (f i) (f j)-t i j))]
    dsimp [e] at le
    nlinarith only [le,sq_nonneg (joint (f i) (f j)-2*t i j),mul_nonneg (sq_nonneg (m i)) (sq_nonneg (m j))]
  have bounds:=sum_le_sum (fun i hi=>sum_le_sum (fun j hj=>each i hi j hj))
  simp only [←sum_div,sum_add_distrib,sum_const,nsmul_eq_mul] at bounds
  dsimp only [m] at bounds
  have ct:=collision_tail I f
  dsimp only at ct ⊢
  rw [variance_distance] at ct
  simp only [←sum_div] at ct
  have b:=ct.trans bounds
  nlinarith only [b,total]

end PrimeFactors.BinaryRowHammingMoments
