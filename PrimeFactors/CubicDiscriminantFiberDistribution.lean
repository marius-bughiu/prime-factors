import PrimeFactors.CubicDiscriminantFiberCurve

/-! Exact frequencies of the four possible singular-fiber sizes. -/
namespace PrimeFactors.CubicDiscriminantFiberDistribution

open Finset CubicDiscriminantFiber CubicDiscriminantFiberCurve CubicDiscriminantGate
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

noncomputable def bin (p n : ℕ) [Fact p.Prime] := univ.filter fun r : ZMod p=>(keys r).card=n

theorem two_count (odd : p≠2) (ne : p≠3) : (bin p 2).card=Nat.gcd 3 (p-1) := by
  let U:=univ.filter fun u : (ZMod p)ˣ=>u^3=1
  let f (u : (ZMod p)ˣ) : ZMod p:=3*(u:ZMod p)^2
  have E : bin p 2=U.image f:=by
    ext r
    simp only [bin,mem_filter,mem_univ,true_and,two_iff odd ne,mem_image]
    constructor
    · rintro ⟨x,cube,eq⟩
      have nz : x≠0:=by rintro rfl;simp at cube
      exact ⟨Units.mk0 x nz,mem_filter.mpr ⟨mem_univ _,Units.ext cube⟩,eq.symm⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u,congrArg (fun z : (ZMod p)ˣ=>z.val) (mem_filter.mp hu).2,rfl⟩
  have inj : Set.InjOn f (↑U : Set (ZMod p)ˣ):=by
    intro u hu v hv eq
    have nz : (3:ZMod p)≠0:=by
      intro h;exact ne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp
        ((ZMod.natCast_zmod_eq_zero_iff_dvd 3 p).mp h))
    have same : (u:ZMod p)^2=(v:ZMod p)^2:=mul_left_cancel₀ nz eq
    have left : (u:ZMod p)^3=1:=congrArg (fun z : (ZMod p)ˣ=>z.val) (mem_filter.mp hu).2
    have right : (v:ZMod p)^3=1:=congrArg (fun z : (ZMod p)ˣ=>z.val) (mem_filter.mp hv).2
    apply Units.ext
    apply mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero)
    calc _ = (u:ZMod p)^3:=by ring
         _ = (v:ZMod p)^3:=left.trans right.symm
         _ = _:=by rw [same];ring
  rw [E,card_image_of_injOn inj]
  simpa only [U,ZMod.card_units] using FrobeniusFixedCounts.cyclic_count (ZMod p)ˣ 3

private theorem histogram (f : ℕ→ℕ) :
    ∑ i∈range 4,(bin p i).card*f i=∑r : ZMod p,f (keys r).card := by
  have cover : ∀r∈(univ:Finset (ZMod p)), (keys r).card∈range 4:=
    fun r _=>mem_range.mpr (by have := at_most_three r;omega)
  calc _ = ∑i∈range 4,∑r∈bin p i,f (keys r).card:=by
          apply sum_congr rfl;intro i _
          symm;exact sum_const_nat fun r hr=>congrArg f (mem_filter.mp hr).2
       _ = _:=sum_fiberwise_of_maps_to cover (fun r=>f (keys r).card)

private theorem offdiag {x y : ZMod p} (nx : x≠0) (ny : y≠0) (ne : x≠y) :
    first x=first y ↔ x*y*(x+y)=2 := by
  unfold first
  field_simp
  constructor
  · intro h
    apply sub_eq_zero.mp
    have factor : (x-y)*(x*y*(x+y)-2)=0:=by linear_combination h
    exact (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr ne)
  · intro h;linear_combination (x-y)*h

private theorem moments (odd : p≠2) :
    (∑r : ZMod p,(keys r).card)=p-1 ∧
    (∑r : ZMod p,(keys r).card*((keys r).card-1))=(pairs p).card := by
  let A:=(univ:Finset (ZMod p)).erase 0
  have e (r : ZMod p) : A.filter (fun x=>first x=r)=keys r:=by
    ext x;simp [A,key_iff odd,ne_comm]
  have firstCount:=@sum_card_fiberwise_eq_card_filter _ _ _ A univ first
  simp only [e,mem_univ,filter_True] at firstCount
  have size : A.card=p-1:=by simp [A,ZMod.card]
  have E (r : ZMod p) : (pairs p).filter (fun z=>first z.1=r)=(keys r).offDiag:=by
    ext z;rcases z with ⟨x,y⟩
    simp only [pairs,mem_filter,mem_univ,true_and,mem_offDiag,key_iff odd]
    constructor
    · rintro ⟨⟨ne,eq⟩,ex⟩
      change x*y*(x+y)=2 at eq
      have nx : x≠0:=by rintro rfl;simp only [zero_mul,mul_zero] at eq;exact two_ne odd eq.symm
      have ny : y≠0:=by rintro rfl;simp only [zero_mul,mul_zero] at eq;exact two_ne odd eq.symm
      exact ⟨⟨nx,ex⟩,⟨ny,((offdiag nx ny ne).mpr eq).symm.trans ex⟩,ne⟩
    · rintro ⟨⟨nx,ex⟩,⟨ny,ey⟩,ne⟩
      exact ⟨⟨ne,(offdiag nx ny ne).mp (ex.trans ey.symm)⟩,ex⟩
  have secondCount:=sum_card_fiberwise_eq_card_filter (pairs p) univ (fun z=>first z.1)
  simp only [E,mem_univ,filter_True,offDiag_card] at secondCount
  exact ⟨firstCount.trans size,by simpa only [Nat.mul_sub_left_distrib,Nat.mul_one] using secondCount⟩

/-- These four independent equations determine the entire distribution at
every p>3. The last term counts affine x³+t²=1 with x,t nonzero. -/
theorem counts (odd : p≠2) (ne : p≠3) :
    let n:=fun j=>(bin p j).card
    n 0+n 1+n 2+n 3=p ∧ n 1+2*n 2+3*n 3=p-1 ∧
    n 2=Nat.gcd 3 (p-1) ∧ 2*n 2+6*n 3=(curve p).card := by
  have a:=histogram (p:=p) (fun _=>1)
  have b:=histogram (p:=p) id
  have c:=histogram (p:=p) (fun j=>j*(j-1))
  have M:=moments (p:=p) odd
  simp [sum_range_succ,ZMod.card] at a b c
  rw [M.1] at b
  rw [M.2,curve_count odd] at c
  dsimp only
  exact ⟨by omega,by omega,two_count odd ne,by omega⟩

/-- The nonzero cube permutation gives closed forms for every fiber frequency
when p−1 is coprime to 3. -/
theorem permuting (odd : p≠2) (ne : p≠3) (cop : (p-1).Coprime 3) :
    let n:=fun j=>(bin p j).card
    n 0=(p+1)/3 ∧ n 1=(p-1)/2 ∧ n 2=1 ∧ n 3=(p-5)/6 := by
  obtain ⟨a,b,c,d⟩:=counts (p:=p) odd ne
  rw [cop.symm.gcd_eq_one] at c
  rw [curve_permutation odd cop] at d
  dsimp only at *
  omega

end PrimeFactors.CubicDiscriminantFiberDistribution
