import PrimeFactors.BinaryRowHammingMoments
import PrimeFactors.OddPrefixLehmerPopulation

/-! # The correlation between a Lehmer row at one and at three

The product of two local parity signs is −1 exactly on the middle third.
After reflection through modular inversion, the joint row bias therefore
counts a single square on the modular hyperbola. -/

namespace PrimeFactors.LehmerThirdSiteCollision

open Finset OddPrefixShiftKernel OddPrefixLehmerPopulation BinaryRowHammingMoments
open scoped BigOperators Classical

variable {l : ℕ} [pr : Fact l.Prime]

def middle (x : U l) : Prop := l≤3*x.val.val ∧ 3*x.val.val<2*l

noncomputable def flag (x : U l) : ℚ := if middle x then 1 else 0
noncomputable def density (l : ℕ) [Fact l.Prime] : ℚ := 𝔼 x : U l,flag x
noncomputable def square (r : U l) : ℚ := 𝔼 x : U l,flag x*flag (r/x)

private def cop (large : 3<l) : Nat.Coprime 3 l := Nat.prime_three.coprime_iff_not_dvd.mpr
  (fun h=>large.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr.out).mp h))

noncomputable def three (large : 3<l) : U l := ZMod.unitOfCoprime 3 (cop large)

private theorem local_bit (large : 3<l) (x : U l) :
    column x 1+column x (three large).val=(if middle x then (1:Bit) else 0) := by
  let a:=x.val.val
  have al : a<l:=x.val.val_lt
  have lo:=Nat.odd_iff.mp (pr.out.odd_of_ne_two (by omega))
  have triple : (((three large).val)*x.val).val=3*a%l:=by
    rw [show (three large).val=(3:ZMod l) from ZMod.coe_unitOfCoprime ..]
    rw [←ZMod.val_natCast (n:=l) (3*a)]
    simp [a]
  change ((1*x.val).val:Bit)+(((three large).val*x.val).val:Bit)=_
  rw [one_mul,triple,←Nat.cast_add]
  by_cases low : 3*a<l
  · rw [if_neg (show ¬middle x by dsimp [middle]; change ¬(l≤3*a ∧ _) ; omega),←Nat.cast_zero (R:=Bit)]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (a+3*a%l)%2=0%2; rw [Nat.mod_eq_of_lt low]; omega
  by_cases mid : 3*a<2*l
  · rw [if_pos (show middle x by exact ⟨le_of_not_gt low,mid⟩),←Nat.cast_one (R:=Bit)]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (a+3*a%l)%2=1%2
    rw [Nat.mod_eq_sub_mod (by omega : l≤3*a),Nat.mod_eq_of_lt (by omega : 3*a-l<l)]; omega
  · rw [if_neg (show ¬middle x by intro h; exact mid h.2),←Nat.cast_zero (R:=Bit)]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (a+3*a%l)%2=0%2
    rw [Nat.mod_eq_sub_mod (by omega : l≤3*a),Nat.mod_eq_sub_mod (by omega : l≤3*a-l),
      Nat.mod_eq_of_lt (by omega : 3*a-l-l<l)]; omega

private theorem local_sign (large : 3<l) (x : U l) :
    sign (column x 1)*sign (column x (three large).val)=1-2*flag x := by
  rw [←sign_add,local_bit]
  by_cases h : middle x <;> norm_num [h,flag,sign]

private theorem inverse_mean (r : U l) (f : U l→ℚ) : (𝔼 x,f (r/x))=𝔼 x,f x := by
  let e:=(Equiv.inv (U l)).trans (Equiv.mulLeft r)
  apply Fintype.expect_equiv e
  intro x; simp [e,div_eq_mul_inv]

/-- At fixed public r the square's area is a count divided by l−1. -/
theorem fixed_joint (large : 3<l) (r : U l) :
    joint (row r 1) (row r (three large))=1-4*density l+4*square r := by
  have point (x) : sign (row r 1 x)*sign (row r (three large) x)=
      1-2*flag x-2*flag (r/x)+4*(flag x*flag (r/x)) := by
    simp only [row,Units.val_one,sign_add]
    rw [show sign (column x 1)*sign (column (r/x) 1)*
        (sign (column x (three large).val)*sign (column (r/x) (three large).val)) =
        (sign (column x 1)*sign (column x (three large).val))*
        (sign (column (r/x) 1)*sign (column (r/x) (three large).val)) by ring,
      local_sign,local_sign]; ring
  simp only [joint,point,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,←mul_expect,
    inverse_mean,density,square]; ring

/-- After averaging over products, the two middle hits become independent.
The signed two-site correlation tends to 1/9, since density tends to 1/3. -/
theorem average_joint (large : 3<l) :
    (𝔼 r,joint (row r 1) (row r (three large)))=(1-2*density l)^2 := by
  have perm (x : U l) : (𝔼 r,flag (r/x))=𝔼 y : U l,flag y := by
    apply Fintype.expect_equiv (Equiv.mulRight x⁻¹)
    intro r; simp [div_eq_mul_inv]
  have area : (𝔼 r : U l,square r)=(density l)^2:=by
    unfold square
    rw [expect_comm]
    simp only [←mul_expect,perm,←expect_mul,density,pow_two]
  simp_rw [fixed_joint large]
  rw [expect_add_distrib,Fintype.expect_const,←mul_expect,area]; ring

/-- The extra averaged collision probability comes from the joint term
even if every individual site had a fair marginal. -/
theorem average_floor (large : 3<l) :
    1+(1-2*density l)^4≤4*(𝔼 r,collision (row r 1) (row r (three large))) := by
  let b:=fun r : U l=>joint (row r 1) (row r (three large))
  let m:=(1-2*density l)^2
  have mu : (𝔼 r,b r)=m:=average_joint large
  have non : 0≤(𝔼 r,(b r-m)^2):=expect_nonneg (fun _ _=>sq_nonneg _)
  have ex (r) : (b r-m)^2=b r^2-(2*m)*b r+m^2:=by ring
  simp only [ex,expect_add_distrib,expect_sub_distrib,←mul_expect,Fintype.expect_const,mu] at non
  have cap (r : U l) : 1+b r^2≤4*collision (row r 1) (row r (three large)):=by
    rw [collision_formula]; dsimp [b]; nlinarith only [sq_nonneg (meanSign (row r 1)),sq_nonneg (meanSign (row r (three large)))]
  have total:=expect_le_expect (s:=univ) (fun r _=>cap r)
  rw [expect_add_distrib,Fintype.expect_const,←mul_expect] at total
  dsimp [m] at non
  nlinarith only [non,total]

/-- The central third runs from ceil(l/3) through floor((2l−1)/3).
This formula counts the actual unit representatives. -/
theorem density_value (large : 3<l) :
    density l=(((2*l-1)/3-(l+2)/3+1:ℕ):ℚ)/(l-1:ℕ) := by
  let T:=(univ : Finset (U l)).filter middle
  let I:=Icc ((l+2)/3) ((2*l-1)/3)
  have card : T.card=I.card := by
    apply card_bij (fun (x : U l) _=>x.val.val)
    · intro x hx; have h:=(mem_filter.mp hx).2
      change l≤3*x.val.val ∧ 3*x.val.val<2*l at h
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro x _ y _ eq; exact Units.ext (ZMod.val_injective l eq)
    · intro i hi
      have lim:=mem_Icc.mp hi
      have small : i<l:=by omega
      have nz : (i:ZMod l)≠0:=by
        intro z; have vv:=congrArg ZMod.val z
        rw [ZMod.val_zero,ZMod.val_natCast,Nat.mod_eq_of_lt small] at vv; omega
      let x : U l:=Units.mk0 (i:ZMod l) nz
      have value : x.val.val=i := by simp [x,ZMod.val_natCast,Nat.mod_eq_of_lt small]
      refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,value⟩
      change l≤3*x.val.val ∧ 3*x.val.val<2*l
      rw [value]; omega
  rw [density,Fintype.expect_eq_sum_div_card,ZMod.card_units_eq_totient,Nat.totient_prime pr.out]
  simp only [flag,sum_boole]
  change (T.card:ℚ)/_=_
  rw [card,Nat.card_Icc]
  congr 2; omega

end PrimeFactors.LehmerThirdSiteCollision
