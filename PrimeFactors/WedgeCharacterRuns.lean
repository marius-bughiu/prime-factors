import PrimeFactors.WedgeCharacterHyperbola
import PrimeFactors.GroupedPrefixCertificate
import Mathlib.Data.Int.DivMod

/-! # Four affine floor totals for a run of the circle character sum -/
namespace PrimeFactors.WedgeCharacterRuns
open Finset ReciprocalFloorMoments WedgeCharacterHyperbola

private def floorTotal (n : ℕ) (a b : ℤ) (m : ℕ) : ℤ := (evaluate n a b m).total

private theorem floorTotal_eq (n : ℕ) (a b : ℤ) (m : ℕ) :
    floorTotal n a b m=∑ i∈range n,(a*i+b)/m := by
  rw [floorTotal,evaluate_correct]; rfl

/-- First index inside the requested residue class. -/
def offset (left r : ℕ) := (r+4-left%4)%4

private theorem lane_mem (left r i : ℕ) (rr : r<4) :
    (left+i)%4=r ↔ i%4=offset left r := by unfold offset; omega

private def laneTotal (left n : ℕ) (a b : ℤ) (m r : ℕ) : ℤ :=
  let o := offset left r
  floorTotal ((n+3-o)/4) (4*a) (b+a*o) m

private theorem lane (left n : ℕ) (a b : ℤ) (m r : ℕ) (rr : r<4) :
    (∑ i∈range n,if (left+i)%4=r then (a*i+b)/m else 0)=laneTotal left n a b m r := by
  let o := offset left r
  have small : o<4 := Nat.mod_lt _ (by decide)
  have indices : (range n).filter (fun i => (left+i)%4=r)=
      (range ((n+3-o)/4)).image (fun j => o+4*j) := by
    ext i
    simp only [mem_filter,mem_range,mem_image,lane_mem left r _ rr]
    change i<n ∧ i%4=o ↔ ∃ j, j<(n+3-o)/4 ∧ o+4*j=i
    constructor
    · rintro ⟨inside,res⟩
      exact ⟨i/4,by omega,by omega⟩
    · rintro ⟨j,inside,rfl⟩; omega
  rw [←sum_filter,indices,sum_image (by intro x _ y _ eq; omega),laneTotal,floorTotal_eq]
  apply sum_congr rfl
  intro i _
  push_cast
  congr 1
  dsimp only [o]
  ring

private theorem shifted (v j : ℤ) {q : ℕ} (qp : 0<q) :
    (v/q+j)/4=(v+j*q)/(q*4) := by
  rw [←Int.ediv_ediv_eq_ediv_mul _ (Int.natCast_nonneg q),Int.add_mul_ediv_right _ _ (by exact_mod_cast qp.ne')]

/-- Two progressions supply the signed quotient. The other two totals count
where its character prefix is one. All four use the same public run data. -/
def runTotal (left n : ℕ) (a b : ℤ) (q : ℕ) : ℤ :=
  laneTotal left n a b q 1-laneTotal left n a b q 3+
    (floorTotal n a (b+3*q) (q*4)-floorTotal n a (b+q) (q*4))

private theorem split_sign (x : ℕ) (z : ℤ) :
    ZMod.χ₄ x*z=(if x%4=1 then z else 0)-(if x%4=3 then z else 0) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> omega

/-- The statement applies to any integer affine numerators whose quotients
are the row heights throughout the whole run. -/
theorem count_run {D left n q : ℕ} (a b : ℤ) (qp : 0<q)
    (heights : ∀ i<n, (D/(left+i):ℕ)=(a*i+b)/q) :
    (∑ i∈range n,row D (left+i))=runTotal left n a b q := by
  let f (i : ℕ) := (a*i+b)/q
  have whole (i : ℕ) (hi : i∈range n) :
      row D (left+i) =
      (if (left+i)%4=1 then f i else 0)-(if (left+i)%4=3 then f i else 0)+
      (((a*i+(b+3*q))/(q*4))-((a*i+(b+q))/(q*4))) := by
    have h := heights i (mem_range.mp hi)
    rw [row,split_sign,axis]
    simp only [Int.natCast_ediv,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,h]
    have last := shifted (a*i+b) 1 qp
    simp only [one_mul] at last
    rw [shifted (a*i+b) 3 qp,last]
    simp only [f,add_assoc]
  rw [sum_congr rfl whole,sum_add_distrib,sum_sub_distrib,sum_sub_distrib]
  simp only [f,lane left n a b q 1 (by decide),lane left n a b q 3 (by decide),runTotal,floorTotal_eq,Nat.cast_mul,Nat.cast_ofNat]

/-- A verified shear run suffices to apply the four-total formula, with no
quantified row-height check remaining at the call site. -/
theorem certified {D left n p q K : ℕ} (qp : 0<q)
    (pass : GroupedPrefixCertificate.checkRun D p q K left n=true) :
    (∑ i∈range n,row D (left+i))=runTotal left n (-(p:ℤ)) ((K:ℤ)-p*left) q := by
  have pos : 0<p ∧ 0<left ∧ 0<n := by
    by_contra bad; simp [GroupedPrefixCertificate.checkRun,bad] at pass
  have levels := (GroupedPrefixCertificate.checkRun_iff pos.1 pos.2.1 pos.2.2).mp pass
  apply count_run _ _ qp
  intro i hi
  have level := levels i hi
  have cap : p*(left+i)≤K := level ▸ Nat.le_add_right ..
  have h := congrArg (fun x : ℕ => (x:ℤ)) (ReciprocalPrefixBlocks.quotient qp level)
  simp only [Int.natCast_ediv,Nat.cast_sub cap,Nat.cast_mul,Nat.cast_add] at h
  rw [Int.natCast_ediv,Nat.cast_add,h]
  congr 1
  ring

/-- The measured 40-bit example. The interval certificate and the four
affine totals reproduce the signed contribution of all 32 rows. -/
theorem example_run :
    GroupedPrefixCertificate.checkRun 1099511627759 131 13 86544053 330304 32=true ∧
    runTotal 330304 32 (-131) (86544053-131*330304) 13=177 := by
  have pass : GroupedPrefixCertificate.checkRun 1099511627759 131 13 86544053 330304 32=true := by
    apply (GroupedPrefixCertificate.checkRun_iff (by decide) (by decide) (by decide)).2
    have all : ∀ i : Fin 32, 86544053=131*(330304+i.val)+13*1099511627759/(330304+i.val) := by decide +kernel
    exact fun i hi => all ⟨i,hi⟩
  refine ⟨pass,?_⟩
  have eq := certified (by decide : 0<13) pass
  have value : (∑ i∈range 32,row 1099511627759 (330304+i))=177 := by
    simp only [row,ZMod.χ₄_nat_eq_if_mod_four,axis]
    decide +kernel
  exact eq.symm.trans value

end PrimeFactors.WedgeCharacterRuns
