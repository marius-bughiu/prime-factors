import PrimeFactors.JacobiEighthParity

/-! # Shifts of an inclusive rational Jacobi-prefix endpoint

At a position x near jN/d, a common prime divisor of x and N also divides
dx−jN. A nonzero integer of smaller magnitude than the least prime factor
therefore certifies that the position contributes an odd Jacobi symbol. -/

namespace PrimeFactors.RationalPrefixOffsetParity

open Finset JacobiEighthParity FractionalNonunitPrefix

/-- This local test does not require the denominator to be a unit. -/
theorem coprime_of_small_gap {N d j x : ℕ}
    (nonzero : (d*x:ℤ)-(j*N:ℤ) ≠ 0)
    (small : ((d*x:ℤ)-(j*N:ℤ)).natAbs < N.minFac) : x.Coprime N := by
  by_contra bad
  obtain ⟨p,pp,px,pn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have h₁ : (p:ℤ) ∣ (d:ℤ)*x := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr px) _
  have h₂ : (p:ℤ) ∣ (j:ℤ)*N := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr pn) _
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr nonzero) (Int.natCast_dvd.mp (dvd_sub h₁ h₂))
  exact (not_lt_of_ge ((Nat.minFac_le_of_dvd pp.two_le pn).trans bound)) small

private theorem residue_pos {N d j : ℕ} (cop : d.Coprime N) (jp : 0<j) (proper : j<d) :
    0<j*N%d := by
  by_contra! h
  have dvd := Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp h)
  exact (not_le_of_gt proper) (Nat.le_of_dvd jp (cop.dvd_of_dvd_mul_right dvd))

/-- The nonunit indices below two inclusive cutoffs form the same set when
every index strictly after the smaller and through the larger is a unit. -/
private theorem nonunits_equal {N a b : ℕ} (le : a≤b) (units : ∀x, a<x → x≤b → x.Coprime N) :
    nonunits N a=nonunits N b := by
  ext x
  simp only [FractionalNonunitPrefix.nonunits,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨pos,hi⟩,no⟩
    exact ⟨⟨pos,hi.trans le⟩,no⟩
  · rintro ⟨⟨pos,hi⟩,no⟩
    exact ⟨⟨pos,le_of_not_gt (fun gt=>no (units x gt hi))⟩,no⟩

private theorem displacement {N a b : ℕ} (nz : N≠0) (h : nonunits N a=nonunits N b) :
    (characterSum N b:ZMod 2) - characterSum N a = (b:ZMod 2) - a := by
  have left := JacobiEighthParity.parity nz a
  have right := JacobiEighthParity.parity nz b
  rw [h] at left
  linear_combination right-left

private theorem unit_in_window {N d j A R x : ℕ} (dp : 0<d) (floor_eq : A=j*N/d)
    (rempos : 0<j*N%d) (budget : d*R≤N.minFac) (lo : A<x+R) (hi : x≤A+R) :
    x.Coprime N := by
  let r:=j*N%d
  have hr : r<d := Nat.mod_lt _ dp
  have h : r+d*A=j*N := floor_eq ▸ Nat.mod_add_div _ _
  have high : d*x ≤ d*A+d*R := by simpa only [Nat.mul_add] using Nat.mul_le_mul_left d hi
  have lower : d*A+d ≤ d*x+d*R := by
    have le : A+1≤x+R := lo
    simpa only [Nat.mul_add,Nat.mul_one] using Nat.mul_le_mul_left d le
  have neq : d*x≠j*N := by
    intro eq
    have divides : d∣j*N := eq ▸ dvd_mul_right d x
    exact (Nat.ne_of_gt rempos) (Nat.mod_eq_zero_of_dvd divides)
  have cut₁ : d*x < j*N+N.minFac := by dsimp only [r] at h; omega
  have cut₂ : j*N < d*x+N.minFac := by omega
  have nonzero : (d*x:ℤ)-(j*N:ℤ)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast neq
  have up : (d*x:ℤ)-(j*N:ℤ)<N.minFac := by exact sub_lt_iff_lt_add.mpr (by exact_mod_cast (Nat.add_comm (j*N) _ ▸ cut₁))
  have dn : -(N.minFac:ℤ)<(d*x:ℤ)-(j*N:ℤ) := by
    have c : (j*N:ℤ)<d*x+N.minFac := by exact_mod_cast cut₂
    linarith
  apply coprime_of_small_gap nonzero
  omega

/-- Every shifted inclusive reading in this radius is the original reading
plus the parity of the signed displacement. -/
theorem symmetric {N d j R : ℕ} (nz : N≠0) (cop : d.Coprime N) (jp : 0<j) (proper : j<d)
    (budget : d*R≤N.minFac) {s : ℤ} (hs : s.natAbs≤R) :
    let A:=j*N/d
    (characterSum N ((A:ℤ)+s).toNat : ZMod 2) = (characterSum N A:ZMod 2) + (s:ZMod 2) := by
  let A:=j*N/d
  let b:=((A:ℤ)+s).toNat
  have dp : 0<d := jp.trans proper
  have rempos:=residue_pos cop jp proper
  have base : R≤A := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [Nat.mul_comm]
    exact budget.trans ((Nat.minFac_le (Nat.pos_of_ne_zero nz)).trans (Nat.le_mul_of_pos_left N jp))
  have intEq : (b:ℤ)=(A:ℤ)+s := by dsimp only [b]; rw [Int.toNat_of_nonneg (by omega)]
  have lc : A≤b+R := by omega
  have uc : b≤A+R := by omega
  have units (x : ℕ) (lo : A<x+R) (hi : x≤A+R) : x.Coprime N :=
    unit_in_window dp rfl rempos budget lo hi
  have same : nonunits N A=nonunits N b := by
    rcases le_total A b with h|h
    · exact nonunits_equal h (fun x l u=>units x (by omega) (by omega))
    · exact (nonunits_equal h (fun x l u=>units x (by omega) (by omega))).symm
  have val:=displacement nz same
  have changeCast : (b:ZMod 2)=(A:ZMod 2)+(s:ZMod 2) := by exact_mod_cast congrArg (Int.cast : ℤ→ZMod 2) intEq
  change (characterSum N b:ZMod 2)=(characterSum N A:ZMod 2)+s
  linear_combination val+changeCast

set_option exponentiation.threshold 4096 in
/-- The uniform radius at denominator 64 includes 2^1017 at both ends. -/
theorem full_width {p q j : ℕ} (pp : p.Prime) (qp : q.Prime) (pw : 2^1023≤p)
    (qw : 2^1023≤q) (jp : 0<j) (jd : j<64) {s : ℤ} (hs : s.natAbs≤2^1017) :
    let N:=p*q
    let A:=j*N/64
    (characterSum N ((A:ℤ)+s).toNat : ZMod 2) = (characterSum N A:ZMod 2) + (s:ZMod 2) := by
  have hp:=pp.odd_of_ne_two (show p≠2 by omega)
  have hq:=qp.odd_of_ne_two (show q≠2 by omega)
  have bd : 2^1023≤(p*q).minFac := by
    apply (Nat.le_minFac.mpr (fun k pk divides=>?_)).resolve_left (show p*q≠1 from
      (pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ qp.pos)).ne')
    rcases pk.dvd_mul.mp divides with left|right
    · rwa [(Nat.prime_dvd_prime_iff_eq pk pp).mp left]
    · rwa [(Nat.prime_dvd_prime_iff_eq pk qp).mp right]
  apply symmetric (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) ((hp.mul hq).coprime_two_left.pow_left 6) jp jd _ hs
  exact (show 64*2^1017=2^1023 by decide).le.trans bd

private theorem increment (N A : ℕ) :
    characterSum N (A+1)=characterSum N A+jacobiSym (A+1:ℕ) N := by
  dsimp only [characterSum]
  exact Finset.sum_Ioc_succ_top (Nat.zero_le A) _

/-- At the first position of gap exactly the least prime, the extension can
fail. The two added terms are respectively a unit sign and zero. -/
theorem sharp_example : Nat.Prime 73 ∧ Nat.Prime 89 ∧ 73*89=6497 ∧
    23*6497/64=2334 ∧ 64*2336-23*6497=73 ∧ Nat.gcd 2336 6497=73 ∧
    (characterSum 6497 2336 : ZMod 2) ≠ (characterSum 6497 2334 : ZMod 2)+(2:ZMod 2) := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  have step₁ := increment 6497 2334
  have step₂ := increment 6497 2335
  have sign : (jacobiSym (2335:ℕ) 6497:ZMod 2)=1 := by
    change (jacobiSym (2335:ℤ) 6497:ZMod 2)=1
    obtain unit | unit := jacobiSym.eq_one_or_neg_one (show Int.gcd (2335:ℤ) (6497:ℤ)=1 by decide)
    all_goals rw [unit]; decide
  have zero : jacobiSym (2336:ℕ) 6497=0 :=
    jacobiSym.eq_zero_iff.mpr ⟨by decide,by decide⟩
  change characterSum 6497 2335=characterSum 6497 2334+jacobiSym (2335:ℕ) 6497 at step₁
  change characterSum 6497 2336=characterSum 6497 2335+jacobiSym (2336:ℕ) 6497 at step₂
  rw [step₂,step₁,zero,add_zero,Int.cast_add,sign]
  exact fun h=>(by decide : (1:ZMod 2)≠2) (add_left_cancel h)

end PrimeFactors.RationalPrefixOffsetParity
