import PrimeFactors.OddPrefixFlatPopulation

/-! # A nonconstant collision through a quarter of every sufficiently large prime grid -/

namespace PrimeFactors.OddPrefixQuarterCollision

open OddPrefixShiftKernel

/-- The factor-dependent normalized bit at site j. -/
noncomputable def row {d : ℕ} (a b : ZMod d) (j : ℕ) : ℕ :=
  (((j:ZMod d)*a).val+((j:ZMod d)*b).val)%2

theorem column_word {d : ℕ} (a b : (ZMod d)ˣ) (j : ℕ) :
    (row a.val b.val j:ZMod 2)=column a (j:ZMod d)+column b (j:ZMod d) := by
  simp [row,column]

noncomputable def third (d : ℕ) : ZMod d := (3:ZMod d)⁻¹

private theorem inv_three {d : ℕ} [Fact d.Prime] (large : 24<d) :
    (3:ZMod d)*third d=1 := by
  have n : (3:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega)
    ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  exact mul_inv_cancel₀ n

private theorem data {d : ℕ} [Fact d.Prime] (large : 24<d) (j : ℕ) (short : j<d) :
    let t:=third d
    let z:=((j:ZMod d)*t).val
    (3*z=j ∨ 3*z=j+d ∨ 3*z=j+2*d) ∧
      row 1 (4*t) j=(j+(z+j)%d)%2 ∧ row 4 t j=(4*j%d+z)%2 := by
  let t:=third d
  let z:=((j:ZMod d)*t).val
  have zz : (z:ZMod d)=(j:ZMod d)*t:=ZMod.natCast_zmod_val _
  have thr : (3:ZMod d)*(j*t)=j:=by
    calc
      _ = (3*t)*j := by ring
      _ = j := by rw [inv_three large,one_mul]
  have congr : (3*z)%d=j:=by
    have eq : ((3*z:ℕ):ZMod d)=(j:ZMod d):=by rw [Nat.cast_mul,zz]; exact thr
    have h : (3*z)%d = j%d := (ZMod.natCast_eq_natCast_iff ..).mp eq
    exact h.trans (Nat.mod_eq_of_lt short)
  have v : z<d:=ZMod.val_lt _
  have lim : 3*z/d<3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have div:=Nat.mod_add_div (3*z) d
  rw [congr] at div
  have vals : 3*z=j ∨ 3*z=j+d ∨ 3*z=j+2*d:=by
    let k : ℕ:=3*z/d
    have lim' : k<3:=lim
    change j+d*k=3*z at div
    have options (v : ℕ) (small : v<3) : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases options k lim' with h|h|h <;> rw [h] at div <;> omega
  have four : (j:ZMod d)*(4*t)=(z+j:ℕ) := by
    rw [Nat.cast_add,zz]
    linear_combination thr
  have mul4 : (j:ZMod d)*4=(4*j:ℕ) := by push_cast; ring
  refine ⟨vals,?_,?_⟩
  · change row 1 (4*t) j=_
    rw [row,mul_one,ZMod.val_natCast,Nat.mod_eq_of_lt short,four,ZMod.val_natCast]
  · change row 4 t j=_
    rw [row,mul4,ZMod.val_natCast]

/-- At the two sites after floor(d/4), matching depends on one public
congruence. At every earlier site there is no wrap in either comparison. -/
theorem criterion {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 24<d)
    {j : ℕ} (early : j≤d/4+2) :
    row 1 (4*third d) j=row 4 (third d) j ↔ 4*j<d ∨ j%3=d%3 := by
  have jd : j<d:=by omega
  obtain ⟨branches,left,right⟩:=data large j jd
  let z:=((j:ZMod d)*third d).val
  change row 1 (4*third d) j=(j+(z+j)%d)%2 at left
  change row 4 (third d) j=(4*j%d+z)%2 at right
  have zd : z<d:=ZMod.val_lt _
  have odd' := Nat.odd_iff.mp odd
  have residue {n : ℕ} (lt : n<2*d) : n%d=if n<d then n else n-d:=by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have notThree : d%3≠0:=by
    intro eq
    rcases (Nat.dvd_prime (Fact.out : d.Prime)).mp (Nat.dvd_of_mod_eq_zero eq) with h|h <;> omega
  rw [left,right,residue (n:=z+j) (by omega),residue (n:=4*j) (by omega)]
  change 3*z=j ∨ 3*z=j+d ∨ 3*z=j+2*d at branches
  rcases branches with h|h|h <;> split_ifs <;> omega

/-- Last matching site before the first difference, valid at every prime beyond 24. -/
def last (d : ℕ) := d/4+(if d%4=1 then 1 else 0)

theorem exact_threshold {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 24<d) :
    (∀j≤last d,row 1 (4*third d) j=row 4 (third d) j) ∧
      row 1 (4*third d) (last d+1)≠row 4 (third d) (last d+1) := by
  have := Nat.odd_iff.mp odd
  constructor
  · intro j hj
    unfold last at hj
    split at hj <;> exact (criterion odd large (by omega)).mpr (by omega)
  · intro h
    unfold last at h
    split at h <;> have := (criterion odd large (by omega)).mp h <;> omega

/-- The common prefix already takes both bit values. The partners in each row
have the same public product, and the two pairs are inequivalent. -/
theorem nonconstant {d : ℕ} [Fact d.Prime] (odd : Odd d) (large : 24<d) :
    (1:ZMod d)*(4*third d)=4*third d ∧
    row 1 (4*third d) 3=1 ∧ row 1 (4*third d) 6=0 ∧ 6≤last d ∧
    ¬Equivalent (1:ZMod d) (4*third d) 4 (third d) := by
  have th := inv_three (d:=d) large
  have tz : (6:ZMod d)*third d=2:=by linear_combination 2*th
  have at3:=((data large 3 (by omega)).2.2)
  have at6:=((data large 6 (by omega)).2.2)
  simp only [Nat.cast_ofNat,th,tz,ZMod.val_one'' (show d≠1 by omega),
    show (2:ZMod d).val=2 from ZMod.val_ofNat_of_lt (by omega : 2<d),
    show 4*3%d=12 from Nat.mod_eq_of_lt (by omega : 4*3<d),
    show 4*6%d=24 from Nat.mod_eq_of_lt (by omega : 4*6<d)] at at3 at6
  have eq:= (exact_threshold odd large).1
  have six : 6≤last d:=by unfold last; omega
  refine ⟨one_mul _,(eq 3 (by omega)).trans at3,(eq 6 six).trans at6,six,?_⟩
  have pos (i : ℕ) (ip : 0 < i) (id : i<d) : (i:ZMod d)≠0:=fun z=>
    Nat.not_dvd_of_pos_of_lt ip id ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  rintro (⟨a,_⟩|⟨a,_⟩|⟨a,_⟩|⟨a,_⟩)
  · exact pos 3 (by decide) (by omega) (by linear_combination -a)
  · rw [←a,mul_one] at th
    exact pos 2 (by decide) (by omega) (by linear_combination th)
  · exact pos 5 (by decide) (by omega) (by linear_combination a)
  · have neg : third d= -1:=by rw [a,neg_neg]
    rw [neg,mul_neg,mul_one] at th
    exact pos 4 (by decide) (by omega) (by linear_combination -th)

/-- The actual, inclusive Jacobi-prefix parity at grid site j. -/
noncomputable def measured (d N j : ℕ) : ZMod 2 :=
  JacobiEighthParity.characterSum N (j*N/d)

private noncomputable def floors (p q d j : ℕ) : ZMod 2 :=
  ((j*(p*q)/d:ℕ):ZMod 2)-((j*p/d:ℕ):ZMod 2)-((j*q/d:ℕ):ZMod 2)+((j/d:ℕ):ZMod 2)

/-- A pair of actual prime products, matched modulo 74, agree through site
ten at d=37 and separate at eleven. -/
theorem measured_control :
    1259*1321=1663139 ∧ 2557*2689=6875773 ∧
    1663139%74=63 ∧ 6875773%74=63 ∧
    (∀j≤10,measured 37 1663139 j=measured 37 6875773 j) ∧
    measured 37 1663139 11≠measured 37 6875773 11 := by
  have left (j : ℕ) : measured 37 1663139 j=floors 1259 1321 37 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=1259) (q:=1321) (by norm_num) (by norm_num) (by decide) j 37
  have right (j : ℕ) : measured 37 6875773 j=floors 2557 2689 37 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=2557) (q:=2689) (by norm_num) (by norm_num) (by decide) j 37
  have same : ∀j : Fin 11,floors 1259 1321 37 j=floors 2557 2689 37 j:=by decide +kernel
  exact ⟨by decide,by decide,by decide,by decide,
    fun j hj=>(left j).trans ((same ⟨j,by omega⟩).trans (right j).symm),
    by rw [left,right]; decide +kernel⟩

end PrimeFactors.OddPrefixQuarterCollision
