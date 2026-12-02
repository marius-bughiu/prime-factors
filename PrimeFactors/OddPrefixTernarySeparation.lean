import PrimeFactors.OddPrefixThirdSharedFloors

/-! # Two near-third sites read a folded residue modulo three -/

namespace PrimeFactors.OddPrefixTernarySeparation

open OddPrefixShiftKernel
open private PrimeFactors.OddPrimePrefixRecovery.odd_cast from PrimeFactors.OddPrimePrefixRecovery

noncomputable def bit {d : ℕ} (x : ZMod d) (j : ℕ) : Bit := ((j:ZMod d)*x).val
noncomputable def pair {d : ℕ} (x y : ZMod d) (j : ℕ) := bit x j+bit y j
noncomputable def middle {d : ℕ} (x : ZMod d) (j : ℕ) := pair x (3*x) j
noncomputable def folded {d : ℕ} (x : ZMod d) := min x.val (-x).val

theorem col_pair {d : ℕ} (a b : (ZMod d)ˣ) (j : ℕ) :
    pair a.val b.val j=column a (j:ZMod d)+column b (j:ZMod d) := rfl

private theorem floor {d : ℕ} [NeZero d] (odd : Odd d) (x : ZMod d) (j : ℕ) :
    middle x j=(((3*j*x.val/d)%3:ℕ):Bit) := by
  let z:=((j:ZMod d)*x).val
  have zz : (z:ZMod d)=(j:ZMod d)*x:=ZMod.natCast_zmod_val _
  have full : (j:ZMod d)*(3*x)=(3*z:ℕ):=by rw [Nat.cast_mul,zz]; push_cast; ring
  have dp:=NeZero.pos d
  have bound : 3*z/d<3:=(Nat.div_lt_iff_lt_mul dp).mpr (by have:=((j:ZMod d)*x).val_lt; dsimp [z]; omega)
  have rem : j*x.val%d=z:=by rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val]
  have div:=Nat.mod_add_div (j*x.val) d
  rw [rem] at div
  have total : 3*j*x.val=3*z+(3*(j*x.val/d))*d:=by linear_combination 3*div.symm
  have eq : (3*j*x.val/d)%3=3*z/d:=by
    rw [total,Nat.add_mul_div_right _ _ dp,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt bound]
  have parity:=congrArg (Nat.cast : ℕ→Bit) (Nat.mod_add_div (3*z) d)
  simp only [Nat.cast_add,Nat.cast_mul,PrimeFactors.OddPrimePrefixRecovery.odd_cast odd,
    one_mul,Nat.cast_ofNat,show (3:Bit)=1 by decide] at parity
  change (z:Bit)+(((j:ZMod d)*(3*x)).val:Bit)=_
  rw [full,ZMod.val_natCast,eq]
  linear_combination parity - CharTwo.add_self_eq_zero ((3*z/d:ℕ):Bit) + CharTwo.add_self_eq_zero (z:Bit)

private theorem negative {d : ℕ} [Fact d.Prime] (odd : Odd d) {x : ZMod d} (xn : x≠0)
    {j : ℕ} (jp : 0<j) (jd : j<d) : bit (-x) j=1+bit x j := by
  have jn : (j:ZMod d)≠0:=fun z=>Nat.not_dvd_of_pos_of_lt jp jd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)
  haveI : NeZero ((j:ZMod d)*x):=⟨mul_ne_zero jn xn⟩
  rw [bit,bit,mul_neg,ZMod.val_neg_of_ne_zero,Nat.cast_sub ((j:ZMod d)*x).val_lt.le,
    PrimeFactors.OddPrimePrefixRecovery.odd_cast odd,CharTwo.sub_eq_add]

private theorem three_ne {d : ℕ} (sp : 3<d) : (3:ZMod d)≠0 := fun z=>
  Nat.not_dvd_of_pos_of_lt (by decide : 0<3) sp ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp z)

private theorem even_middle {d : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {x : ZMod d} (xn : x≠0) {j : ℕ} (jp : 0<j) (jd : j<d) : middle (-x) j=middle x j := by
  rw [middle,pair,mul_neg,negative odd xn jp jd,negative odd (mul_ne_zero (three_ne sp) xn) jp jd,
    middle,pair]
  linear_combination CharTwo.add_self_eq_zero (1:Bit)

private theorem low {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {x : ZMod d} (xp : 0<x.val) (half : 2*x.val<d) :
    middle x (d/3)=(((x.val-1)%3:ℕ):Bit) ∧
    middle x ((d+2)/3)=((x.val%3:ℕ):Bit) := by
  have nz : d%3≠0:=fun z=>by
    rcases (Nat.dvd_prime prime.out).mp (Nat.dvd_of_mod_eq_zero z) with eq|eq <;> omega
  have bound : 3*(d/3)*x.val/d=x.val-1:=by
    apply Nat.div_eq_of_lt_le
    · have h:=Nat.mul_le_mul_right x.val (show d≤3*(d/3)+2 by omega)
      have pred:=congrArg (fun z=>z*d) (Nat.sub_add_cancel xp)
      dsimp only at pred
      nlinarith
    · have h:=Nat.mul_lt_mul_of_pos_right (show 3*(d/3)<d by omega) xp
      rw [Nat.sub_add_cancel xp]
      nlinarith
  have next : 3*((d+2)/3)*x.val/d=x.val:=by
    apply Nat.div_eq_of_lt_le
    · have h:=Nat.mul_le_mul_right x.val (show d≤3*((d+2)/3) by omega)
      nlinarith
    · have h:=Nat.mul_le_mul_right x.val (show 3*((d+2)/3)≤d+2 by omega)
      nlinarith
  simp [floor odd,bound,next]

/-- At the last site below one third and the first above, the two middle-third
indicator bits encode one residue modulo three of the folded factor ending. -/
theorem signature {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {x : ZMod d} (xn : x≠0) :
    middle x (d/3)=((((folded x-1)%3:ℕ)):Bit) ∧
    middle x ((d+2)/3)=(((folded x%3:ℕ)):Bit) := by
  haveI : NeZero x:=⟨xn⟩
  have lo : 0<x.val:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr xn)
  have hi:=x.val_lt
  have neg:=ZMod.val_neg_of_ne_zero x
  have od:=Nat.odd_iff.mp odd
  by_cases side : x.val≤(-x).val
  · rw [folded,min_eq_left side]
    exact low odd sp lo (by omega)
  · rw [folded,min_eq_right (by omega)]
    have nlow:=low (x:=-x) odd sp (by omega) (by omega)
    rw [even_middle odd sp xn (by omega : 0<d/3) (by omega),
      even_middle odd sp xn (by omega : 0<(d+2)/3) (by omega)] at nlow
    exact nlow

theorem same_residue {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {x y : ZMod d} (xn : x≠0) (yn : y≠0)
    (lo : middle x (d/3)=middle y (d/3))
    (hi : middle x ((d+2)/3)=middle y ((d+2)/3)) :
    folded x%3=folded y%3 := by
  obtain ⟨lx,hx⟩:=signature odd sp xn
  obtain ⟨ly,hy⟩:=signature odd sp yn
  have l:=(ZMod.natCast_eq_natCast_iff ..).mp ((lx.symm.trans lo).trans ly)
  have h:=(ZMod.natCast_eq_natCast_iff ..).mp ((hx.symm.trans hi).trans hy)
  change ((folded x-1)%3)%2=((folded y-1)%3)%2 at l
  change (folded x%3)%2=(folded y%3)%2 at h
  have pos {a : ZMod d} (an : a≠0) : 0<folded a:=by
    exact lt_min (Nat.pos_of_ne_zero ((ZMod.val_eq_zero a).not.mpr an))
      (Nat.pos_of_ne_zero ((ZMod.val_eq_zero (-a)).not.mpr (neg_ne_zero.mpr an)))
  have xp:=pos xn
  have yp:=pos yn
  omega

private theorem folded_near {d : ℕ} [Fact d.Prime] {a c : ZMod d} (an : a≠0) (cn : c≠0)
    (adj : a.val+1=c.val ∨ c.val+1=a.val) (eq : folded a%3=folded c%3) :
    a=c ∨ a= -c := by
  haveI : NeZero a:=⟨an⟩
  haveI : NeZero c:=⟨cn⟩
  have na:=ZMod.val_neg_of_ne_zero a
  have nc:=ZMod.val_neg_of_ne_zero c
  have ad:=a.val_lt
  have cd:=c.val_lt
  unfold folded at eq
  by_cases sideA : a.val≤(-a).val <;> by_cases sideC : c.val≤(-c).val
  · rw [min_eq_left sideA,min_eq_left sideC] at eq
    exact Or.inl (ZMod.val_injective d (by omega))
  · rw [min_eq_left sideA,min_eq_right (by omega)] at eq
    exact Or.inr (ZMod.val_injective d (by omega))
  · rw [min_eq_right (by omega),min_eq_left sideC] at eq
    exact Or.inr (by have h:=ZMod.val_injective d (show (-a).val=c.val by omega); rw [←h,neg_neg])
  · rw [min_eq_right (by omega),min_eq_right (by omega)] at eq
    exact Or.inl (neg_injective (ZMod.val_injective d (by omega : (-a).val=(-c).val)))

private theorem equivalent_of_first {d : ℕ} [Fact d.Prime] {a b c e : ZMod d}
    (cn : c≠0) (prod : a*b=c*e) (eq : a=c ∨ a= -c) : Equivalent a b c e := by
  rcases eq with rfl|rfl
  · exact Or.inl ⟨rfl,mul_left_cancel₀ cn prod⟩
  · refine Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩))
    apply mul_left_cancel₀ cn
    linear_combination -prod

private theorem scale {d : ℕ} [Fact d.Prime] {a b c e s : ZMod d} (ne : a≠c)
    (prod : a*b=c*e) (slopes : b-e=s*(a-c)) : b= -(s*c) ∧ e= -(s*a) := by
  constructor
  · apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp (show (a-c)*(b+s*c)=0 by linear_combination prod - c*slopes)).resolve_left
    exact sub_ne_zero.mpr ne
  · apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp (show (a-c)*(e+s*a)=0 by linear_combination prod - a*slopes)).resolve_left
    exact sub_ne_zero.mpr ne

private theorem middle_eq {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {a b c e : ZMod d} (an : a≠0) (cn : c≠0)
    (shape : (b=3*c ∧ e=3*a) ∨ (b= -(3*c) ∧ e= -(3*a)))
    {j : ℕ} (jp : 0<j) (jd : j<d) (read : pair a b j=pair c e j) :
    middle a j=middle c j := by
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · unfold middle pair at *
    linear_combination read + CharTwo.add_self_eq_zero (bit (3*a) j) - CharTwo.add_self_eq_zero (bit (3*c) j)
  · unfold middle pair at *
    rw [negative odd (mul_ne_zero (three_ne sp) cn) jp jd,
      negative odd (mul_ne_zero (three_ne sp) an) jp jd] at read
    linear_combination read + CharTwo.add_self_eq_zero (bit (3*a) j) - CharTwo.add_self_eq_zero (bit (3*c) j)

/-- Two near-third sites settle every multiplier-three comparison with
adjacent first endings, for either common sign of the multiplier. -/
theorem adjacent_triple {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {a b c e : ZMod d} (an : a≠0) (cn : c≠0) (prod : a*b=c*e)
    (adj : a.val+1=c.val ∨ c.val+1=a.val)
    (shape : (b=3*c ∧ e=3*a) ∨ (b= -(3*c) ∧ e= -(3*a)))
    (down : pair a b (d/3)=pair c e (d/3))
    (up : pair a b ((d+2)/3)=pair c e ((d+2)/3)) : Equivalent a b c e := by
  apply equivalent_of_first cn prod
  exact folded_near an cn adj (same_residue odd sp an cn
    (middle_eq odd sp an cn shape (by omega) (by omega) down)
    (middle_eq odd sp an cn shape (by omega) (by omega) up))

private theorem choices (s t : ℤ) (sn : s≠0) (tn : t≠0)
    (ls : -3≤s) (us : s≤3) (lt : -3≤t) (ut : t≤3) (par : s%2=t%2) :
    t=s ∨ t= -s ∨ ((s=1 ∨ s= -1) ∧ (t=3*s ∨ t= -3*s)) ∨
      ((t=1 ∨ t= -1) ∧ (s=3*t ∨ s= -3*t)) := by omega

/-- All product-matched comparisons whose first endings and whose second
endings differ by at most three as least residues are settled by three sites:
one, the rounded-down third, and the rounded-up third. -/
theorem three_sites {d : ℕ} [prime : Fact d.Prime] (odd : Odd d) (sp : 3<d)
    {a b c e : ZMod d} (an : a≠0) (bn : b≠0) (cn : c≠0) (en : e≠0)
    (prod : a*b=c*e)
    (ac : a.val≤c.val+3 ∧ c.val≤a.val+3) (be : b.val≤e.val+3 ∧ e.val≤b.val+3)
    (first : pair a b 1=pair c e 1)
    (down : pair a b (d/3)=pair c e (d/3))
    (up : pair a b ((d+2)/3)=pair c e ((d+2)/3)) : Equivalent a b c e := by
  by_cases eq : a=c
  · exact equivalent_of_first cn prod (Or.inl eq)
  by_cases eq' : b=e
  · exact Or.inl ⟨mul_right_cancel₀ en (eq' ▸ prod),eq'⟩
  let s:ℤ:=a.val-c.val
  let t:ℤ:=b.val-e.val
  have ns : s≠0:=fun z=>eq (ZMod.val_injective d (by dsimp only [s] at z; omega))
  have nt : t≠0:=fun z=>eq' (ZMod.val_injective d (by dsimp only [t] at z; omega))
  have sum : ((a.val+b.val:ℕ):Bit)=((c.val+e.val:ℕ):Bit):=by simpa [pair,bit] using first
  have p : (a.val+b.val)%2=(c.val+e.val)%2:=(ZMod.natCast_eq_natCast_iff ..).mp sum
  have cases:=choices s t ns nt (by dsimp [s]; omega) (by dsimp [s]; omega)
    (by dsimp [t]; omega) (by dsimp [t]; omega) (by dsimp [s,t]; omega)
  have st : (s:ZMod d)=a-c:=by simp [s]
  have tt : (t:ZMod d)=b-e:=by simp [t]
  have lift {u v : ℤ} {x y : ZMod d} (ux : (u:ZMod d)=x) (vy : (v:ZMod d)=y)
      {k : ℤ} (h : u=k*v) : x=(k:ZMod d)*y:=by rw [←ux,←vy,←Int.cast_mul,h]
  have triple {u v : ℤ} {x y z w : ZMod d} (uv : (u:ZMod d)=y-w) (vu : (v:ZMod d)=x-z)
      (ne : x≠z) (prod' : x*y=z*w) (ratio : u=3*v ∨ u= -3*v) :
      (y=3*z ∧ w=3*x) ∨ (y= -(3*z) ∧ w= -(3*x)) := by
    rcases ratio with h|h
    · exact Or.inr (by simpa using scale ne prod' (lift uv vu h))
    · exact Or.inl (by simpa using scale ne prod' (lift uv vu h))
  rcases cases with h|h|⟨near,ratio⟩|⟨near,ratio⟩
  · have h':=scale eq prod (lift tt st (k:=1) (by simpa using h))
    simp only [Int.cast_one,one_mul] at h'
    exact Or.inr (Or.inr (Or.inr ⟨by rw [h'.2,neg_neg],h'.1⟩))
  · have h':=scale eq prod (lift tt st (k:= -1) (by simpa using h))
    simp only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_neg] at h'
    exact Or.inr (Or.inl ⟨h'.2.symm,h'.1⟩)
  · exact adjacent_triple odd sp an cn prod (by dsimp only [s] at near; omega)
      (triple tt st eq prod ratio) down up
  · have prod' : b*a=e*c:=by rw [mul_comm b,mul_comm e,prod]
    have swap (j : ℕ) {x y : ZMod d} : pair x y j=pair y x j:=add_comm ..
    have out:=adjacent_triple odd sp bn en prod' (by dsimp only [t] at near; omega)
      (triple st tt eq' prod' ratio) ((swap _).trans (down.trans (swap _)))
      ((swap _).trans (up.trans (swap _)))
    rcases out with h|h|h|h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.2,h.1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.2,h.1⟩))

/-- The nonconstant quarter collision at d=37 is separated at the lower
one-third site even though its readings agree at the first and upper sites. -/
theorem example_37 :
    pair (1:ZMod 37) 26 1=pair (4:ZMod 37) 25 1 ∧ pair (1:ZMod 37) 26 12≠pair (4:ZMod 37) 25 12 ∧
    pair (1:ZMod 37) 26 13=pair (4:ZMod 37) 25 13 := by decide +kernel

private theorem nat_pair (d j a b : ℕ) :
    pair (a:ZMod d) (b:ZMod d) j=((j*a%d+j*b%d:ℕ):Bit) := by
  simp only [pair,bit,←Nat.cast_mul,ZMod.val_natCast,Nat.cast_add]

/-- At coordinate radius four, the two nonconstant rows (5,14) and (7,10)
collide on all three selected sites at every width greater than 36. They
disagree at the earlier site ceil(d/14). -/
theorem radius_four {d : ℕ} (odd : Odd d) (large : 36<d) :
    (5:ZMod d)*14=7*10 ∧
    (∀j∈({1,d/3,(d+2)/3}:Finset ℕ),pair (5:ZMod d) 14 j=pair (7:ZMod d) 10 j) ∧
    (∀j<(d+13)/14,pair (5:ZMod d) 14 j=pair (7:ZMod d) 10 j) ∧
    pair (5:ZMod d) 14 ((d+13)/14)≠pair (7:ZMod d) 10 ((d+13)/14) ∧
    pair (5:ZMod d) 14 1=1 ∧ pair (5:ZMod d) 14 2=0 := by
  have left (j : ℕ) : pair (5:ZMod d) 14 j=((j*5%d+j*14%d:ℕ):Bit):=by
    simpa only [Nat.cast_ofNat] using nat_pair d j 5 14
  have right (j : ℕ) : pair (7:ZMod d) 10 j=((j*7%d+j*10%d:ℕ):Bit):=by
    simpa only [Nat.cast_ofNat] using nat_pair d j 7 10
  have early {j : ℕ} (h : j*14<d) : pair (5:ZMod d) 14 j=pair (7:ZMod d) 10 j:=by
    rw [left j,right j,Nat.mod_eq_of_lt (by omega : j*5<d),Nat.mod_eq_of_lt h,
      Nat.mod_eq_of_lt (by omega : j*7<d),Nat.mod_eq_of_lt (by omega : j*10<d)]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (j*5+j*14)%2=(j*7+j*10)%2
    omega
  have near {j : ℕ} (lo : d≤3*j+2) (hi : 3*j≤d+2) :
      pair (5:ZMod d) 14 j=pair (7:ZMod d) 10 j:=by
    have q5 : j*5/d=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
    have q14 : j*14/d=4:=Nat.div_eq_of_lt_le (by omega) (by omega)
    have q7 : j*7/d=2:=Nat.div_eq_of_lt_le (by omega) (by omega)
    have q10 : j*10/d=3:=Nat.div_eq_of_lt_le (by omega) (by omega)
    have r5:=Nat.mod_add_div (j*5) d
    have r14:=Nat.mod_add_div (j*14) d
    have r7:=Nat.mod_add_div (j*7) d
    have r10:=Nat.mod_add_div (j*10) d
    rw [q5] at r5; rw [q14] at r14; rw [q7] at r7; rw [q10] at r10
    rw [left j,right j]
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (j*5%d+j*14%d)%2=(j*7%d+j*10%d)%2
    omega
  refine ⟨by ring,?_,fun j h=>early (by omega),?_,?_,?_⟩
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact early (by omega)
    all_goals exact near (by omega) (by omega)
  · let j:=(d+13)/14
    change pair (5:ZMod d) 14 j≠pair (7:ZMod d) 10 j
    rw [left j,right j,Nat.mod_eq_of_lt (by dsimp [j]; omega : j*5<d),
      Nat.mod_eq_sub_mod (by dsimp [j]; omega : d≤j*14),
      Nat.mod_eq_of_lt (by dsimp [j]; omega : j*14-d<d),
      Nat.mod_eq_of_lt (by dsimp [j]; omega : j*7<d),Nat.mod_eq_of_lt (by dsimp [j]; omega : j*10<d)]
    intro eq
    have p : (j*5+(j*14-d))%2=(j*7+j*10)%2:=(ZMod.natCast_eq_natCast_iff ..).mp eq
    have := Nat.odd_iff.mp odd
    dsimp [j] at p
    omega
  · rw [left 1,Nat.mod_eq_of_lt (by omega : 1*5<d),Nat.mod_eq_of_lt (by omega : 1*14<d)]
    decide
  · rw [left 2,Nat.mod_eq_of_lt (by omega : 2*5<d),Nat.mod_eq_of_lt (by omega : 2*14<d)]
    decide

end PrimeFactors.OddPrefixTernarySeparation
