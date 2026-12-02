import PrimeFactors.FiniteRationalPrefixAmbiguity

/-! # Finite differences of parity columns at an odd modulus

The column at a unit multiplier alternates as its residue advances by one.
Its inverse-step difference is constant except at zero. Four commuting
differences therefore turn a two-column collision into a reflection of
four point masses. -/

namespace PrimeFactors.OddPrefixShiftKernel

open Finset

abbrev Bit := ZMod 2

/-- Parity of the canonical residue, as a function of the multiplier site. -/
noncomputable def column {l : ℕ} (a : (ZMod l)ˣ) (j : ZMod l) : Bit := ((j*a.val).val : Bit)

private noncomputable def atom {A : Type*} [DecidableEq A] (a : A) (j : A) : Bit :=
  if j=a then 1 else 0

private def diff {A : Type*} [AddCommGroup A] (a : A) (f : A→Bit) (j : A) := f (j-a)+f j

private theorem diff_add {A : Type*} [AddCommGroup A] (a : A) (f g : A→Bit) :
    diff a (f+g)=diff a f+diff a g := by ext j; simp only [diff,Pi.add_apply]; abel

private theorem diff_comm {A : Type*} [AddCommGroup A] (a b : A) (f : A→Bit) :
    diff a (diff b f)=diff b (diff a f) := by
  ext j
  simp only [diff,sub_sub,add_comm a b]
  abel

private theorem step {l : ℕ} [NeZero l] (odd : Odd l) (y : ZMod l) :
    (((y-1).val:Bit)+(y.val:Bit))=1+atom 0 y := by
  by_cases zero : y=0
  · subst y
    have ly : ((l:ℕ):Bit)=1 := (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.odd_iff.mp odd)
    have pos := NeZero.pos l
    have prev : ((l-1:ℕ):Bit)=0 := by
      rw [Nat.cast_sub (by omega : 1≤l),ly,Nat.cast_one,sub_self]
    have v : (-1:ZMod l).val=l-1 := by cases l with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact ZMod.val_neg_one n
    simp only [zero_sub,v,ZMod.val_zero,Nat.cast_zero,add_zero,prev,atom,if_pos rfl]
    decide
  · have pos : 0<y.val := Nat.pos_of_ne_zero (fun h=>zero ((ZMod.val_eq_zero y).mp h))
    have less : y.val-1<l := (Nat.sub_le _ _).trans_lt y.val_lt
    have repr : ((y.val-1:ℕ):ZMod l)=y-1 := by rw [Nat.cast_sub (by omega : 1≤y.val),ZMod.natCast_zmod_val,Nat.cast_one]
    rw [←repr,ZMod.val_natCast,Nat.mod_eq_of_lt less,Nat.cast_sub (by omega : 1≤y.val),Nat.cast_one]
    simp only [atom,if_neg zero,add_zero,CharTwo.sub_eq_add]
    calc (y.val:Bit)+1+y.val = ((y.val:Bit)+y.val)+1 := by abel
      _ = 1 := by rw [CharTwo.add_self_eq_zero,zero_add]

private theorem diff_column {l : ℕ} [NeZero l] (odd : Odd l) (a : (ZMod l)ˣ) :
    diff (a⁻¹: (ZMod l)ˣ).val (column a)=(fun j=>1+atom 0 j) := by
  funext j
  have s:=step odd (j*a.val)
  have iff : j*a.val=0 ↔ j=0 := by
    constructor
    · intro h
      have t:=congrArg (·*(a⁻¹:(ZMod l)ˣ).val) h
      simpa only [mul_assoc,Units.mul_inv, mul_one,zero_mul] using t
    · rintro rfl; exact zero_mul _
  simpa only [diff,column,sub_mul,Units.inv_mul,atom,iff] using s

private theorem atom_shift {A : Type*} [AddCommGroup A] [DecidableEq A] (a b j : A) :
    atom a (j-b)=atom (a+b) j := by simp only [atom,sub_eq_iff_eq_add]

private theorem triple {A : Type*} [AddCommGroup A] [DecidableEq A] (a b c j : A) :
    diff a (diff b (diff c (fun x=>1+atom 0 x))) j =
      atom 0 j + atom a j + atom b j + atom c j + atom (a+b) j + atom (a+c) j +
        atom (b+c) j + atom (a+b+c) j := by
  simp only [diff,atom_shift,zero_add]
  simp only [add_comm b a,add_comm c a,add_comm c b,show c+b+a=a+b+c by abel,
    show b+c+a=a+b+c by abel]
  ring_nf
  all_goals simp only [show (8:Bit)=0 by decide,zero_add]

/-- The parity multiplicities at the four inverses and at their reflections
about half the sum agree at every position. The reflection step uses no field. -/
theorem reflection {l : ℕ} [NeZero l] (odd : Odd l) (a b c e : (ZMod l)ˣ)
    (same : ∀j,column a j+column b j=column c j+column e j) :
    let u:=(a⁻¹: (ZMod l)ˣ).val
    let v:=(b⁻¹: (ZMod l)ˣ).val
    let w:=(c⁻¹: (ZMod l)ˣ).val
    let z:=(e⁻¹: (ZMod l)ˣ).val
    let s:=u+v+w+z
    ∀j, (if j=u then (1:Bit) else 0)+(if j=v then 1 else 0)+(if j=w then 1 else 0)+(if j=z then 1 else 0)=
      (if j=s-u then 1 else 0)+(if j=s-v then 1 else 0)+(if j=s-w then 1 else 0)+(if j=s-z then 1 else 0) := by
  let u:=(a⁻¹: (ZMod l)ˣ).val
  let v:=(b⁻¹: (ZMod l)ˣ).val
  let w:=(c⁻¹: (ZMod l)ˣ).val
  let z:=(e⁻¹: (ZMod l)ˣ).val
  let H (f:ZMod l→Bit):=diff u (diff v (diff w (diff z f)))
  have addH (f g : ZMod l→Bit) : H (f+g)=H f+H g := by simp only [H,diff_add]
  have h:=congrArg H (funext same : column a+column b=column c+column e)
  rw [addH,addH] at h
  have A : H (column a)=diff v (diff w (diff z (fun x=>1+atom 0 x))) := by
    dsimp only [H]
    rw [diff_comm u v,diff_comm u w,diff_comm u z,diff_column odd a]
  have B : H (column b)=diff u (diff w (diff z (fun x=>1+atom 0 x))) := by
    dsimp only [H]
    rw [diff_comm v w,diff_comm v z,diff_column odd b]
  have C : H (column c)=diff u (diff v (diff z (fun x=>1+atom 0 x))) := by
    dsimp only [H]
    rw [diff_comm w z,diff_column odd c]
  have E : H (column e)=diff u (diff v (diff w (fun x=>1+atom 0 x))) := by dsimp only [H]; rw [diff_column odd e]
  rw [A,B,C,E] at h
  dsimp only
  intro j
  have eval:=congrFun h j
  simp only [Pi.add_apply,triple] at eval
  change atom u j+atom v j+atom w j+atom z j=
    atom (u+v+w+z-u) j+atom (u+v+w+z-v) j+atom (u+v+w+z-w) j+atom (u+v+w+z-z) j
  rw [show u+v+w+z-u=v+w+z by abel,show u+v+w+z-v=u+w+z by abel,
    show u+v+w+z-w=u+v+z by abel,show u+v+w+z-z=u+v+w by abel]
  linear_combination (norm := (ring_nf; simp only [show (2:Bit)=0 by decide,mul_zero,zero_add,sub_zero,add_zero,neg_zero])) eval

/-- Unordered equality after an optional common sign. -/
def Equivalent {G : Type*} [Neg G] (a b c e : G) : Prop :=
  (a=c ∧ b=e) ∨ (a=e ∧ b=c) ∨ (a = -c ∧ b = -e) ∨ (a = -e ∧ b = -c)

private theorem reflect_sum {A : Type*} [AddCommGroup A] [DecidableEq A] (T : Finset A) (s : A)
    (closed : ∀j∈T,s-j∈T) : (∑t∈T,t)=T.card • s-∑t∈T,t := by
  have eq : T.image (s-·)=T := by
    ext j
    constructor
    · rintro h
      obtain ⟨k,inside,rfl⟩:=mem_image.mp h
      exact closed k inside
    · intro h
      exact mem_image.mpr ⟨s-j,closed j h,sub_sub_cancel s j⟩
  calc (∑t∈T,t) = ∑t∈T.image (s-·),t := by rw [eq]
    _ = ∑t∈T,(s-t) := sum_image (fun _ _ _ _ e=>sub_right_injective e)
    _ = _ := by rw [sum_sub_distrib,sum_const]

private theorem half_cancel {l : ℕ} (odd : Odd l) {x y : ZMod l} (eq : x+x=y+y) : x=y := by
  have unit : IsUnit (2:ZMod l) := (ZMod.isUnit_iff_coprime 2 l).mpr odd.coprime_two_left
  apply unit.mul_left_cancel
  simpa only [two_mul] using eq

private theorem atomic_mem {A : Type*} [DecidableEq A] {u v w z j : A}
    (uv : u≠v) (uw : u≠w) (uz : u≠z) (vw : v≠w) (vz : v≠z) (wz : w≠z) :
    atom u j+atom v j+atom w j+atom z j≠0 ↔ j∈({u,v,w,z}:Finset A) := by
  by_cases ju : j=u
  · subst j; simp [atom,uv,uw,uz]
  by_cases jv : j=v
  · subst j; simp [atom,uv.symm,vw,vz]
  by_cases jw : j=w
  · subst j; simp [atom,uw.symm,vw.symm,wz]
  by_cases jz : j=z
  · subst j; simp [atom,uz.symm,vz.symm,wz.symm]
  simp [atom,ju,jv,jw,jz]

private theorem repeated {l : ℕ} (odd : Odd l) {r a b s : ZMod l} (rn : r≠0)
    (sum : s=r+r+a+b) (refl : ∀j,atom a j+atom b j=atom a (s-j)+atom b (s-j)) : a=b := by
  by_contra ab
  have support (x : ZMod l) : atom a x+atom b x ≠ 0 ↔ x∈({a,b}:Finset (ZMod l)) := by
    by_cases xa : x=a
    · subst x; simp [atom,ab]
    by_cases xb : x=b
    · subst x; simp [atom,xa]
    simp [atom,xa,xb]
  have sums:=reflect_sum {a,b} s (fun j hj=>(support _).mp ((refl j) ▸ (support j).mpr hj))
  simp [ab] at sums
  have same : a+b=s := half_cancel odd (by linear_combination sums)
  have zero : r=0 := half_cancel odd (by rw [sum] at same; linear_combination -same)
  exact rn zero

private theorem full_support {l : ℕ} (odd : Odd l) {u v w z : ZMod l} (un : u≠0)
    (uv : u≠v) (uw : u≠w) (uz : u≠z) (vw : v≠w) (vz : v≠z) (wz : w≠z)
    (refl : ∀j, let s:=u+v+w+z
      atom u j+atom v j+atom w j+atom z j=atom u (s-j)+atom v (s-j)+atom w (s-j)+atom z (s-j)) :
    Equivalent u v w z ∨ (u = -v ∧ w = -z) := by
  let s:=u+v+w+z
  let T:Finset (ZMod l):={u,v,w,z}
  have closed (j : ZMod l) (hj : j∈T) : s-j∈T :=
    (atomic_mem uv uw uz vw vz wz).mp ((refl j) ▸ (atomic_mem uv uw uz vw vz wz).mpr hj)
  have sums:=reflect_sum T s closed
  have card : T.card=4 := by simp [T,uv,uw,uz,vw,vz,wz]
  have total : (∑j∈T,j)=s := by simp [T,s,uv,uw,uz,vw,vz,wz,add_assoc]
  rw [card,total] at sums
  have zero : s=0 := by
    apply half_cancel odd
    rw [nsmul_eq_mul] at sums
    norm_num only [Nat.cast_ofNat] at sums
    linear_combination -sums
  have options:=closed u (by simp [T])
  rw [zero,zero_sub] at options
  simp only [T,mem_insert,mem_singleton] at options
  rcases options with one|two|three|four
  · exact (un (half_cancel odd (by linear_combination -one))).elim
  · right
    refine ⟨by rw [←two,neg_neg],?_⟩
    dsimp only [s] at zero
    linear_combination zero+two
  · left; right; right; left
    refine ⟨by rw [←three,neg_neg],?_⟩
    dsimp only [s] at zero
    linear_combination zero+three
  · left; right; right; right
    refine ⟨by rw [←four,neg_neg],?_⟩
    dsimp only [s] at zero
    linear_combination zero+four

private theorem repeated_four {l : ℕ} (odd : Odd l) {r a b s : ZMod l} (rn : r≠0)
    (sum : s=r+r+a+b) {f : ZMod l→Bit} (refl : ∀j,f j=f (s-j))
    (shape : ∀j,f j=atom r j+atom r j+atom a j+atom b j) : a=b := by
  apply repeated odd rn sum
  intro j
  simpa only [shape,CharTwo.add_self_eq_zero,zero_add] using refl j

private theorem core {l : ℕ} (odd : Odd l) {u v w z : ZMod l} (un : u≠0) (vn : v≠0) (wn : w≠0)
    (refl : ∀j, let s:=u+v+w+z
      atom u j+atom v j+atom w j+atom z j=atom u (s-j)+atom v (s-j)+atom w (s-j)+atom z (s-j)) :
    Equivalent u v w z ∨ (u=v ∧ w=z) ∨ (u = -v ∧ w = -z) := by
  by_cases uv : u=v
  · subst v
    have same : w=z := repeated_four odd un (s:=u+u+w+z) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inr (Or.inl ⟨rfl,same⟩)
  by_cases uw : u=w
  · subst w
    have same : v=z := repeated_four odd un (s:=u+v+u+z) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inl (Or.inl ⟨rfl,same⟩)
  by_cases uz : u=z
  · subst z
    have same : v=w := repeated_four odd un (s:=u+v+w+u) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inl (Or.inr (Or.inl ⟨rfl,same⟩))
  by_cases vw : v=w
  · subst w
    have same : u=z := repeated_four odd vn (s:=u+v+v+z) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inl (Or.inr (Or.inl ⟨same,rfl⟩))
  by_cases vz : v=z
  · subst z
    have same : u=w := repeated_four odd vn (s:=u+v+w+v) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inl (Or.inl ⟨same,rfl⟩)
  by_cases wz : w=z
  · subst z
    have same : u=v := repeated_four odd wn (s:=u+v+w+w) (by abel) refl (fun _=>by ac_rfl)
    exact Or.inr (Or.inl ⟨same,rfl⟩)
  exact (full_support odd un uv uw uz vw vz wz refl).imp_right Or.inr

private theorem eq_of_inverse {l : ℕ} {a b : (ZMod l)ˣ} (eq : (a⁻¹: (ZMod l)ˣ).val=(b⁻¹: (ZMod l)ˣ).val) : a=b :=
  inv_inj.mp (Units.ext eq)

private theorem neg_of_inverse {l : ℕ} {a b : (ZMod l)ˣ} (eq : (a⁻¹: (ZMod l)ˣ).val = -(b⁻¹: (ZMod l)ˣ).val) : a = -b :=
  eq_of_inverse (by simpa only [inv_neg,Units.val_neg] using eq)

/-- Complete list of possible collisions for unit pairs at every odd modulus
greater than one, with no product observation needed. -/
theorem classify {l : ℕ} [NeZero l] (hl : 1<l) (odd : Odd l) (a b c e : (ZMod l)ˣ)
    (same : ∀j,column a j+column b j=column c j+column e j) :
    Equivalent a b c e ∨ (a=b ∧ c=e) ∨ (a = -b ∧ c = -e) := by
  letI : Fact (1<l) := ⟨hl⟩
  let u:=(a⁻¹: (ZMod l)ˣ).val
  let v:=(b⁻¹: (ZMod l)ˣ).val
  let w:=(c⁻¹: (ZMod l)ˣ).val
  let z:=(e⁻¹: (ZMod l)ˣ).val
  let s:=u+v+w+z
  have equ (j x : ZMod l) : (j=s-x) ↔ (s-j=x) := by
    constructor <;> intro eq <;> linear_combination -eq
  have reflected (j : ZMod l) : atom u j+atom v j+atom w j+atom z j=
      atom u (s-j)+atom v (s-j)+atom w (s-j)+atom z (s-j) := by
    have h:=reflection odd a b c e same j
    change atom u j+atom v j+atom w j+atom z j=atom (s-u) j+atom (s-v) j+atom (s-w) j+atom (s-z) j at h
    simpa only [atom,equ] using h
  have list:=core odd (show u≠0 from (a⁻¹).ne_zero) (show v≠0 from (b⁻¹).ne_zero) (show w≠0 from (c⁻¹).ne_zero) reflected
  rcases list with (⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩) | ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inl (Or.inl ⟨eq_of_inverse x,eq_of_inverse y⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨eq_of_inverse x,eq_of_inverse y⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨neg_of_inverse x,neg_of_inverse y⟩)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨neg_of_inverse x,neg_of_inverse y⟩)))
  · exact Or.inr (Or.inl ⟨eq_of_inverse x,eq_of_inverse y⟩)
  · exact Or.inr (Or.inr ⟨neg_of_inverse x,neg_of_inverse y⟩)

end PrimeFactors.OddPrefixShiftKernel
