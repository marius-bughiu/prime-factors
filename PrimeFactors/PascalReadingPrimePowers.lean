import PrimeFactors.PascalReadingValueSet
import PrimeFactors.WeightedPrimeBins

/-! Prime-power images of the doubled Pascal reading on unit input classes. -/
namespace PrimeFactors.PascalReadingPrimePowers
open Finset PascalReadingCurve
variable {l : ℕ} [pr : Fact l.Prime]

private noncomputable def poly {R : Type*} [CommRing R] (K A B D x : R) := K*x^3+A*x^2+B*x+D
private noncomputable def slope {R : Type*} [CommRing R] (K A B x : R) := 3*K*x^2+2*A*x+B

/-- An elementary finite Hensel lift, allowing a nonmonic cubic. -/
private theorem lift {K A B D x : ℤ} (root : (l:ℤ)∣poly K A B D x)
    (simple : slope (K:ZMod l) A B x≠0) (k : ℕ) :
    ∃y : ℤ, (y:ZMod l)=x ∧ (l:ℤ)^(k+1)∣poly K A B D y := by
  induction k with
  | zero => exact ⟨x,rfl,by simpa using root⟩
  | succ k ih =>
    obtain ⟨y,hy,u,hu⟩ := ih
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective (-(u:ZMod l)/slope (K:ZMod l) A B y)
    have digit : (l:ℤ)∣u+t*slope K A B y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
      simp only [slope,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ht simple ⊢
      rw [ht,div_mul_cancel₀ _ (hy ▸ simple),add_neg_cancel]
    obtain ⟨v,hv⟩ := digit
    let m := (l:ℤ)^(k+1)
    refine ⟨y+m*t,?_,v+(l:ℤ)^k*t^2*(3*K*y+A+K*m*t),?_⟩
    · simp [m,hy]
    · dsimp [m,poly,slope] at *
      linear_combination hu + (l:ℤ)^(k+1)*hv

private theorem eqn_read {F : Type*} [Field F] {a c x : F} (unit : x≠0) :
    poly 1 (-3) (2-c) (-a) x=0 ↔ reading a x=c := by
  unfold poly reading
  field_simp [unit]
  constructor <;> intro h <;> linear_combination h

/-- The only possible field fiber with no simple root is the triple root at x=1. -/
private theorem simple_input {F : Type*} [Field F] {a c x : F} (au : a≠0) (three : (3:F)≠0)
    (hx : x≠0) (hit : poly 1 (-3) (2-c) (-a) x=0) (regular : a≠1 ∨ c≠-1) :
    ∃y : F,y≠0 ∧ poly 1 (-3) (2-c) (-a) y=0 ∧ slope 1 (-3) (2-c) y≠0 := by
  by_cases fine : slope 1 (-3) (2-c) x≠0
  · exact ⟨x,hx,hit,fine⟩
  push_neg at fine
  dsimp only [slope,poly] at fine hit ⊢
  let y := 3-2*x
  have prod : a=x^2*y := by dsimp [y]; linear_combination x*fine-hit
  have ny : y≠0 := fun h => au (by simpa [h] using prod)
  have nx : x≠1 := by
    rintro rfl
    simp [y] at prod
    rcases regular with ne|ne
    · exact ne (by linear_combination prod)
    · exact ne (by linear_combination -fine)
  have sep : y-x≠0 := by
    intro z
    apply nx
    apply mul_left_cancel₀ three
    dsimp [y] at z
    linear_combination -z
  refine ⟨y,ny,?_,?_⟩
  · dsimp [y] at *
    linear_combination hit+3*(1-x)*fine
  · have eq : 3*1*y^2+2*(-3)*y+(2-c)=(y-x)^2 := by dsimp [y]; linear_combination fine
    rw [eq]; exact pow_ne_zero _ sep

/-- A label is realizable by a unit input at exponent k. The multiplied equation is
equivalent to division by the input at every positive precision. -/
def Occurs (l k : ℕ) (a c : ℤ) : Prop :=
  ∃ x : ℤ, (x:ZMod l)≠0 ∧ (l:ℤ)^k ∣ poly 1 (-3) (2-c) (-a) x

theorem field_input {a c : ℤ} :
    Occurs l 1 a c ↔ ∃ x : ZMod l, x≠0 ∧ reading (a:ZMod l) x=c := by
  constructor
  · rintro ⟨x,unit,h⟩
    rw [pow_one] at h
    refine ⟨x,unit,(eqn_read unit).mp ?_⟩
    simpa [poly] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr h
  · rintro ⟨x,unit,h⟩
    obtain ⟨X,rfl⟩ := ZMod.intCast_surjective x
    refine ⟨X,unit,?_⟩
    rw [pow_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
    simpa [poly] using (eqn_read unit).mpr h

/-- A smooth field label retains every higher digit, allowing any lift of a as well. -/
theorem occurs_iff {a c : ℤ} (au : (a:ZMod l)≠0) (three : (3:ZMod l)≠0)
    (regular : (a:ZMod l)≠1 ∨ (c:ZMod l)≠-1) (k : ℕ) :
    Occurs l (k+1) a c ↔ ∃ x : ZMod l, x≠0 ∧ reading (a:ZMod l) x=c := by
  constructor
  · rintro ⟨x,unit,h⟩
    apply field_input.mp
    exact ⟨x,unit,(pow_dvd_pow (l:ℤ) (by omega : 1≤k+1)).trans h⟩
  · rintro ⟨x,unit,h⟩
    obtain ⟨y,ny,root,simple⟩ := simple_input au three unit ((eqn_read unit).mpr h) regular
    obtain ⟨Y,rfl⟩ := ZMod.intCast_surjective y
    have ry : (l:ℤ)∣poly 1 (-3) (2-c) (-a) Y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
      simpa [poly] using root
    obtain ⟨z,hz,dvd⟩ := lift ry (by simpa [slope] using simple) k
    exact ⟨z,hz ▸ ny,dvd⟩

noncomputable def labels (l k : ℕ) (a : ℤ) : Finset ℕ := by
  classical exact (range (l^k)).filter fun c => Occurs l k a c

/-- On every smooth parameter the exact image size scales by l for every extra digit. -/
theorem card_labels {a : ℤ} (au : (a:ZMod l)≠0) (three : (3:ZMod l)≠0)
    (regular : (a:ZMod l)≠1) (k : ℕ) :
    (labels l (k+1) a).card=l^k*(labels l 1 a).card := by
  classical
  have pos := (pr.out : l.Prime).pos
  have sub : labels l 1 a⊆range l := by simp [labels]
  have eq : labels l (k+1) a=(range (l^(k+1))).filter fun c => c%l∈labels l 1 a := by
    ext c
    simp only [labels,mem_filter,mem_range,pow_one,Nat.mod_lt _ pos,true_and,
      occurs_iff au three (Or.inl regular),field_input,Int.cast_natCast,ZMod.natCast_mod]
  have count := WeightedPrimeBins.prefix_exact pos (labels l 1 a) sub (l^(k+1))
  rw [eq]
  simpa [WeightedPrimeBins.residueCount,pow_succ,pos.ne'] using count

/-- In the exceptional fiber the only residue of the input is one. -/
private theorem cusp_input {a c x : ℤ} (ha : (a:ZMod l)=1) (hc : (c:ZMod l)= -1)
    (k : ℕ) (h : (l:ℤ)^(k+1)∣poly 1 (-3) (2-c) (-a) x) :
    ∃y : ℤ,x=1+(l:ℤ)*y := by
  have div := (dvd_pow_self (l:ℤ) (by omega : k+1≠0)).trans h
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr div
  simp only [poly,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_pow,
    Int.cast_ofNat,hc,ha] at zero
  have cub : ((x:ZMod l)-1)^3=0 := by linear_combination zero
  have modOne := sub_eq_zero.mp (pow_eq_zero cub)
  have diff : (l:ℤ)∣x-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp (by simp [modOne])
  obtain ⟨y,hy⟩ := diff
  exact ⟨y,by omega⟩

private theorem cusp_constraint {a c : ℤ} (ha : (a:ZMod l)=1) (hc : (c:ZMod l)= -1)
    {k : ℕ} (hit : Occurs l (k+2) a c) : (l:ℤ)^2∣c+a := by
  obtain ⟨x,unit,h⟩ := hit
  obtain ⟨y,rfl⟩ := cusp_input ha hc (k+1) h
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-1) l).mp (by simp [ha])
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c+a) l).mp (by simp [ha,hc])
  obtain ⟨z,hz⟩ := (pow_dvd_pow (l:ℤ) (by omega : 2≤k+2)).trans h
  refine ⟨(l:ℤ)*y^3+y*t-b*y-z,?_⟩
  dsimp only [poly] at hz
  linear_combination -hz+(l:ℤ)*y*ht-(l:ℤ)*y*hb

/-- At valuation exactly one the necessary two-digit condition is sufficient at all
higher precisions. Here t is the unit (a-1)/l. -/
theorem valuation_one {a c t : ℤ} (form : a=1+(l:ℤ)*t) (unit : (t:ZMod l)≠0)
    (hc : (c:ZMod l)= -1) (k : ℕ) :
    Occurs l (k+2) a c ↔ (l:ℤ)^2∣c+a := by
  have ha : (a:ZMod l)=1 := by simp [form]
  refine ⟨cusp_constraint ha hc,?_⟩
  rintro ⟨b,hb⟩
  obtain ⟨Y,hY⟩ := ZMod.intCast_surjective ((b:ZMod l)/(t:ZMod l))
  have base : (l:ℤ)∣poly (l:ℤ) 0 (t-l*b) (-b) Y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
    simp [poly,hY,mul_div_cancel₀ _ unit]
  have simple : slope (l:ZMod l) 0 ((t-(l:ℤ)*b:ℤ):ZMod l) Y≠0 := by simpa [slope] using unit
  obtain ⟨y,_,hit⟩ := lift base (by simpa using simple) k
  refine ⟨1+(l:ℤ)*y,by simp,?_⟩
  obtain ⟨z,hz⟩ := (pow_dvd_pow (l:ℤ) (by omega : k≤k+1)).trans hit
  refine ⟨z,?_⟩
  dsimp only [poly] at hz ⊢
  linear_combination (l:ℤ)^2*hz-(1+(l:ℤ)*y)*hb+(l:ℤ)*y*form

/-- If the parameter equals one through two prime digits, every exceptional
reading agrees with -a through three digits. -/
theorem three_digits {a c t : ℤ} (form : a=1+(l:ℤ)^2*t) (hc : (c:ZMod l)= -1)
    {k : ℕ} (hit : Occurs l (k+3) a c) : (l:ℤ)^3∣c+a := by
  have ha : (a:ZMod l)=1 := by simp [form]
  obtain ⟨b,hb⟩ := cusp_constraint ha hc (k:=k+1) hit
  obtain ⟨x,_,h⟩ := hit
  obtain ⟨y,rfl⟩ := cusp_input ha hc (k+2) h
  obtain ⟨z,hz⟩ := (pow_dvd_pow (l:ℤ) (by omega : 3≤k+3)).trans h
  refine ⟨y^3+y*t-b*y-z,?_⟩
  dsimp only [poly] at hz
  linear_combination -hz+(l:ℤ)*y*form-(l:ℤ)*y*hb

/-- After removing the three forced digits the remaining condition is exactly a
depressed cubic, with unrestricted y. This stays valid when all higher derivatives
at the original triple fiber vanish modulo the prime. -/
theorem reduce_three {a c t b : ℤ} (form : a=1+(l:ℤ)^2*t) (label : c+a=(l:ℤ)^3*b)
    (k : ℕ) :
    Occurs l (k+3) a c ↔ ∃y : ℤ,(l:ℤ)^k∣y^3+(t-l*b)*y-b := by
  have ha : (a:ZMod l)=1 := by simp [form]
  have hc : (c:ZMod l)= -1 := by
    have e := congrArg (fun i : ℤ => (i:ZMod l)) label
    simp [ha] at e
    linear_combination e
  have eq (y : ℤ) : poly 1 (-3) (2-c) (-a) (1+(l:ℤ)*y)=
      (l:ℤ)^3*poly 1 0 (t-l*b) (-b) y := by
    dsimp only [poly]
    linear_combination -(1+(l:ℤ)*y)*label+(l:ℤ)*y*form
  constructor
  · rintro ⟨x,_,hit⟩
    obtain ⟨y,rfl⟩ := cusp_input ha hc (k+2) hit
    rw [eq,show (l:ℤ)^(k+3)=(l:ℤ)^3*(l:ℤ)^k by ring] at hit
    refine ⟨y,?_⟩
    simpa [poly,sub_eq_add_neg] using (mul_dvd_mul_iff_left (pow_ne_zero _
      (by exact_mod_cast pr.out.ne_zero : (l:ℤ)≠0))).mp hit
  · rintro ⟨y,hit⟩
    refine ⟨1+(l:ℤ)*y,by simp,?_⟩
    rw [eq,show (l:ℤ)^(k+3)=(l:ℤ)^3*(l:ℤ)^k by ring]
    exact mul_dvd_mul_left _ (by simpa [poly,sub_eq_add_neg] using hit)

private theorem simple_depressed {F : Type*} [Field F] {t b x : F} (three : (3:F)≠0)
    (root : x^3+t*x=b) (regular : t≠0 ∨ b≠0) :
    ∃y : F,y^3+t*y=b ∧ 3*y^2+t≠0 := by
  by_cases simple : 3*x^2+t≠0
  · exact ⟨x,root,simple⟩
  push_neg at simple
  have nx : x≠0 := by
    rintro rfl
    simp at simple root
    exact regular.elim (fun h => h simple) (fun h => h root.symm)
  refine ⟨-2*x,by linear_combination root-3*x*simple,?_⟩
  have eq : 3*(-2*x)^2+t=(3*x)^2 := by linear_combination simple
  rw [eq]; exact pow_ne_zero _ (mul_ne_zero three nx)

/-- At exact valuation two the next residue of the reading is the only further
restriction at any higher precision. If t=0 modulo l the same holds for unit b. -/
theorem fourth_digit {a c t b : ℤ} (form : a=1+(l:ℤ)^2*t) (label : c+a=(l:ℤ)^3*b)
    (three : (3:ZMod l)≠0) (regular : (t:ZMod l)≠0 ∨ (b:ZMod l)≠0) (k : ℕ) :
    Occurs l (k+4) a c ↔ ∃y : ZMod l,y^3+(t:ZMod l)*y=b := by
  rw [show k+4=k+1+3 by omega,reduce_three form label]
  constructor
  · rintro ⟨y,h⟩
    have d := (dvd_pow_self (l:ℤ) (by omega : k+1≠0)).trans h
    have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr d
    push_cast at eq
    simp at eq
    exact ⟨y,by linear_combination eq⟩
  · rintro ⟨x,h⟩
    obtain ⟨y,eq,ns⟩ := simple_depressed three h regular
    obtain ⟨Y,rfl⟩ := ZMod.intCast_surjective y
    have base : (l:ℤ)∣poly 1 0 (t-l*b) (-b) Y := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp
      simp [poly]
      linear_combination eq
    obtain ⟨z,_,dvd⟩ := lift base (by simpa [slope] using ns) k
    exact ⟨z,by simpa [poly,sub_eq_add_neg] using dvd⟩

/-- If the reduced cubic is singular again, inputs have zero first digit. When its
coefficients carry the corresponding two and three factors of l, divide out exactly
three digits of the equation. This can be iterated at any finite precision. -/
theorem cubic_descent (t b : ℤ) (k : ℕ) :
    (∃x : ℤ,(l:ℤ)^(k+3)∣x^3+(l:ℤ)^2*t*x-(l:ℤ)^3*b) ↔
      ∃y : ℤ,(l:ℤ)^k∣y^3+t*y-b := by
  have eq (y : ℤ) : ((l:ℤ)*y)^3+(l:ℤ)^2*t*((l:ℤ)*y)-(l:ℤ)^3*b =
      (l:ℤ)^3*(y^3+t*y-b) := by ring
  have exp : (l:ℤ)^(k+3)=(l:ℤ)^3*(l:ℤ)^k := by ring
  constructor
  · rintro ⟨x,h⟩
    have d := (dvd_pow_self (l:ℤ) (by omega : k+3≠0)).trans h
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr d
    have x0 : (x:ZMod l)=0 := by apply pow_eq_zero (n:=3); simpa using zero
    obtain ⟨y,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mp x0
    rw [eq,exp] at h
    exact ⟨y,(mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast pr.out.ne_zero : (l:ℤ)≠0))).mp h⟩
  · rintro ⟨y,h⟩
    exact ⟨(l:ℤ)*y,by rw [eq,exp]; exact mul_dvd_mul_left _ h⟩

end PrimeFactors.PascalReadingPrimePowers
