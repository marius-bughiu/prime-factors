import PrimeFactors.QuotientStripSupportPopulation

/-!
# Possible first multipliers when the factor coordinates are real

The input product, multiplier cap and positive integer weight pairs stay
fixed. The two balanced factor coordinates, their weighted sum and their
difference are allowed to be real, and congruence and gcd tests are absent.
-/

namespace PrimeFactors.QuotientStripRealFirst

open QuotientStripMultiplierSupport

/-- The exact upper bound for the squared difference of two weighted real coordinates. -/
noncomputable def gapLimit (N : ℝ) (r h : ℕ) : ℝ :=
  N*(16*(h:ℝ)*(r+1)+1)/(16*(h:ℝ)*(r+1)^2)

/-- Whether this pair of weights meets the continuous Lehman height restriction.
Positivity and the multiplier cap are specified separately. -/
def admitted (N : ℝ) (r : ℕ) (x y : ℝ) (u v : ℕ) : Prop :=
  ((u:ℝ)*x-(v:ℝ)*y)^2≤gapLimit N r (u*v)

/-- For real factors of the given product the squared gap predicate agrees
with the two original Lehman inequalities on the real weighted sum. -/
theorem admitted_iff_trace {N x y : ℝ} {r u v : ℕ} (xy : x*y=N) (hp : 0<u*v) :
    admitted N r x y u v ↔
      4*((u*v:ℕ):ℝ)*N≤((u:ℝ)*x+(v:ℝ)*y)^2 ∧
      (((u:ℝ)*x+(v:ℝ)*y)*(denominator r (u*v):ℝ))^2 ≤
        4*((u*v:ℕ):ℝ)*N*((denominator r (u*v):ℝ)+1)^2 := by
  let h : ℝ := ↑(u*v)
  let w : ℝ := (r:ℝ)+1
  let s := (u:ℝ)*x+(v:ℝ)*y
  let d := (u:ℝ)*x-(v:ℝ)*y
  have hp' : 0<h := by dsimp [h]; exact_mod_cast hp
  have wp : 0<w := by dsimp [w]; positivity
  have unit : 0<16*h*w^2 := by positivity
  have den : (denominator r (u*v):ℝ)=8*h*w := by unfold denominator h w; push_cast; ring
  have sq : s^2=d^2+4*h*N := by dsimp [s,d,h]; push_cast; rw [←xy]; ring
  change d^2≤N*(16*h*w+1)/(16*h*w^2) ↔ 4*h*N≤s^2 ∧ (s*_ )^2≤4*h*N*(_+1)^2
  rw [den,le_div_iff₀ unit,mul_pow,sq]
  constructor
  · intro cap
    refine ⟨by nlinarith only [sq_nonneg d],?_⟩
    nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤4*h by positivity)]
  · rintro ⟨_,upper⟩
    apply le_of_mul_le_mul_left (a:=4*h) _ (by positivity)
    nlinarith only [upper]

/-- For every positive earlier multiplier its gap allowance is strictly
smaller than N/r. -/
theorem gap_lt_div {N : ℝ} {r h : ℕ} (np : 0<N) (rp : 0<r) (hp : 0<h) :
    gapLimit N r h<N/r := by
  have rpos : (0:ℝ)<r := by exact_mod_cast rp
  have hpos : (0:ℝ)<h := by exact_mod_cast hp
  have hone : (1:ℝ)≤h := by exact_mod_cast hp
  unfold gapLimit
  apply (div_lt_div_iff₀ (by positivity) rpos).mpr
  have weight := mul_le_mul_of_nonneg_right hone (show (0:ℝ)≤r+1 by positivity)
  have core : (16*(h:ℝ)*(r+1)+1)*r<16*h*(r+1)^2 := by nlinarith only [weight,rpos]
  nlinarith only [mul_lt_mul_of_pos_left core np]

/-- An earlier pair cannot have determinant zero against a reduced pair:
that would force it to be a positive multiple of the target in both coordinates. -/
theorem earlier_cross {a b u v : ℕ} (co : a.Coprime b) (up : 0<u) (vp : 0<v)
    (small : u*v<a*b) : (1:ℝ)≤|(u:ℝ)*b-(v:ℝ)*a| := by
  have diff : u*b≠v*a := by
    intro eqn
    have au := co.dvd_of_dvd_mul_right (show a∣u*b by rw [eqn]; exact dvd_mul_left a v)
    have bv := co.symm.dvd_of_dvd_mul_right (show b∣v*a by rw [←eqn]; exact dvd_mul_left b u)
    exact (not_le_of_gt small) (Nat.mul_le_mul (Nat.le_of_dvd up au) (Nat.le_of_dvd vp bv))
  rcases lt_or_gt_of_ne diff with lt|gt
  · have high : (u:ℝ)*b+1≤(v:ℝ)*a := by exact_mod_cast (show u*b+1≤v*a from lt)
    rw [abs_of_nonpos (by linarith only [high])]
    linarith only [high]
  · have low : (v:ℝ)*a+1≤(u:ℝ)*b := by exact_mod_cast (show v*a+1≤u*b from gt)
    rw [abs_of_nonneg (by linarith only [low])]
    linarith only [low]

/-- At a fixed N, each balanced reduced pair is earliest at its own
rational center in the real relaxation. Every smaller positive product has
gap at least sqrt(N/(ab)), above its entire allowed window. -/
theorem centered {N : ℝ} {r a b : ℕ} (np : 0<N) (kp : 0<a*b) (kr : a*b≤r)
    (ba : b≤a) (balanced : a≤2*b) (co : a.Coprime b) :
    let c := Real.sqrt (N/((a*b:ℕ):ℝ))
    let x := (b:ℝ)*c
    let y := (a:ℝ)*c
    0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧ Real.sqrt (N/2)≤x ∧ x≤Real.sqrt N ∧
      y/x=(a:ℝ)/b ∧ (a:ℝ)*x=(b:ℝ)*y ∧ admitted N r x y a b ∧
      ∀ u v : ℕ, 0<u → 0<v → u*v<a*b →
        c≤|(u:ℝ)*x-(v:ℝ)*y| ∧ ¬admitted N r x y u v := by
  let k := a*b
  let c := Real.sqrt (N/(k:ℝ))
  let x := (b:ℝ)*c
  let y := (a:ℝ)*c
  have hp : (0:ℝ)<k := by exact_mod_cast kp
  have cp : 0<c := Real.sqrt_pos.mpr (div_pos np hp)
  have bp := Nat.pos_of_mul_pos_left kp
  have bp' : (0:ℝ)<b := by exact_mod_cast bp
  have xp : 0<x := mul_pos bp' cp
  have sq : c^2=N/k := Real.sq_sqrt (div_nonneg np.le hp.le)
  have product : x*y=N := calc
    x*y=(k:ℝ)*c^2 := by dsimp [x,y,k]; push_cast; ring
    _=N := by rw [sq]; exact mul_div_cancel₀ _ hp.ne'
  have order : x≤y := mul_le_mul_of_nonneg_right (by exact_mod_cast ba) cp.le
  have upper : y≤2*x := calc
    y≤(2*(b:ℝ))*c := mul_le_mul_of_nonneg_right (by exact_mod_cast balanced) cp.le
    _=2*x := by dsimp [x]; ring
  have half : Real.sqrt (N/2)≤x := (Real.sqrt_le_iff).mpr ⟨xp.le,
    by nlinarith only [mul_le_mul_of_nonneg_left upper xp.le,product]⟩
  have root : x≤Real.sqrt N := Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_left order xp.le,product])
  have weighted : (a:ℝ)*x=(b:ℝ)*y := by dsimp [x,y]; ring
  have exactRatio : y/x=(a:ℝ)/b := (div_eq_div_iff xp.ne' bp'.ne').mpr (by linarith only [weighted])
  have own : admitted N r x y a b := by
    unfold admitted gapLimit
    rw [weighted,sub_self,zero_pow (by decide : 2≠0)]
    positivity
  refine ⟨xp,order,upper,product,half,root,exactRatio,weighted,own,?_⟩
  intro u v up vp earlier
  have det := earlier_cross co up vp earlier
  have dist : |(u:ℝ)*x-(v:ℝ)*y|=|(u:ℝ)*b-(v:ℝ)*a| * c := by
    rw [←abs_of_nonneg cp.le,←abs_mul]
    congr 1
    dsimp [x,y]
    ring
  have away : c≤|(u:ℝ)*x-(v:ℝ)*y| := by
    rw [dist]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right det cp.le
  have small := gap_lt_div np (kp.trans_le kr) (Nat.mul_pos up vp)
  have sep : N/(r:ℝ)≤c^2 := by
    rw [sq]
    exact div_le_div_of_nonneg_left np.le hp (by exact_mod_cast kr)
  have total := (small.trans_le sep).trans_le (pow_le_pow_left₀ cp.le away 2)
  exact ⟨away,by simpa only [sq_abs,admitted] using (not_le_of_gt total)⟩

/-- The full basic primitive support survives, pointwise in the publicly
fixed N and r. Each multiplier has its own possible real factor ratio. -/
theorem support_realized {N : ℝ} {r k : ℕ} (np : 0<N) (member : k∈primitiveSupport r) :
    ∃ a b : ℕ, ∃ x y : ℝ, a*b=k ∧ a.Coprime b ∧ 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧
      Real.sqrt (N/2)≤x ∧ x≤Real.sqrt N ∧ y/x=(a:ℝ)/b ∧
      (a:ℝ)*x=(b:ℝ)*y ∧ admitted N r x y a b ∧
      ∀ u v : ℕ, 0<u → 0<v → u*v<k → ¬admitted N r x y u v := by
  obtain ⟨hp,cap,a,b,wt,ba,bal,co⟩ := mem_primitiveSupport.mp member
  subst k
  obtain ⟨xp,order,upper,prod,half,root,ratio,zero,own,skip⟩ := centered np hp cap ba bal co
  let c := Real.sqrt (N/((a*b:ℕ):ℝ))
  exact ⟨a,b,(b:ℝ)*c,(a:ℝ)*c,rfl,co,xp,order,upper,prod,half,root,ratio,zero,own,
    fun u v up vp lt => (skip u v up vp lt).2⟩

/-- Multipliers that can be earliest for this fixed product in the real
relaxation. The real coordinates may depend on the multiplier. -/
noncomputable def possibleFirst (N : ℝ) (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 r).filter fun k => ∃ x y : ℝ, 0<x ∧ x≤y ∧ y≤2*x ∧ x*y=N ∧
    (∃ a b : ℕ, a*b=k ∧ a.Coprime b ∧ admitted N r x y a b) ∧
    ∀ u v : ℕ, 0<u → 0<v → u*v<k → ¬admitted N r x y u v

theorem primitive_subset {N : ℝ} (np : 0<N) (r : ℕ) :
    primitiveSupport r ⊆ possibleFirst N r := by
  classical
  intro k member
  obtain ⟨hp,cap,_⟩ := mem_primitiveSupport.mp member
  obtain ⟨a,b,x,y,wt,co,xp,ord,upper,prod,_,_,_,_,own,early⟩ := support_realized np member
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,cap⟩,
    x,y,xp,ord,upper,prod,⟨a,b,wt,co,own⟩,early⟩

/-- With N fixed, more than 2^668 distinct multipliers are individually
compatible with being first in the real relaxation. This applies to every
2,048-bit product and its floor cube root. Each multiplier may require a
different balanced real pair multiplying to the same N. -/
theorem full_population {N r : ℕ} (lo : 2^2047≤N) (cubeTop : N<(r+1)^3) :
    2^668<(possibleFirst (N:ℝ) r).card := by
  have np : 0<N := (pow_pos (by decide : 0<2) 2047).trans_le lo
  exact (QuotientStripSupportPopulation.primitive_population
    (QuotientStripSupportPopulation.cube_cap lo cubeTop)).trans_le
      (Finset.card_le_card (primitive_subset (by exact_mod_cast np) r))

end PrimeFactors.QuotientStripRealFirst
