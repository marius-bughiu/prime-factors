import PrimeFactors.SquareWavePhase

/-! Selecting one of two shifts for the product of two triangular correlations. -/
namespace PrimeFactors.SquareWavePhaseSelection

open SquareWaveShiftCorrelation

private theorem period {v : ℕ} (vp : 0<v) (r q : ℕ) :
    triangle v (r+v*(2*q))=triangle v r := by
  simp only [triangle,sign,Nat.add_mul_div_left _ _ vp,Nat.add_mul_mod_self_left,pow_add,pow_mul]
  norm_num

private theorem scale {h : ℕ} (hp : 0<h) (v t : ℕ) :
    triangle (h*v) (h*t)=triangle v t := by
  simp only [triangle,sign,Nat.mul_div_mul_left _ _ hp,Nat.mul_mod_mul_left,Nat.cast_mul]
  rw [show (2:ℚ)*(h*(t%v:ℕ))/(h*v)=2*(t%v:ℕ)/v by
    rw [show (2:ℚ)*(h*(t%v:ℕ))=h*(2*(t%v:ℕ)) by ring]
    exact mul_div_mul_left _ _ (by exact_mod_cast hp.ne')]

private theorem half {v t : ℕ} (lt : t<v) : triangle v t=1-2*(t:ℚ)/v := by
  simp [triangle,sign,Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt]

private theorem next_half {v t : ℕ} (vt : v≤t) (tv : t<2*v) :
    triangle v t=2*(t:ℚ)/v-3 := by
  have dv : t/v=1 := Nat.div_eq_of_lt_le (by simpa using vt) (by simpa using tv)
  have rem : t%v=t-v := by have := Nat.mod_add_div t v; rw [dv,mul_one] at this; omega
  have vn : (v:ℚ)≠0 := by exact_mod_cast (show v≠0 by omega)
  simp only [triangle,sign,dv,pow_one,rem,Nat.cast_sub vt]
  field_simp; ring

private theorem double {v : ℕ} (vp : 0<v) (t : ℕ) :
    triangle v (2*t)=2*|triangle v t|-1 := by
  let r:=t%v
  have rv : r<v := Nat.mod_lt _ vp
  have eq : 2*t=2*r+v*(2*(t/v)) := by linear_combination 2*(Nat.mod_add_div t v).symm
  have av : |triangle v t|=|1-2*(r:ℚ)/v| := by simp [triangle,sign,abs_mul,abs_neg_one_pow,r]
  rw [eq,period vp,av]
  have vq : (0:ℚ)<v := by exact_mod_cast vp
  by_cases small : 2*r<v
  · rw [half small,abs_of_nonneg]
    · push_cast; ring
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ vq).mpr
      rw [one_mul]; exact_mod_cast small.le
  · rw [next_half (by omega) (by omega),abs_of_nonpos]
    · push_cast; ring
    · apply sub_nonpos.mpr
      apply (le_div_iff₀ vq).mpr
      rw [one_mul]; exact_mod_cast (le_of_not_gt small)

/-- A nontrivial orbit of length at least three has a point in the first
central sixth. All other orbits have additive order one or two. -/
private theorem center_or_divides {a v : ℕ} (vp : 0<v) :
    v∣2*a ∨ ∃ j : ℕ, |triangle v (2*(a*j))|≤1/3 := by
  let g:=a.gcd v
  let m:=v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ vp
  have vm : g*m=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have mp : 0<m := Nat.div_pos (Nat.le_of_dvd vp (Nat.gcd_dvd_right ..)) gp
  obtain ⟨s,hs⟩ : g∣a := Nat.gcd_dvd_left ..
  by_cases large : 3≤m
  · right
    let z:=(m+2)/4
    have small : 3*z≤m := by dsimp [z]; omega
    have big : m≤6*z := by dsimp [z]; omega
    have gv : g<v := by rw [←vm]; nlinarith only [gp,large]
    obtain ⟨i,hi⟩ := Nat.exists_mul_emod_eq_gcd (n:=a) (k:=v) gv
    let r:=g*z
    have big' : v≤6*r := by rw [←vm]; exact (Nat.mul_le_mul_left g big).trans_eq (by dsimp [r]; ring)
    have small' : 3*r≤v := by rw [←vm]; exact (show 3*r=g*(3*z) by dsimp [r]; ring).trans_le (Nat.mul_le_mul_left g small)
    have hi' : a*i ≡ g [MOD v] := hi.trans (Nat.mod_eq_of_lt gv).symm
    have eq : a*(i*z)%v=r := by
      rw [←Nat.mul_assoc]
      have same : a*i*z%v=r%v := hi'.mul_right z
      have rv : r<v := by omega
      exact Eq.trans same (Nat.mod_eq_of_lt rv)
    refine ⟨i*z,?_⟩
    have decomp : 2*(a*(i*z))=2*r+v*(2*((a*(i*z))/v)) := by
      have h := Nat.mod_add_div (a*(i*z)) v; rw [eq] at h; linear_combination 2*h.symm
    rw [decomp,period vp,half (by omega),abs_le]
    have vq : (0:ℚ)<v := by exact_mod_cast vp
    have sb : (3:ℚ)*r≤v := by exact_mod_cast small'
    have bg : (v:ℚ)≤6*r := by exact_mod_cast big'
    push_cast
    have frac : 2*(2*(r:ℚ))/v≤4/3 := (div_le_iff₀ vq).mpr (by linarith)
    have frac' : 2/3≤2*(2*(r:ℚ))/v := (le_div_iff₀ vq).mpr (by linarith)
    constructor <;> linarith
  · left
    have options : m=1 ∨ m=2 := by omega
    rcases options with one|two
    · rw [one,Nat.mul_one] at vm; rw [←vm]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
    · refine ⟨s,?_⟩; rw [←vm,two]; conv_lhs => rw [hs]
      ring

private theorem choose_double {x y : ℚ} (center : |x|≤1/3) :
    x*y≤1/9 ∨ (2*|x|-1)*(2*|y|-1)≤1/9 := by
  by_cases small : x*y≤1/9
  · exact Or.inl small
  right
  have prod : 1/9 < |x| * |y| := by rw [←abs_mul]; exact (lt_of_not_ge small).trans_le (le_abs_self _)
  by_cases large : 1/2 ≤ |y|
  · have neg := mul_nonpos_of_nonpos_of_nonneg (by linarith : 2*|x|-1≤0) (by linarith : 0≤2*|y|-1)
    linarith
  have amount : 2/3 ≤ |x| + |y| := by
    by_contra! low
    have left := mul_self_lt_mul_self (add_nonneg (abs_nonneg x) (abs_nonneg y)) low
    nlinarith only [left,sq_nonneg (|x| - |y|),prod]
  have sub : 0≤(1-2*|x|)+(1-2*|y|) := by linarith
  have bound := mul_self_le_mul_self sub (show (1-2*|x|)+(1-2*|y|)≤2/3 by linarith)
  nlinarith only [bound,sq_nonneg ((1-2*|x|)-(1-2*|y|))]

private theorem picked {v a b j : ℕ} (vp : 0<v) (center : |triangle v (2*(a*j))|≤1/3) :
    ∃ i : ℕ, triangle v (2*(a*i))*triangle v (2*(b*i))≤1/9 := by
  rcases choose_double (y:=triangle v (2*(b*j))) center with one|two
  · exact ⟨j,one⟩
  · refine ⟨2*j,?_⟩
    rw [show 2*(a*(2*j))=2*(2*(a*j)) by ring, show 2*(b*(2*j))=2*(2*(b*j)) by ring,
      double vp (2*(a*j)), double vp (2*(b*j))]
    exact two

/-- Some common shift has product of triangular correlations at most one ninth.
If one coordinate has additive order below three, the other supplies the shift. -/
theorem select {h k u v : ℕ} (hp : 0<h) (kp : 0<k) (hk : h.Coprime k)
    (uv : u.Coprime v) (large : 3≤v) : ∃ j : ℕ,
    triangle (h*v) (2*h*k*u*j) * triangle (k*v) (2*h*k*u*j) ≤ 1/9 := by
  have vp : 0<v := by omega
  have short : ∃ j : ℕ, triangle v (2*((k*u)*j))*triangle v (2*((h*u)*j))≤1/9 := by
    rcases center_or_divides (a:=k*u) vp with dk|⟨j,first⟩
    · rcases center_or_divides (a:=h*u) vp with dh|⟨j,second⟩
      · rw [←mul_assoc] at dk dh
        have both := Nat.dvd_gcd (uv.symm.dvd_of_dvd_mul_right dh) (uv.symm.dvd_of_dvd_mul_right dk)
        rw [Nat.gcd_mul_left,hk.gcd_eq_one,mul_one] at both
        have := Nat.le_of_dvd (by decide : 0<2) both
        omega
      · obtain ⟨i,hi⟩ := picked (b:=k*u) vp second
        exact ⟨i,by rwa [mul_comm]⟩
    · exact picked vp first
  obtain ⟨j,bound⟩ := short
  refine ⟨j,?_⟩
  conv_lhs =>
    congr
    · rw [show 2*h*k*u*j=h*(2*(k*u*j)) by ring,scale hp]
    · rw [show 2*h*k*u*j=k*(2*(h*u*j)) by ring,scale kp]
  exact bound

/-- For frequencies one and two, a shift near half a period forces a
negative product even after allowing for the finite-grid rounding. -/
theorem one_two {u v : ℕ} (uv : u.Coprime v) (large : 8≤v) : ∃ j : ℕ,
    triangle v (4*u*j)*triangle (2*v) (4*u*j) ≤ -(3/8:ℚ) := by
  have vp : 0<v := by omega
  have vq : (0:ℚ)<v := by exact_mod_cast vp
  obtain ⟨i,hi⟩ := Nat.exists_mul_emod_eq_one_of_coprime uv (by omega)
  let r:=v/2
  let j:=i*r
  have ie : u*i ≡ 1 [MOD v] := hi.trans (Nat.mod_eq_of_lt (by omega : 1<v)).symm
  have eq : u*j%v=r := by
    change u*(i*r)%v=r; rw [←Nat.mul_assoc]
    have same : u*i*r%v=1*r%v := ie.mul_right r
    simpa [Nat.mod_eq_of_lt (show r<v by dsimp [r]; omega)] using same
  have dec : 2*(u*j)=2*r+v*(2*((u*j)/v)) := by
    have h := Nat.mod_add_div (u*j) v; rw [eq] at h; linear_combination 2*h.symm
  have half' : triangle v (2*r)=1-2*(2*r:ℕ)/v := by
    by_cases small : 2*r<v
    · exact half small
    · have e : 2*r=v := by dsimp [r] at *; omega
      rw [e,next_half (by omega) (by omega)]
      field_simp; ring
  have near : triangle v (2*(u*j)) ≤ -(3/4:ℚ) := by
    rw [dec,period vp,half']; push_cast
    have scaled : 7*v≤16*r := by dsimp [r]; omega
    have sq : (7:ℚ)*v≤16*r := by exact_mod_cast scaled
    have f : 7/4≤2*(2*(r:ℚ))/v := (le_div_iff₀ vq).mpr (by linarith)
    linarith
  refine ⟨j,?_⟩
  rw [show 4*u*j=2*(2*(u*j)) by ring,scale (by decide : 0<2),double vp (2*(u*j))]
  rw [abs_of_nonpos (by linarith)]
  nlinarith only [near,sq_nonneg (triangle v (2*(u*j))+3/4)]

end PrimeFactors.SquareWavePhaseSelection
