import PrimeFactors.OddPrefixSineWave
import PrimeFactors.OddGridHarmonics

/-! # A bounded odd cubic approximant and its short additive frequencies -/

namespace PrimeFactors.OddGridCubicSmooth
open Finset OddGridHarmonics OddPrefixSineWave

/-- Iterate the sign-preserving cubic (3x−x³)/2. -/
noncomputable def smooth : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => let y:=smooth n x; (3*y-y^3)/2

theorem bounds (n : ℕ) {x : ℝ} (hx : |x|≤1) :
    |smooth n x|≤1 ∧ 1-(smooth n x)^2 ≤ (1-x^2)^(2^n) := by
  induction n with
  | zero => simp [smooth,hx]
  | succ n ih =>
    let y:=smooth n x
    have yl : |y|≤1 := ih.1
    have sq : y^2≤1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) yl 2
    have err : 1-((3*y-y^3)/2)^2=(1-y^2)^2*(1-y^2/4) := by ring
    change |(3*y-y^3)/2|≤1 ∧ _
    constructor
    · have h : 0≤1-((3*y-y^3)/2)^2 := by rw [err]; exact mul_nonneg (sq_nonneg _) (by linarith)
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ((3*y-y^3)/2+1)],by nlinarith [sq_nonneg ((3*y-y^3)/2-1)]⟩
    · change 1-((3*y-y^3)/2)^2≤_
      rw [err,pow_succ (2:ℕ),pow_mul]
      exact (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg y])).trans
        (pow_le_pow_left₀ (by linarith : 0≤1-y^2) ih.2 2)

theorem signs (n : ℕ) {x : ℝ} (hx : |x|≤1) :
    (smooth n x<0 ↔ x<0) ∧ (0<smooth n x ↔ 0<x) := by
  induction n with
  | zero => simp [smooth]
  | succ n ih =>
    let y:=smooth n x
    have yl : |y|≤1 := (bounds n hx).1
    have sq : y^2≤1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) yl 2
    have fac : 0 < (3-y^2)/2 := by linarith
    change (((3*y-y^3)/2<0) ↔ _) ∧ ((0<(3*y-y^3)/2) ↔ _)
    rw [show (3*y-y^3)/2=y*((3-y^2)/2) by ring]
    have n : y*((3-y^2)/2)<0 ↔ y<0 := by
      constructor
      · intro h
        by_contra! hn
        exact (not_lt_of_ge (mul_nonneg hn fac.le)) h
      · exact fun h=>mul_neg_of_neg_of_pos h fac
    have p : 0<y*((3-y^2)/2) ↔ 0<y := by
      constructor
      · intro h
        by_contra! hn
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn fac.le)) h
      · exact fun h=>mul_pos h fac
    exact ⟨n.trans ih.1,p.trans ih.2⟩

private noncomputable def harmonic {l : ℕ} [NeZero l] (i : ℤ) (x : ZMod l) : ℂ :=
  ZMod.stdAddChar ((i:ZMod l)*x)

private theorem add_freq {l : ℕ} [NeZero l] (i j : ℤ) :
    (harmonic i : ZMod l→ℂ)*harmonic j = harmonic (i+j) := by
  funext x
  simp [harmonic,add_mul,AddChar.map_add_eq_mul]

/-- Linear combinations of permissible frequencies, represented by the proof
of membership. This avoids evaluating any expanded cubic polynomial. -/
private inductive Band {l : ℕ} [NeZero l] (P : ℤ→Prop) : (ZMod l → ℂ) → Prop
  | atom (i : ℤ) (mem : P i) : Band P (harmonic i)
  | add {f g} (left : Band P f) (right : Band P g) : Band P (f+g)
  | scale (z : ℂ) {f} (hf : Band P f) : Band P (z • f)

private theorem mono {l : ℕ} [NeZero l] {P Q : ℤ→Prop} {f : ZMod l→ℂ}
    (pq : ∀i, P i → Q i) (h : Band P f) : Band Q f := by
  induction h with
  | atom i hi => exact .atom i (pq i hi)
  | add _ _ h g => exact .add h g
  | scale z _ h => exact .scale z h

private theorem product {l : ℕ} [NeZero l] {P Q R : ℤ→Prop} {f g : ZMod l→ℂ}
    (join : ∀i j, P i → Q j → R (i+j)) (hf : Band P f) (hg : Band Q g) : Band R (f*g) := by
  induction hf with
  | atom i hi =>
    induction hg with
    | atom j hj => rw [add_freq]; exact .atom _ (join i j hi hj)
    | add _ _ ha hb => rw [mul_add]; exact .add ha hb
    | scale z _ h => rw [mul_smul_comm]; exact .scale z h
  | add _ _ ha hb => rw [add_mul]; exact .add ha hb
  | scale z _ h => rw [smul_mul_assoc]; exact .scale z h

private theorem smooth_band {l : ℕ} [NeZero l] (n : ℕ) :
    Band (fun i=>i∈harmonics (3^n)) (fun x : ZMod l=>(smooth n (sine x):ℂ)) := by
  induction n with
  | zero =>
    let z:ℂ:=(2*Complex.I)⁻¹
    have decomp : (fun x : ZMod l => (smooth 0 (sine x):ℂ)) =
        z • harmonic 1+(-z) • harmonic (-1) := by
      funext x
      simp only [smooth,Pi.add_apply,Pi.smul_apply,smul_eq_mul,harmonic,Int.cast_one,
        Int.cast_neg,one_mul,neg_mul]
      rw [show z*ZMod.stdAddChar x+ -(z*ZMod.stdAddChar (-x))=z*(ZMod.stdAddChar x-ZMod.stdAddChar (-x)) by ring,
        difference]
      dsimp [z]
      field_simp
    rw [decomp]
    exact .add (.scale z (.atom 1 (by decide))) (.scale (-z) (.atom (-1) (by decide)))
  | succ n ih =>
    let R:=3^n
    let P (k:ℤ):=k∈harmonics R
    let Q (k:ℤ):=∃ i j, P i ∧ P j ∧ k=i+j
    let T (k:ℤ):=k∈harmonics (3^(n+1))
    have low (i : ℤ) (h : P i) : T i := by
      obtain ⟨⟨il,iu⟩,io⟩:=mem_harmonics.mp h
      apply mem_harmonics.mpr
      refine ⟨?_,io⟩
      rw [pow_succ,Nat.cast_mul]
      change -((R:ℤ)*3) ≤ i ∧ i ≤ (R:ℤ)*3
      have rp : 0≤(R:ℤ) := by positivity
      omega
    have grow (i j : ℤ) (hh : Q i) (hj : P j) : T (i+j) := by
      obtain ⟨u,v,hu,hv,rfl⟩:=hh
      obtain ⟨⟨ul,uh⟩,⟨u',ue⟩⟩:=mem_harmonics.mp hu
      obtain ⟨⟨vl,vh⟩,⟨v',ve⟩⟩:=mem_harmonics.mp hv
      obtain ⟨⟨jl,jh⟩,⟨j',je⟩⟩:=mem_harmonics.mp hj
      apply mem_harmonics.mpr
      rw [pow_succ,Nat.cast_mul]
      change (-((R:ℤ)*3) ≤ u+v+j ∧ u+v+j ≤ (R:ℤ)*3) ∧ Odd _
      exact ⟨by omega,⟨u'+v'+j'+1,by omega⟩⟩
    let f (x:ZMod l) : ℂ:=smooth n (sine x)
    have h2 : Band Q (f*f) := product (fun i j hi hj=>⟨i,j,hi,hj,rfl⟩) ih ih
    have h3 : Band T (f*f*f) := product grow h2 ih
    have form : (fun x:ZMod l=>(smooth (n+1) (sine x):ℂ)) = (3/2:ℂ) • f + (-1/2:ℂ) • (f*f*f) := by
      funext x
      simp [smooth,f]
      ring
    rw [form]
    exact .add (.scale _ (mono low ih)) (.scale _ h3)

private theorem annihilator {l : ℕ} [NeZero l] {P : ℤ→Prop} {f : ZMod l→ℂ} (hf : Band P f)
    (a : ZMod l) (g : ZMod l→ℂ) (kill : ∀ i, P i → ∑t, harmonic i (t*a)*g t=0) :
    ∑t, f (t*a)*g t=0 := by
  induction hf with
  | atom i hi => exact kill i hi
  | add _ _ h g => simp only [Pi.add_apply,add_mul,sum_add_distrib,h,g,add_zero]
  | scale z _ h => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sum,h,mul_zero]

private theorem peel {l : ℕ} [NeZero l] {P : ℤ→Prop} {f : ZMod l→ℂ} (hf : Band P f)
    (a d : ZMod l) (g : ZMod l→ℂ)
    (kill : ∀i, P i → ∑t,ZMod.stdAddChar (t*(d+(i:ZMod l)*a))*g t=0) :
    ∑t,ZMod.stdAddChar (t*d)*(f (t*a)*g t)=0 := by
  calc
    _ = ∑t, f (t*a)*(ZMod.stdAddChar (t*d)*g t) := by
      apply sum_congr rfl
      intro t _
      ring
    _ = 0 := by
      apply annihilator hf
      intro i hi
      have h:=kill i hi
      simp only [mul_add,AddChar.map_add_eq_mul] at h
      convert h using 1
      apply sum_congr rfl
      intro t _
      simp only [harmonic,show (i:ZMod l)*(t*a)=t*((i:ZMod l)*a) by ring]
      ring

/-- All four smoothed waves have zero joint complete-grid sum when no
four short odd frequencies cancel. -/
theorem signed_sum {l : ℕ} [NeZero l] (n : ℕ) {a b c e : ZMod l}
    (free : NoRelation (3^n) a b c e) :
    ∑ t : ZMod l, smooth n (sine (t*a))*smooth n (sine (t*b))*
      smooth n (sine (t*c))*smooth n (sine (t*e)) = 0 := by
  apply Complex.ofReal_injective
  push_cast
  let f (z : ZMod l) : ℂ:=smooth n (sine z)
  have band : Band (fun i=>i∈harmonics (3^n)) f := smooth_band n
  have eq : ∑t : ZMod l, ZMod.stdAddChar (t*0)*(f (t*a)*(f (t*b)*(f (t*c)*(f (t*e)*1))))=0 := by
    apply peel band
    intro i hi
    apply peel band
    intro j hj
    apply peel band
    intro k hk
    apply peel band
    intro m hm
    simp only [zero_add,mul_one,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar l),
      if_neg (free i j k m hi hj hk hm),Nat.cast_zero]
  simpa only [f,mul_zero,AddChar.map_zero_eq_one,one_mul,mul_one,mul_assoc] using eq

end PrimeFactors.OddGridCubicSmooth
