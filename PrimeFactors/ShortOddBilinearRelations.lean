import PrimeFactors.BilinearRelationIntersection
import Mathlib.Data.ZMod.Basic

/-! # Integral coefficient heights and prime-field counts for two short relations -/

namespace PrimeFactors.ShortOddBilinearRelations

open Finset BilinearRelationIntersection

def Short (R : ℕ) (f : Form ℤ) := ∀i, |f i|≤R

def OddEntries (f : Form ℤ) := ∀i, Odd (f i)

noncomputable def reduce (p : ℕ) (f : Form ℤ) : Form (ZMod p) := fun i=>(f i : ZMod p)

/-- A bounded ratio permits a signed numerator and requires a unit
denominator in the residue field. -/
def ShortRatio (p R : ℕ) [Fact p.Prime] (x : ZMod p) :=
  ∃ a b : ℤ, |a|≤R ∧ |b|≤R ∧ (b:ZMod p)≠0 ∧ x=(a:ZMod p)/(b:ZMod p)

private theorem product_bound {R : ℕ} {a b : ℤ} (ha : |a|≤R) (hb : |b|≤R) : |a*b|≤(R:ℤ)^2 := by
  rw [abs_mul,pow_two]; exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

private theorem minor_bound {R : ℕ} {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (i j k l : Fin 4) : |f i*g j-g k*f l|≤2*(R:ℤ)^2 :=
  (abs_sub ..).trans (by linarith only [product_bound (fs i) (gs j),product_bound (gs k) (fs l)])

/-- The three ascending coordinate-polynomial coefficients have integral
heights at most 2R², 4R², 2R². -/
theorem heights {R : ℕ} {f g : Form ℤ} (fs : Short R f) (gs : Short R g) :
    |constant f g|≤2*(R:ℤ)^2 ∧ |linear f g|≤4*(R:ℤ)^2 ∧ |leading f g|≤2*(R:ℤ)^2 := by
  refine ⟨minor_bound fs gs 0 3 0 3,?_,minor_bound fs gs 2 1 2 1⟩
  rw [linear,show f 0*g 1+f 2*g 3-g 0*f 1-g 2*f 3=
    (f 0*g 1-g 0*f 1)+(f 2*g 3-g 2*f 3) by ring]
  exact (abs_add_le ..).trans (by linarith only [minor_bound fs gs 0 1 0 1,minor_bound fs gs 2 3 2 3])

theorem short_transpose {R : ℕ} {f : Form ℤ} (fs : Short R f) : Short R (transpose f) := by
  intro i; fin_cases i
  · exact fs 0
  · exact fs 1
  · exact fs 3
  · exact fs 2

private theorem cast_ne {p : ℕ} {a : ℤ} (nz : a≠0) (size : |a|<p) : (a:ZMod p)≠0 := by
  intro zero
  have dv:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp zero
  apply nz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv
  rw [Int.natAbs_natCast]; exact_mod_cast (show (a.natAbs:ℤ)<p by simpa only [Int.natCast_natAbs] using size)

/-- A nonzero integer minor survives reduction modulo every modulus larger
than twice the squared coefficient radius. -/
theorem reduction_independent {p R : ℕ} {f g : Form ℤ} (ind : Independent f g)
    (fs : Short R f) (gs : Short R g) (room : 2*R^2<p) : Independent (reduce p f) (reduce p g) := by
  obtain ⟨i,j,nonzero⟩:=ind
  have height:=minor_bound fs gs i j i j
  rw [mul_comm (g i) (f j)] at height
  have lim : (2:ℤ)*(R:ℤ)^2<p:=by exact_mod_cast room
  have ne:=cast_ne (sub_ne_zero.mpr nonzero) (height.trans_lt lim)
  refine ⟨i,j,?_⟩
  simpa only [reduce,Int.cast_sub,Int.cast_mul,sub_ne_zero] using ne

/-- The non-ruling count needs independence and survival of the mixed
coefficient in the field. The short-ratio set is determined by the radius. -/
theorem isolated_at_field_rank {p R : ℕ} [Fact p.Prime] {f g : Form ℤ} (fs : Short R f)
    (ind : Independent (reduce p f) (reduce p g)) (mixed : (f 1:ZMod p)≠0)
    (S : Finset (ZMod p×ZMod p)) (inside : ∀z∈S, Common (reduce p f) (reduce p g) z.1 z.2)
    (away : ∀z∈S, ¬ShortRatio p R z.1 ∧ ¬ShortRatio p R z.2) : S.card≤2 := by
  have small (i : Fin 4) : ShortRatio p R (-((f i:ℤ):ZMod p)/(f 1:ZMod p)) :=
    ⟨-(f i),f 1,by simpa only [abs_neg] using fs i,fs 1,mixed,by simp⟩
  rcases classify ind with few|⟨t,vertical⟩|⟨t,horizontal⟩
  · exact few S inside
  · have eq:=(ruling_ratios (g:=reduce p g) (f:=reduce p f) mixed t).1 vertical
    have empty : S=∅:=eq_empty_iff_forall_not_mem.mpr (by
      intro z hz; apply (away z hz).1
      rw [(vertical _ _).mp (inside z hz),eq]; exact small 3)
    simp [empty]
  · have eq:=(ruling_ratios (g:=reduce p g) (f:=reduce p f) mixed t).2 horizontal
    have empty : S=∅:=eq_empty_iff_forall_not_mem.mpr (by
      intro z hz; apply (away z hz).2
      rw [(horizontal _ _).mp (inside z hz),eq]; exact small 2)
    simp [empty]

/-- A general height threshold gives independence in the field. -/
theorem isolated {p R : ℕ} [Fact p.Prime] {f g : Form ℤ} (fs : Short R f) (gs : Short R g)
    (ind : Independent f g) (odd : OddEntries f) (room : 2*R^2<p)
    (S : Finset (ZMod p×ZMod p)) (inside : ∀z∈S, Common (reduce p f) (reduce p g) z.1 z.2)
    (away : ∀z∈S, ¬ShortRatio p R z.1 ∧ ¬ShortRatio p R z.2) : S.card≤2 := by
  have nz : f 1≠0:=by obtain ⟨j,hj⟩:=odd 1; omega
  have rr : R≤2*R^2 := by nlinarith only [Nat.le_self_pow (by decide : 2≠0) R]
  exact isolated_at_field_rank fs (reduction_independent ind fs gs room)
    (cast_ne nz ((fs 1).trans_lt (by exact_mod_cast rr.trans_lt room))) S inside away

/-- Divide the four supplied field coordinates by the first one; the shared
product turns b/a into (c/a)(e/a). The coefficient order is unchanged. -/
theorem normalize {K : Type*} [Field K] (f : Form K) {a b c e : K} (unit : a≠0) (eq : a*b=c*e) :
    f 0*a+f 1*b+f 2*c+f 3*e=0 ↔ eval f (c/a) (e/a)=0 := by
  have identity : a^2*eval f (c/a) (e/a)=a*(f 0*a+f 1*b+f 2*c+f 3*e) := by
    have bEq : b=c*e/a := (eq_div_iff unit).mpr ((mul_comm _ _).trans eq)
    rw [bEq]; unfold eval; field_simp; ring
  constructor
  · intro h; rw [h,mul_zero] at identity; exact (mul_eq_zero.mp identity).resolve_left (pow_ne_zero _ unit)
  · intro h; rw [h,mul_zero] at identity; exact (mul_eq_zero.mp identity.symm).resolve_left unit

end PrimeFactors.ShortOddBilinearRelations
