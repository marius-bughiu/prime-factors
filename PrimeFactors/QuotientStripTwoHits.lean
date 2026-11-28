import PrimeFactors.QuotientStripRealFirst

/-!
# At most two primitive allocations in one exact Lehman sweep

The positive real factors are fixed throughout. The determinant identity and a
uniform bound on each trace times each signed difference show that two
different reduced weight pairs must lie on opposite sides of the factor ratio.
-/
namespace PrimeFactors.QuotientStripTwoHits
open QuotientStripRealFirst

abbrev Pair := ℕ × ℕ

noncomputable def gap (x y : ℝ) (A : Pair) := (A.1:ℝ)*x-(A.2:ℝ)*y
noncomputable def trace (x y : ℝ) (A : Pair) := (A.1:ℝ)*x+(A.2:ℝ)*y
def Accept (x y : ℝ) (r : ℕ) (A : Pair) : Prop :=
  0<A.1 ∧ 0<A.2 ∧ A.1*A.2≤r ∧ admitted (x*y) r x y A.1 A.2

private theorem gap_cap {x y : ℝ} {r : ℕ} {A : Pair} (xp : 0<x) (yp : 0<y)
    (ok : Accept x y r A) : (2*(r:ℝ)+1)*(gap x y A)^2<2*(x*y) := by
  obtain ⟨ap,bp,_,pass⟩ := ok
  let h : ℝ := ((A.1*A.2:ℕ):ℝ)
  let w : ℝ := (r:ℝ)+1
  have hp : 1≤h := by dsimp only [h]; exact_mod_cast Nat.mul_pos ap bp
  have wp : 0<w := by dsimp [w]; positivity
  have hpos : 0<h := by linarith
  have sc : 0<16*h*w^2 := by positivity
  change (gap x y A)^2≤x*y*(16*h*w+1)/(16*h*w^2) at pass
  have scaled := (le_div_iff₀ sc).mp pass
  have hw : w≤h*w := le_mul_of_one_le_left wp.le hp
  have co : (2*w-1)*(16*h*w+1)<2*(16*h*w^2) := by nlinarith only [hw,wp]
  have rc : (2*(r:ℝ)+1)=2*w-1 := by dsimp [w]; ring
  have rcpos : 0<2*w-1 := by rw [←rc]; positivity
  have lim := (mul_le_mul_of_nonneg_left scaled rcpos.le).trans_lt
    (show (2*w-1)*(x*y*(16*h*w+1)) < (2*(x*y))*(16*h*w^2) by
      nlinarith only [mul_lt_mul_of_pos_left co (mul_pos xp yp)])
  rw [rc]
  apply lt_of_mul_lt_mul_right (a:=16*h*w^2) _ sc.le
  nlinarith only [lim]

private theorem trace_sq (x y : ℝ) (A : Pair) :
    (trace x y A)^2=4*((A.1*A.2:ℕ):ℝ)*(x*y)+(gap x y A)^2 := by
  unfold trace gap
  push_cast
  ring

private theorem trace_pos {x y : ℝ} {r : ℕ} {A : Pair} (xp : 0<x) (yp : 0<y)
    (ok : Accept x y r A) : 0<trace x y A := by
  have ap : 0<A.1 := ok.1
  have bp : 0<A.2 := ok.2.1
  unfold trace
  positivity

/-- Any allowed gap times ANY allowed trace is strictly below twice the product. -/
theorem cross_bound {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B) :
    |gap x y A * trace x y B|<2*(x*y) := by
  have np := mul_pos xp yp
  have pos : 1≤r := (Nat.mul_pos okA.1 okA.2.1).trans_le okA.2.2.1
  have rp : (1:ℝ)≤r := by exact_mod_cast pos
  have gA := gap_cap xp yp okA
  have gB := gap_cap xp yp okB
  have small : (gap x y B)^2<x*y := by
    nlinarith only [gB,mul_nonneg (show 0≤2*(r:ℝ)-1 by linarith) (sq_nonneg (gap x y B))]
  have op := trace_sq x y B
  have hr : ((B.1*B.2:ℕ):ℝ)≤r := by exact_mod_cast okB.2.2.1
  have tr : (trace x y B)^2<(4*(r:ℝ)+1)*(x*y) := by
    nlinarith only [small,op,mul_le_mul_of_nonneg_right hr np.le]
  have tp := trace_pos xp yp okB
  have N2 := mul_pos np np
  have lim := mul_lt_mul_of_pos_right gA (sq_pos_of_pos tp)
  have lim' := mul_lt_mul_of_pos_left tr (show 0<2*(x*y) by positivity)
  have gs : (gap x y A*trace x y B)^2 < (2*(x*y))^2 := by
    apply lt_of_mul_lt_mul_left (a:=2*(r:ℝ)+1) _ (by positivity)
    nlinarith only [lim,lim',N2]
  simpa [abs_of_pos (show 0<2*(x*y) by positivity)] using sq_lt_sq.mp gs

/-- Only the trace's weight needs to be in the first quarter for this sharper bound. -/
theorem early_cross {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B) (early : 4*(B.1*B.2)≤r) :
    |gap x y A*trace x y B|<x*y := by
  have hp : 1≤B.1*B.2 := Nat.mul_pos okB.1 okB.2.1
  have bound : (4:ℝ)≤r := by exact_mod_cast (by omega : 4≤r)
  have hr : 4*((B.1*B.2:ℕ):ℝ)≤r := by exact_mod_cast early
  have np := mul_pos xp yp
  have gA := gap_cap xp yp okA
  have gB := gap_cap xp yp okB
  have small : 2*(gap x y B)^2 < x*y := by
    nlinarith only [gB,mul_nonneg (show 0≤2*(r:ℝ)-3 by linarith) (sq_nonneg (gap x y B))]
  have eqn := trace_sq x y B
  have tr : 2*(trace x y B)^2<(2*(r:ℝ)+1)*(x*y) := by
    nlinarith only [small,eqn,mul_le_mul_of_nonneg_right hr np.le]
  have tp := trace_pos xp yp okB
  have l := mul_lt_mul_of_pos_right gA (sq_pos_of_pos tp)
  have h := mul_lt_mul_of_pos_left tr np
  have sq : (gap x y A*trace x y B)^2 < (x*y)^2 := by
    apply lt_of_mul_lt_mul_left (a:=2*(r:ℝ)+1) _ (by positivity)
    nlinarith only [l,h]
  simpa [abs_of_pos np] using sq_lt_sq.mp sq

private theorem det_id (x y : ℝ) (A B : Pair) :
    gap x y A*trace x y B-gap x y B*trace x y A =
    2*(x*y)*(((A.1*B.2:ℕ):ℝ)-((A.2*B.1:ℕ):ℝ)) := by
  unfold gap trace
  push_cast
  ring

theorem determinant {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B) :
    A.1*B.2=A.2*B.1 ∨ A.1*B.2+1=A.2*B.1 ∨ A.2*B.1+1=A.1*B.2 := by
  let s : ℝ := (A.1*B.2:ℕ)
  let t : ℝ := (A.2*B.1:ℕ)
  have det := det_id x y A B
  change _=2*(x*y)*(s-t) at det
  obtain ⟨l1,h1⟩ := abs_lt.mp (cross_bound xp yp okA okB)
  obtain ⟨l2,h2⟩ := abs_lt.mp (cross_bound xp yp okB okA)
  have np : 0<2*(x*y) := by positivity
  have l : t<s+2 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [det,l1,h2]
  have h : s<t+2 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [det,h1,l2]
  dsimp only [s,t] at l h
  have l' : A.2*B.1<A.1*B.2+2 := by exact_mod_cast l
  have h' : A.1*B.2<A.2*B.1+2 := by exact_mod_cast h
  omega

theorem same_side {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B)
    (side : (0≤gap x y A ∧ 0≤gap x y B) ∨ (gap x y A≤0 ∧ gap x y B≤0)) :
    A.1*B.2=A.2*B.1 := by
  let s : ℝ := (A.1*B.2:ℕ)
  let t : ℝ := (A.2*B.1:ℕ)
  have det := det_id x y A B
  change _=2*(x*y)*(s-t) at det
  have ap := trace_pos xp yp okA
  have bp := trace_pos xp yp okB
  obtain ⟨l1,h1⟩ := abs_lt.mp (cross_bound xp yp okA okB)
  obtain ⟨l2,h2⟩ := abs_lt.mp (cross_bound xp yp okB okA)
  have both : -(2*(x*y))<2*(x*y)*(s-t) ∧ 2*(x*y)*(s-t)<2*(x*y) := by
    rcases side with ⟨aa,bb⟩ | ⟨aa,bb⟩
    · constructor <;> linarith only [det,mul_nonneg aa bp.le,mul_nonneg bb ap.le,h1,h2]
    · constructor <;> linarith only [det,mul_nonpos_of_nonpos_of_nonneg aa bp.le,
          mul_nonpos_of_nonpos_of_nonneg bb ap.le,l1,l2]
  have l : t<s+1 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [both.1]
  have h : s<t+1 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [both.2]
  dsimp only [s,t] at l h
  have l' : A.2*B.1<A.1*B.2+1 := by exact_mod_cast l
  have h' : A.1*B.2<A.2*B.1+1 := by exact_mod_cast h
  omega

/-- Reduced positive pairs with zero determinant have the same coordinates. -/
theorem same_pair {A B : Pair} (copA : A.1.Coprime A.2) (copB : B.1.Coprime B.2)
    (ap : 0<A.1) (eqn : A.1*B.2=A.2*B.1) : A=B := by
  have d1 : A.1∣B.1 := copA.dvd_of_dvd_mul_left (eqn ▸ dvd_mul_right A.1 B.2)
  have rev : B.1*A.2=B.2*A.1 := by simpa only [Nat.mul_comm] using eqn.symm
  have d2 : B.1∣A.1 := copB.dvd_of_dvd_mul_left (rev ▸ dvd_mul_right B.1 A.2)
  have ab := Nat.dvd_antisymm d1 d2
  apply Prod.ext ab
  rw [←ab,Nat.mul_comm A.2] at eqn
  exact (Nat.eq_of_mul_eq_mul_left ap eqn).symm

/-- A nontrivially scaled allocation forces all accepted slopes to agree.
Its determinant with any other pair is divisible by the scale and has
absolute value at most one. -/
theorem scale_forces_line {x y : ℝ} {r c : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (big : 1<c) (scaled : Accept x y r (c*A.1,c*A.2)) (okB : Accept x y r B) :
    A.1*B.2=A.2*B.1 := by
  have det := determinant xp yp scaled okB
  dsimp only at det
  by_contra ne
  rcases lt_or_gt_of_ne ne with lo | hi
  · have separated := Nat.mul_le_mul_left c (show A.1*B.2+1≤A.2*B.1 by omega)
    rcases det with d | d | d <;> nlinarith only [d,separated,big]
  · have separated := Nat.mul_le_mul_left c (show A.2*B.1+1≤A.1*B.2 by omega)
    rcases det with d | d | d <;> nlinarith only [d,separated,big]

/-- For the same fixed factors, only one primitive pair can occur in the
whole first quarter of the multiplier sweep. -/
theorem unique_early {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B)
    (copA : A.1.Coprime A.2) (copB : B.1.Coprime B.2)
    (earlyA : 4*(A.1*A.2)≤r) (earlyB : 4*(B.1*B.2)≤r) : A=B := by
  let u : ℝ := (A.1*B.2:ℕ)
  let v : ℝ := (A.2*B.1:ℕ)
  have det := det_id x y A B
  change _=2*(x*y)*(u-v) at det
  obtain ⟨l1,h1⟩ := abs_lt.mp (early_cross xp yp okA okB earlyB)
  obtain ⟨l2,h2⟩ := abs_lt.mp (early_cross xp yp okB okA earlyA)
  have lo : v<u+1 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [det,l1,h2]
  have hi : u<v+1 := by
    apply lt_of_mul_lt_mul_left (a:=2*(x*y)) _ (by positivity)
    linarith only [det,h1,l2]
  dsimp only [u,v] at hi lo
  have lo' : A.2*B.1<A.1*B.2+1 := by exact_mod_cast lo
  have hi' : A.1*B.2<A.2*B.1+1 := by exact_mod_cast hi
  exact same_pair copA copB okA.1 (by omega)

theorem primitive_neighbors {x y : ℝ} {r : ℕ} {A B : Pair} (xp : 0<x) (yp : 0<y)
    (okA : Accept x y r A) (okB : Accept x y r B)
    (copA : A.1.Coprime A.2) (copB : B.1.Coprime B.2) (ne : A≠B) :
    (A.1*B.2+1=A.2*B.1 ∨ A.2*B.1+1=A.1*B.2) ∧
    (gap x y A<0 ∧ 0<gap x y B ∨ gap x y B<0 ∧ 0<gap x y A) := by
  have different : A.1*B.2≠A.2*B.1 := fun same => ne (same_pair copA copB okA.1 same)
  refine ⟨(determinant xp yp okA okB).resolve_left different,?_⟩
  have apart := fun sign => different (same_side xp yp okA okB sign)
  by_cases a : 0<gap x y A
  · exact Or.inr ⟨lt_of_not_ge (fun b => apart (Or.inl ⟨a.le,b⟩)),a⟩
  · by_cases b : 0<gap x y B
    · exact Or.inl ⟨lt_of_not_ge (fun a' => apart (Or.inl ⟨a',b.le⟩)),b⟩
    · exact (apart (Or.inr ⟨le_of_not_gt a,le_of_not_gt b⟩)).elim

theorem at_most_two {x y : ℝ} {r : ℕ} (xp : 0<x) (yp : 0<y) (rows : Finset Pair)
    (all : ∀ A∈rows, Accept x y r A ∧ A.1.Coprime A.2) : rows.card≤2 := by
  classical
  let sign (A : Pair) : Bool := decide (0≤gap x y A)
  have inj : Set.InjOn sign (rows : Set Pair) := by
    intro A am B bm same
    by_contra different
    obtain ⟨_,opp⟩ := primitive_neighbors xp yp (all A am).1 (all B bm).1
      (all A am).2 (all B bm).2 different
    rcases opp with ⟨a,b⟩ | ⟨b,a⟩
    · simp [sign,not_le.mpr a,b.le] at same
    · simp [sign,not_le.mpr b,a.le] at same
  calc rows.card = (rows.image sign).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ Fintype.card Bool := Finset.card_le_univ _
    _ = 2 := by decide

/-- The cap floor(cuberoot(17*23))=7 gives two different primitive hits. -/
theorem sharp : let rows : Finset Pair := {(1,1),(3,2)}
    rows.card=2 ∧ ∀ A∈rows, Accept 17 23 7 A ∧ A.1.Coprime A.2 := by
  dsimp only
  constructor
  · decide
  · intro A member
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl | rfl <;>
      norm_num [Accept,admitted,gapLimit,Nat.Coprime,Nat.gcd]

end PrimeFactors.QuotientStripTwoHits
