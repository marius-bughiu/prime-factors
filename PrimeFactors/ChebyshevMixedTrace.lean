import PrimeFactors.ChebyshevOrbitShapeRealization
import Mathlib.RingTheory.Polynomial.Chebyshev

/-! # Repeats along mixed quadratic and cubic Chebyshev orbits

A word records the maps actually applied to a seed. Its action on a lifted
trace raises the unit to the product of the letters' degrees. A short
return to any previous position therefore excludes certain primes from
the lift's order, even after an arbitrarily long prefix.
-/

namespace PrimeFactors.ChebyshevMixedTrace

open TraceFoldedRight

/-- A false bit selects the quadratic and a true bit the cubic. -/
abbrev Move := Bool

def degree : Move → ℕ
  | false => 2
  | true => 3

def applyMove {R : Type*} [CommRing R] : Move → R → R
  | false, x => x^2-2
  | true, x => x^3-3*x

/-- Apply moves from left to right. -/
def run {R : Type*} [CommRing R] : List Move → R → R
  | [], x => x
  | m::ms, x => run ms (applyMove m x)

def weight : List Move → ℕ
  | [] => 1
  | m::ms => degree m * weight ms

theorem run_append {R : Type*} [CommRing R] (pre segment : List Move) (x : R) :
    run (pre++segment) x = run segment (run pre x) := by
  induction pre generalizing x with
  | nil => rfl
  | cons m ms ih => exact ih (applyMove m x)

/-- A multiplier uses exactly one exponent increment for each letter. -/
theorem weight_counts (word : List Move) :
    ∃ a b : ℕ, a+b=word.length ∧ weight word=2^a*3^b := by
  induction word with
  | nil => exact ⟨0,0,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨a,b,len,eq⟩ := ih
    cases m with
    | false =>
      refine ⟨a+1,b,by simp; omega,?_⟩
      rw [weight,degree,eq,pow_succ]
      ring
    | true =>
      refine ⟨a,b+1,by simp; omega,?_⟩
      rw [weight,degree,eq,pow_succ]
      ring

private theorem apply_trace {F : Type*} [Field F] (m : Move) (z : Fˣ) :
    applyMove m (trace 1 z) = trace 1 (z^degree m) := by
  cases m <;> simp only [applyMove,degree,trace,Units.val_one,one_mul,
    ← inv_pow,Units.val_pow_eq_pow_val]
  · linear_combination 2 * Units.mul_inv z
  · linear_combination 3 * ((z:F)+(↑z⁻¹:F)) * Units.mul_inv z

theorem run_trace {F : Type*} [Field F] (word : List Move) (z : Fˣ) :
    run word (trace 1 z) = trace 1 (z^weight word) := by
  induction word generalizing z with
  | nil => simp only [run,weight,pow_one]
  | cons m ms ih => rw [run,apply_trace,ih,←pow_mul,weight]

/-- Every possible choice of moves and of two distinct sample times
through the horizon is included. -/
def MixedRepeat {R : Type*} [CommRing R] (T : ℕ) (x : R) : Prop :=
  ∃ pre segment : List Move, 0<segment.length ∧ pre.length+segment.length≤T ∧
    run pre x = run segment (run pre x)

theorem map_run {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (word : List Move) (x : R) : f (run word x) = run word (f x) := by
  induction word generalizing x with
  | nil => rfl
  | cons m ms ih =>
    rw [run,run,ih]
    cases m <;> simp only [applyMove,map_sub,map_pow,map_mul,map_ofNat]

theorem map_repeat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {T : ℕ} {x : R}
    (h : MixedRepeat T x) : MixedRepeat T (f x) := by
  obtain ⟨pre,seg,pos,cap,hit⟩ := h
  exact ⟨pre,seg,pos,cap,by simpa only [map_run] using congrArg f hit⟩

/-- The two signs are the two members of a trace fiber. -/
def SignedProduct (r a b : ℕ) : Prop := r ∣ 2^a*3^b-1 ∨ r ∣ 2^a*3^b+1

structure Obstruction (n r T : ℕ) : Prop where
  prime : r.Prime
  large : 3<r
  divides : r ∣ n
  avoids : ∀ a b, 0<a+b → a+b≤T → ¬ SignedProduct r a b

/-- Exact divisibility criterion for a return following the specified prefix. -/
theorem collision_iff {F : Type*} [Field F] (z : Fˣ) (pre segment : List Move) :
    run pre (trace 1 z) = run segment (run pre (trace 1 z)) ↔
      orderOf z ∣ weight pre*(weight segment-1) ∨
      orderOf z ∣ weight pre*(weight segment+1) := by
  let w := z^weight pre
  let k := weight segment
  obtain ⟨a,b,_,hk⟩ := weight_counts segment
  have pos : 0<k := by dsimp [k]; rw [hk]; positivity
  have sub : w=w^k ↔ w^(k-1)=1 := by
    have d : w^k=w^(k-1)*w := by rw [←pow_succ,Nat.sub_add_cancel pos]
    rw [d]
    constructor
    · intro h
      exact mul_right_cancel (show w^(k-1)*w=1*w by simpa using h.symm)
    · intro h
      rw [h,one_mul]
  simp only [run_trace, field_match, orderOf_dvd_iff_pow_eq_one, pow_mul]
  change w=w^k ∨ w*w^k=1 ↔ w^(k-1)=1 ∨ w^(k+1)=1
  rw [sub,pow_succ']

/-- The prefix can be arbitrarily long. Its multiplier is coprime to every
prime above three, so a short matching segment must produce its own sign return. -/
theorem excludes_order {F : Type*} [Field F] {z : Fˣ} {n r T : ℕ}
    (obs : Obstruction n r T) {pre segment : List Move}
    (pos : 0<segment.length) (cap : segment.length≤T)
    (hit : run pre (trace 1 z) = run segment (run pre (trace 1 z))) :
    ¬ r ∣ orderOf z := by
  obtain ⟨i,j,_,prefixEq⟩ := weight_counts pre
  obtain ⟨a,b,len,segmentEq⟩ := weight_counts segment
  have cop2 : r.Coprime 2 := obs.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by have := obs.large; omega))
  have cop3 : r.Coprime 3 := obs.prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) obs.large)
  have cop : r.Coprime (weight pre) := by
    rw [prefixEq]
    exact (cop2.pow_right i).mul_right (cop3.pow_right j)
  intro d
  apply obs.avoids a b (len ▸ pos) (len ▸ cap)
  rcases (collision_iff z pre segment).mp hit with minus | plus
  · exact Or.inl (segmentEq ▸ cop.dvd_of_dvd_mul_left (d.trans minus))
  · exact Or.inr (segmentEq ▸ cop.dvd_of_dvd_mul_left (d.trans plus))

/-- The union over all mixed schedules through the horizon lies in the same
subgroup of index `r` in the torus of order `n`. -/
theorem reduced_order {F : Type*} [Field F] {z : Fˣ} {n r T : ℕ}
    (obs : Obstruction n r T) (div : orderOf z ∣ n)
    (rep : MixedRepeat T (trace 1 z)) : orderOf z ∣ n/r := by
  obtain ⟨pre,segment,pos,cap,hit⟩ := rep
  have cop := obs.prime.coprime_iff_not_dvd.mpr (excludes_order obs pos (by omega) hit)
  exact (Nat.dvd_div_iff_mul_dvd obs.divides).mpr (cop.mul_dvd_of_dvd_of_dvd obs.divides div)

/-- The order-independent label uses the actual counts of both kinds of move. -/
theorem weight_exponents (word : List Move) :
    weight word = 2^(word.count false)*3^(word.count true) := by
  induction word with
  | nil => rfl
  | cons m ms ih =>
    cases m <;> simp [weight,degree,List.count_cons,ih,pow_succ] <;> ring

/-- Distinct count pairs yield distinct positive integer degrees. -/
theorem labels_injective {a b c d : ℕ} (same : 2^a*3^b=2^c*3^d) :
    a=c ∧ b=d := by
  have two_le {i j k l : ℕ} (eq : 2^i*3^j=2^k*3^l) : i≤k := by
    have dv : 2^i ∣ 2^k*3^l := eq ▸ dvd_mul_right _ _
    have cop := ((by decide : Nat.Coprime 2 3).pow_left i).pow_right l
    exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp (cop.dvd_of_dvd_mul_right dv)
  obtain rfl : a=c := le_antisymm (two_le same) (two_le same.symm)
  exact ⟨rfl,(Nat.pow_right_inj (by decide : 1<3)).mp (Nat.eq_of_mul_eq_mul_left (by positivity) same)⟩

theorem same_weight_iff {left right : List Move} :
    weight left=weight right ↔
      (left.count false,left.count true)=(right.count false,right.count true) := by
  rw [weight_exponents,weight_exponents]
  exact ⟨fun h => Prod.ext (labels_injective h).1 (labels_injective h).2,
    fun h => by obtain ⟨h₁,h₂⟩ := Prod.mk.inj h; rw [h₁,h₂]⟩

private theorem move_as_polynomial {R : Type*} [CommRing R] (m : Move) (x : R) :
    applyMove m x = (Polynomial.Chebyshev.C R (degree m)).eval x := by
  cases m with
  | false => simp [degree,applyMove,Polynomial.Chebyshev.C_two]
  | true =>
    have cubic := Polynomial.Chebyshev.C_add_two R 1
    norm_num only at cubic
    simp [degree,applyMove,cubic,Polynomial.Chebyshev.C_two]
    ring

/-- The global polynomial of a branch depends only on its degree product.
This includes evaluation in rings with zero divisors, such as a composite modulus. -/
theorem run_as_polynomial {R : Type*} [CommRing R] (word : List Move) (x : R) :
    run word x = (Polynomial.Chebyshev.C R (weight word)).eval x := by
  induction word generalizing x with
  | nil => simp [run,weight]
  | cons m ms ih =>
    rw [run,ih,move_as_polynomial,weight,mul_comm (degree m),Nat.cast_mul,
      Polynomial.Chebyshev.C_mul,Polynomial.eval_comp]

theorem same_weight {R : Type*} [CommRing R] {left right : List Move} (x : R)
    (same : weight left=weight right) : run left x = run right x := by
  rw [run_as_polynomial,run_as_polynomial,same]

/-- A comparison between any two endpoints of different global labels.
Each branch starts at the same seed and is limited separately by the horizon. -/
def BranchRepeat {R : Type*} [CommRing R] (T : ℕ) (x : R) : Prop :=
  ∃ left right : List Move, left.length≤T ∧ right.length≤T ∧ weight left≠weight right ∧
    run left x = run right x

private theorem weight_append (left right : List Move) :
    weight (left++right)=weight left*weight right := by
  induction left with
  | nil => simp [weight]
  | cons m ms ih => simp only [List.cons_append,weight,ih,Nat.mul_assoc]

/-- Every nonempty extension of a word has strictly larger degree, so the
branch comparison also covers every distinct-time comparison on a single path. -/
theorem branch_of_mixed {R : Type*} [CommRing R] {T : ℕ} {x : R} (h : MixedRepeat T x) :
    BranchRepeat T x := by
  obtain ⟨pre,seg,pos,cap,hit⟩ := h
  have large : 1<weight seg := by
    cases seg with
    | nil => simp at pos
    | cons m ms =>
      have wt : 0<weight ms := by rw [weight_exponents]; positivity
      cases m <;> simp only [weight,degree] <;> omega
  have wt : 0<weight pre := by rw [weight_exponents]; positivity
  refine ⟨pre,pre++seg,by omega,by simpa using cap,?_,by rwa [run_append]⟩
  rw [weight_append]
  exact ne_of_lt (by nlinarith)

theorem map_branch_repeat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {T : ℕ} {x : R}
    (h : BranchRepeat T x) : BranchRepeat T (f x) := by
  obtain ⟨left,right,hl,hr,diff,hit⟩ := h
  exact ⟨left,right,hl,hr,diff,by simpa only [map_run] using congrArg f hit⟩

/-- Equal labels modulo the obstructing prime up to sign. Using a congruence
for the positive sign accommodates either ordering of the integer labels. -/
def SignedBranch (r a b c d : ℕ) : Prop :=
  (2^a*3^b : ℕ) ≡ 2^c*3^d [MOD r] ∨ r ∣ 2^a*3^b+2^c*3^d

structure BranchObstruction (n r T : ℕ) : Prop where
  prime : r.Prime
  large : 3<r
  divides : r ∣ n
  avoids : ∀ a b c d : ℕ, a+b≤T → c+d≤T → (a,b)≠(c,d) → ¬ SignedBranch r a b c d

/-- A match is exact precisely when the two weights agree up to sign modulo
the order of the trace lift. -/
theorem branch_collision_iff {F : Type*} [Field F] (z : Fˣ) (left right : List Move) :
    run left (trace 1 z) = run right (trace 1 z) ↔
      (weight left ≡ weight right [MOD orderOf z]) ∨ orderOf z ∣ weight left+weight right := by
  rw [run_trace,run_trace,field_match,pow_eq_pow_iff_modEq,←pow_add,orderOf_dvd_iff_pow_eq_one]

theorem branch_excludes_order {F : Type*} [Field F] {z : Fˣ} {n r T : ℕ}
    (obs : BranchObstruction n r T) (rep : BranchRepeat T (trace 1 z)) : ¬r ∣ orderOf z := by
  obtain ⟨left,right,hl,hr,diff,hit⟩ := rep
  obtain ⟨a,b,lenL,lw⟩ := weight_counts left
  obtain ⟨c,d,lenR,rwgt⟩ := weight_counts right
  have distinct : (a,b)≠(c,d) := by
    rintro h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact diff (lw.trans rwgt.symm)
  intro dv
  apply obs.avoids a b c d (lenL ▸ hl) (lenR ▸ hr) distinct
  have agree := (branch_collision_iff z left right).mp hit
  rw [lw,rwgt] at agree
  exact agree.imp (.of_dvd dv) (dv.trans ·)

/-- A single subgroup bounds comparisons across the entire tree of words,
excluding comparisons of endpoints representing the same global polynomial. -/
theorem branch_reduced_order {F : Type*} [Field F] {z : Fˣ} {n r T : ℕ}
    (obs : BranchObstruction n r T) (div : orderOf z ∣ n)
    (rep : BranchRepeat T (trace 1 z)) : orderOf z ∣ n/r := by
  have cop := obs.prime.coprime_iff_not_dvd.mpr (branch_excludes_order obs rep)
  exact (Nat.dvd_div_iff_mul_dvd obs.divides).mpr (cop.mul_dvd_of_dvd_of_dvd obs.divides div)

/-- The two pure paths from 3 have no repeat through step two in F₂₉, but
one quadratic step followed by one cubic step returns to the starting seed. -/
theorem mixed_control :
    [(3:ZMod 29),run [false] 3,run [false,false] 3].Nodup ∧
    [(3:ZMod 29),run [true] 3,run [true,true] 3].Nodup ∧
    run [false,true] (3:ZMod 29)=3 := by decide +kernel

/-- At depth one in F₁₁ the two branch endpoints already agree. Neither
of the individual paths has returned to its starting seed. -/
theorem branches_control :
    run [false] (3:ZMod 11)=7 ∧ run [true] (3:ZMod 11)=7 ∧ (3:ZMod 11)≠7 := by decide +kernel

end PrimeFactors.ChebyshevMixedTrace
