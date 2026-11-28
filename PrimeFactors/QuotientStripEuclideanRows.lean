import PrimeFactors.FareyParentNecessary
import Mathlib.Data.Nat.Dist

/-!
# Multipliers and errors along the Euclidean rows of a factor ratio

For positive `p ≤ q`, row `i` is the canonical Euclidean convergent `a/b` of
`q/p`. Its multiplier is `a*b` and its error is the distance between `a*p`
and `b*q`. Each step with positive error increases the multiplier and decreases
the error. The exact ratio has error zero and repeats at all subsequent indices.
-/

namespace PrimeFactors.QuotientStripEuclideanRows
open UpperConvergentDeficit FareyParentNecessary

/-- Canonical convergent at zero-based index `i`, evaluated on `q/p`. -/
def conv (p q i : ℕ) : Row := indexed i q p ⟨0,1⟩ ⟨1,0⟩
/-- Product of numerator and denominator, the Lehman multiplier. -/
def weight (z : Row) := z.a*z.b
/-- Absolute difference between the two weighted factors. -/
def error (p q : ℕ) (z : Row) := Nat.dist (z.a*p) (z.b*q)

private def atIndex : ℕ → ℕ → ℕ → Row → Row → Row
  | 0,_,_,_,y => y
  | i+1,u,v,x,y => indexed i u v x y

private theorem at_step (i u v : ℕ) (x y : Row) (nz : v≠0) :
    atIndex (i+1) u v x y = atIndex i v (u%v) y (step x y (u/v)) := by
  cases i <;> simp [atIndex,indexed,nz]

private theorem stopped (i u : ℕ) (x y : Row) : atIndex i u 0 x y = y := by
  cases i with
  | zero => rfl
  | succ i => cases i <;> simp [atIndex,indexed]

private theorem current {p q u v : ℕ} {x y : Row} (adj : Adjacent p q u v x y) :
    error p q y=v ∧ y.a.Coprime y.b := by
  rcases adj with ⟨_,hi,det⟩ | ⟨_,hi,det⟩
  · constructor
    · unfold error Nat.dist
      rw [Nat.mul_comm y.a,Nat.mul_comm y.b,hi]
      omega
    · exact Nat.coprime_of_mul_modEq_one x.b (parent_mod (c:=x.a) (by simpa [Nat.mul_comm] using det))
  · constructor
    · unfold error Nat.dist
      rw [Nat.mul_comm y.a,Nat.mul_comm y.b,hi]
      omega
    · exact (Nat.coprime_of_mul_modEq_one x.a (parent_mod (c:=x.b) (by
        simpa [Nat.mul_comm] using det))).symm

private def ProfileAt (p q : ℕ) (x y : Row) : Prop :=
  0<x.a ∧ 0<x.b ∧ x.a.Coprime x.b ∧ weight x≤weight y ∧
  (0<error p q x → weight x<weight y ∧ error p q y<error p q x) ∧
  (error p q x=0 → y=x)

private theorem walk (p q i u v : ℕ) (x y : Row) (order : v≤u) (xa : 0<x.a)
    (ya : 0<y.a) (yb : 0<y.b) (adj : Adjacent p q u v x y) :
    ProfileAt p q (atIndex i u v x y) (atIndex (i+1) u v x y) := by
  induction i generalizing u v x y with
  | zero =>
    by_cases vz : v=0
    · subst v
      rw [stopped,stopped]
      have ends := current adj
      exact ⟨ya,yb,ends.2,le_rfl,by rw [ends.1]; omega,fun _=>rfl⟩
    let z := step x y (u/v)
    have vp := Nat.pos_of_ne_zero vz
    have quotient := Nat.div_pos order vp
    have inc : y.a<z.a := by
      have := Nat.le_mul_of_pos_left y.a quotient
      dsimp [z,step]; omega
    have nondec : y.b≤z.b := (Nat.le_mul_of_pos_left y.b quotient).trans (Nat.le_add_left ..)
    have more : weight y<weight z := (Nat.mul_lt_mul_of_pos_right inc yb).trans_le
      (Nat.mul_le_mul_left z.a nondec)
    rw [at_step _ _ _ _ _ vz]
    change ProfileAt p q y z
    have now := current adj
    have next : error p q z = u%v := (current (advance adj)).1
    exact ⟨ya,yb,now.2,more.le,fun _=>⟨more,by rw [next,now.1]; exact Nat.mod_lt u vp⟩,
      fun wrong=>(vz (now.1.symm.trans wrong)).elim⟩
  | succ i ih =>
    by_cases vz : v=0
    · subst v
      rw [stopped,stopped]
      have ends := current adj
      exact ⟨ya,yb,ends.2,le_rfl,by rw [ends.1]; omega,fun _=>rfl⟩
    have vp := Nat.pos_of_ne_zero vz
    have qpos := Nat.div_pos order vp
    rw [at_step _ _ _ _ _ vz,at_step _ _ _ _ _ vz]
    apply ih v (u%v) y (step x y (u/v)) (Nat.mod_lt u vp).le ya
    · change 0<x.a+(u/v)*y.a
      omega
    · change 0<x.b+(u/v)*y.b
      positivity
    · exact advance adj

private theorem at_conv (p q i : ℕ) (pp : 0<p) :
    conv p q i = atIndex i p (q%p) ⟨1,0⟩ (step ⟨0,1⟩ ⟨1,0⟩ (q/p)) := by
  cases i <;> simp [conv,indexed,atIndex,pp.ne']

/-- Canonical convergents, with the terminal row repeated at each later index. -/
theorem profile (p q : ℕ) (pp : 0<p) (pq : p≤q) (i : ℕ) :
    let x:=conv p q i
    let y:=conv p q (i+1)
    0<x.a ∧ 0<x.b ∧ x.a.Coprime x.b ∧ weight x≤weight y ∧
    (0<error p q x → weight x<weight y ∧ error p q y<error p q x) ∧
    (error p q x=0 → y=x) := by
  change ProfileAt p q (conv p q i) (conv p q (i+1))
  rw [at_conv p q i pp,at_conv p q (i+1) pp]
  apply walk _ _ _ _ _ _ _ (Nat.mod_lt q pp).le (by decide)
  · simpa [step] using Nat.div_pos pq pp
  · simp [step]
  · apply advance
    exact Or.inl (by simp)

theorem weight_mono {p q : ℕ} (pp : 0<p) (pq : p≤q) : Monotone (fun i => weight (conv p q i)) :=
  monotone_nat_of_le_succ (fun i => (profile p q pp pq i).2.2.2.1)

theorem error_anti {p q : ℕ} (pp : 0<p) (pq : p≤q) : Antitone (fun i => error p q (conv p q i)) := by
  apply antitone_nat_of_succ_le
  intro i
  obtain ⟨_,_,_,_,less,fixed⟩ := profile p q pp pq i
  rcases Nat.eq_zero_or_pos (error p q (conv p q i)) with h | h
  · rw [fixed h]
  · exact (less h).2.le

/-- At index `p` the sequence has already reached zero error. -/
theorem error_terminal {p q : ℕ} (pp : 0<p) (pq : p≤q) :
    error p q (conv p q p)=0 := by
  have bound (i : ℕ) : error p q (conv p q i)≤p-i := by
    induction i with
    | zero =>
      have eqn := (current (advance (show Adjacent p q q p ⟨0,1⟩ ⟨1,0⟩ from Or.inl (by simp)))).1
      rw [at_conv p q 0 pp]
      exact eqn.trans_le (Nat.mod_lt q pp).le
    | succ i ih =>
      obtain ⟨_,_,_,_,less,fixed⟩ := profile p q pp pq i
      rcases Nat.eq_zero_or_pos (error p q (conv p q i)) with h | h
      · rw [fixed h,h]; exact Nat.zero_le _
      · have next := (less h).2
        omega
  simpa using bound p

end PrimeFactors.QuotientStripEuclideanRows
