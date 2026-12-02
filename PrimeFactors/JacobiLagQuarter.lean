import PrimeFactors.JacobiLagRefinement

/-! # The initial quarter determines signed energy slopes on an even grid

The homogeneous relations concern arbitrary integer arrays. A folded
doubling step doubles the distance from the rational site one third, until
the argument reaches the first quarter. One third itself is determined by
the reading at one sixth. The zero numerator is a separate observation. -/

namespace PrimeFactors.JacobiLagQuarter

open Finset JacobiLagRefinement

/-- Two relations on the proper sites 1…2M−1. -/
structure Coherent {R : Type*} [AddGroup R] (M : ℕ) (f : ℕ→R) : Prop where
  reflect : ∀j,0<j → j<2*M → f (2*M-j)= -f j
  fold : ∀j,0<j → j<M → f j+f (2*M-2*j)=f (M-j)

private theorem lag_double (N M j : ℕ) [NeZero N] : reading N (2*M) (2*j)=reading N M j := by
  unfold reading
  rw [Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

theorem coherent {p q M : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (mp : 0<M) (cop : (p*q).Coprime (2*M)) :
    Coherent M (reading (p*q) (2*M)) := by
  refine ⟨fun _ a b=>reflect_grid ne op oq a b cop,?_⟩
  intro j pos lt
  have two:=(Nat.coprime_mul_iff_right.mp cop).1
  have eq:=refine_grid ne op oq mp (by decide : 0<2) two (M-j)
  rw [Nat.mul_comm M 2] at eq
  simp only [sum_range_succ,sum_range_zero,zero_mul,add_zero,one_mul,zero_add] at eq
  have flip:=reflect_grid ne op oq pos (show j<2*M by omega) cop
  rw [show M-j+M=2*M-j by omega,flip,←lag_double (p*q) M (M-j),
    show 2*(M-j)=2*M-2*j by omega] at eq
  linarith only [eq]

/-- Linear reconstruction on the entire proper grid. The first quarter is
the set 0<j≤floor((2M)/4). No value at j=0 is used. -/
theorem first_quarter {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {M : ℕ} {f g : ℕ→R} (hf : Coherent M f) (hg : Coherent M g)
    (early : ∀j,0<j → 2*j≤M → f j=g j) : ∀j,0<j → j<2*M → f j=g j := by
  let distance (j : ℕ):=(3*j-2*M)+(2*M-3*j)
  have low (budget : ℕ) : ∀j,2*M-distance j=budget → 0<j → j≤M → f j=g j := by
    induction budget using Nat.strong_induction_on with
    | h n ih =>
      intro j size pos half
      by_cases front : 2*j≤M
      · exact early j pos front
      by_cases middle : j=M
      · have a:=hf.reflect j pos (by omega)
        have b:=hg.reflect j pos (by omega)
        rw [show 2*M-j=j by omega] at a b
        linarith only [a,b]
      have off : j<M:=by omega
      have common:=early (M-j) (by omega) (by omega)
      have a:=hf.fold j pos off
      have b:=hg.fold j pos off
      by_cases center : 3*j=2*M
      · rw [show 2*M-2*j=j by omega] at a b
        linarith only [a,b,common]
      have step : 2*M-distance (2*M-2*j)<n := by dsimp [distance] at size ⊢; omega
      have c:=ih _ step (2*M-2*j) rfl (by omega) (by omega)
      linarith only [a,b,c,common]
  intro j pos short
  by_cases side : j≤M
  · exact low _ j rfl pos side
  · have eq:=low _ (2*M-j) rfl (by omega) (by omega)
    rw [hf.reflect j pos short,hg.reflect j pos short] at eq
    exact neg_inj.mp eq

/-- The measured Jacobi values fit the exact linear reconstruction model. -/
theorem all_proper {p q M : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (mp : 0<M) (cop : (p*q).Coprime (2*M))
    (candidate : ℕ→ℤ) (consistent : Coherent M candidate)
    (same : ∀j,0<j → 2*j≤M → candidate j=reading (p*q) (2*M) j) :
    ∀j,0<j → j<2*M → candidate j=reading (p*q) (2*M) j :=
  first_quarter consistent (coherent ne op oq mp cop) same

/-- Exact relation at the only fixed point of the folded doubling rule. -/
theorem sixth_third {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) (cop : (p*q).Coprime 6) :
    2*reading (p*q) 3 1=reading (p*q) 6 1 := by
  have h:=(coherent ne op oq (M:=3) (by decide) cop).fold 2 (by decide) (by decide)
  have eq:=lag_double (p*q) 3 1
  change reading (p*q) 6 2=reading (p*q) 3 1 at eq
  change reading (p*q) 6 2+reading (p*q) 6 2=reading (p*q) 6 1 at h
  rw [eq] at h; linarith only [h]

end PrimeFactors.JacobiLagQuarter
