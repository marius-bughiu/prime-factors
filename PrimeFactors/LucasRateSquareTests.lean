import PrimeFactors.LucasNeighborRateGap
import PrimeFactors.FactorSum

/-! Public square tests for the concentrated signed-neighbor cases. -/
namespace PrimeFactors.LucasRateSquareTests

open LucasNeighborConcentration UniformLucasNormCount UniformLucasNormExact

/-- For a semiprime with both primes odd, the ordinary integer square-root
test at N+1 recognizes exactly the neighbor relation q=p+2. -/
theorem twin_iff {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q) (odd : 2<p) :
    (p*q+1).sqrt^2=p*q+1 ↔ q=p+2 := by
  constructor
  · intro test
    let m:=(p*q+1).sqrt
    have eq : m^2=p*q+1 := test
    have big : 2<m := by
      by_contra! h
      have small:=Nat.pow_le_pow_left h 2
      nlinarith only [eq,small,Nat.mul_le_mul (by omega : 3≤p) (by omega : 4≤q)]
    have gap : m-1+1=m:=Nat.sub_add_cancel (by omega)
    have prod : (m-1)*(m+1)=p*q := by nlinarith only [gap,eq,congrArg (·*m) gap]
    obtain ⟨hl,hr⟩:=ordered_semiprime_pair_unique pp qp lt.le (by omega : m-1≤m+1) (by omega) prod
    omega
  · rintro rfl
    rw [show p*(p+2)+1=(p+1)^2 by ring,Nat.sqrt_eq']

/-- The high and low success regimes are distinguishable before testing a
single norm. The trace may be chosen from the input. -/
theorem public_gap (P : ℤ) {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p<q)
    (lo : 2^1023≤p) (hi : q<2^1024) (unit : P.natAbs.Coprime (p*q)) :
    (if (p*q+1).sqrt^2=p*q+1 then (valid P (p*q)).card<4*(passing P (p*q)).card
      else 24*(passing P (p*q)).card<(valid P (p*q)).card) := by
  have room : 2<2^1023 := by decide +kernel
  have classify:=twin_iff pp qp lt (room.trans_le lo)
  have bounds:=LucasNeighborRateGap.full_width P pp qp lt lo hi unit
  split
  · rename_i hit
    exact bounds.1 (classify.mp hit)
  · rename_i miss
    exact bounds.2 (fun h=>miss (classify.mpr h))

/-- A signed neighbor relation with cofactors u,v puts a square among only
two public integers for those cofactors. This implication also covers u=v. -/
theorem weighted_square {p q u v h : ℕ} {s t : ℤ}
    (sp : (p:ℤ)=2*h*u+s) (sq : (q:ℤ)=2*h*v+t)
    (signP : s=1 ∨ s= -1) (signQ : t=1 ∨ t= -1) :
    (u*q+v*p)^2=4*u*v*(p*q)+(u+v)^2 ∨
    ((u*q+v*p:ℕ):ℤ)^2=4*u*v*(p*q)+((u:ℤ)-v)^2 := by
  have delta : ((u*q+v*p:ℕ):ℤ)^2=4*(u:ℤ)*v*(p*q)+(u*t-v*s)^2 := by
    push_cast
    rw [sp,sq]
    ring
  rcases signP with rfl|rfl <;> rcases signQ with rfl|rfl
  · right
    simpa only [mul_one] using delta
  · left
    exact_mod_cast (delta.trans (by ring) : ((u*q+v*p:ℕ):ℤ)^2=4*(u:ℤ)*v*(p*q)+(u+v)^2)
  · left
    exact_mod_cast (delta.trans (by ring) : ((u*q+v*p:ℕ):ℤ)^2=4*(u:ℤ)*v*(p*q)+(u+v)^2)
  · right
    exact delta.trans (by ring)

theorem three_halves {p q : ℕ}
    (line : 2*q+5=3*p ∨ 2*q+1=3*p ∨ 2*q=3*p+1 ∨ 2*q=3*p+5) :
    (24*(p*q)+1).sqrt^2=24*(p*q)+1 ∨ (24*(p*q)+25).sqrt^2=24*(p*q)+25 := by
  have pos (c : ℕ) (h : 2*q+c=3*p ∨ 2*q=3*p+c) :
      (2*q+3*p)^2=24*(p*q)+c^2 := by
    rcases h with h|h <;> nlinarith only [congrArg (·^2) h,congrArg (·*(2*q)) h,congrArg (·*(3*p)) h]
  have test (c : ℕ) (h : 2*q+c=3*p ∨ 2*q=3*p+c) : (24*(p*q)+c^2).sqrt^2=24*(p*q)+c^2 := by
    rw [←pos c h,Nat.sqrt_eq']
  rcases line with h|h|h|h
  · exact Or.inr (test 5 (Or.inl h))
  · exact Or.inl (test 1 (Or.inl h))
  · exact Or.inl (test 1 (Or.inr h))
  · exact Or.inr (test 5 (Or.inr h))

end PrimeFactors.LucasRateSquareTests
