import PrimeFactors.OddPrefixFirstWrap

/-! # The exact differences between two supplied modular rows on an interval

Five integer variables and ten linear inequalities suffice at any positive
odd width. The integer points project bijectively to the distinguishing sites.
The dimension is independent of the width and interval length. -/

namespace PrimeFactors.OddPrefixDifferencePolytope

/-- All input coefficients are fixed while solving for a point. -/
structure Rows where
  d : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ

structure Point where
  j : ℤ
  qa : ℤ
  qb : ℤ
  qc : ℤ
  h : ℤ

def bit (d a b j : ℤ) := (j*a%d+j*b%d)%2

def offset (r : Rows) (j : ℤ) := (r.a+r.b-r.c-r.e)*j

def fourth (r : Rows) (z : Point) := 1-offset r z.j+z.qa+z.qb-z.qc+2*z.h

def strip (d x j q : ℤ) : Prop := 0≤j*x-d*q ∧ j*x-d*q≤d-1

/-- Two interval bounds plus four pairs of inclusive strip inequalities. -/
def feasible (r : Rows) (lo hi : ℤ) (z : Point) : Prop :=
  lo≤z.j ∧ z.j≤hi ∧ strip r.d r.a z.j z.qa ∧ strip r.d r.b z.j z.qb ∧
  strip r.d r.c z.j z.qc ∧ strip r.d r.e z.j (fourth r z)

/-- The only possible lattice point projecting to a specified site. -/
def lift (r : Rows) (j : ℤ) : Point :=
  let qa:=j*r.a/r.d
  let qb:=j*r.b/r.d
  let qc:=j*r.c/r.d
  let qe:=j*r.e/r.d
  ⟨j,qa,qb,qc,(offset r j-qa-qb+qc+qe-1)/2⟩

private theorem strip_iff {d : ℤ} (pos : 0<d) (x j q : ℤ) : strip d x j q ↔ j*x/d=q := by
  rw [Int.ediv_eq_iff_of_pos pos]
  unfold strip
  rw [Int.mul_comm q d]
  omega

private theorem odd_iff (r : Rows) (odd : Odd r.d) (j : ℤ) :
    bit r.d r.a r.b j≠bit r.d r.c r.e j ↔
      (offset r j-j*r.a/r.d-j*r.b/r.d+j*r.c/r.d+j*r.e/r.d)%2=1 := by
  let A:=j*r.a/r.d
  let B:=j*r.b/r.d
  let C:=j*r.c/r.d
  let E:=j*r.e/r.d
  let S:=offset r j-A-B+C+E
  obtain ⟨v,hv⟩:=odd
  let z:=v*(A+B-C-E)
  have eq : j*r.a%r.d+j*r.b%r.d-(j*r.c%r.d+j*r.e%r.d)=S-2*z := by
    have divs (x : ℤ) := Int.emod_add_ediv (j*x) r.d
    have correction := congrArg (fun x : ℤ => x*(A+B-C-E)) hv
    dsimp only [A,B,C,E] at correction
    dsimp only [S,z,offset,A,B,C,E]
    linear_combination divs r.a + divs r.b - divs r.c - divs r.e - correction
  change (j*r.a%r.d+j*r.b%r.d)%2≠(j*r.c%r.d+j*r.e%r.d)%2 ↔ S%2=1
  omega

theorem fiber (r : Rows) (pos : 0<r.d) (odd : Odd r.d) (lo hi : ℤ) (z : Point) :
    feasible r lo hi z ↔ lo≤z.j ∧ z.j≤hi ∧ bit r.d r.a r.b z.j≠bit r.d r.c r.e z.j ∧
      z=lift r z.j := by
  obtain ⟨j,qa,qb,qc,h⟩:=z
  simp only [feasible,strip_iff pos,odd_iff r odd,fourth,lift,Point.mk.injEq,true_and]
  constructor
  · rintro ⟨L,H,A,B,C,E⟩
    rw [A,B,C]
    omega
  · rintro ⟨L,H,parity,A,B,C,cell⟩
    rw [←A,←B,←C] at parity cell ⊢
    omega

/-- Lenstra feasibility or Barvinok counting can be applied to this fixed
five-dimensional polytope. This equivalence is the exact arithmetic reduction. -/
noncomputable def pointsEquiv (r : Rows) (pos : 0<r.d) (odd : Odd r.d) (lo hi : ℤ) :
    {z : Point // feasible r lo hi z} ≃
      {j : ℤ // lo≤j ∧ j≤hi ∧ bit r.d r.a r.b j≠bit r.d r.c r.e j} where
  toFun z:=⟨z.val.j,by
    obtain ⟨L,H,diff,_⟩:=(fiber r pos odd lo hi z.val).mp z.property
    exact ⟨L,H,diff⟩⟩
  invFun j:=⟨lift r j.val,(fiber r pos odd lo hi _).mpr ⟨j.property.1,j.property.2.1,j.property.2.2,rfl⟩⟩
  left_inv z:=Subtype.ext ((fiber r pos odd lo hi z.val).mp z.property).2.2.2.symm
  right_inv _:=rfl

theorem natural_row (d a b j : ℕ) :
    bit d a b j=(OddPrefixFirstWrap.raw d a b j:ℤ) := by
  unfold bit OddPrefixFirstWrap.raw
  push_cast
  rfl

end PrimeFactors.OddPrefixDifferencePolytope
