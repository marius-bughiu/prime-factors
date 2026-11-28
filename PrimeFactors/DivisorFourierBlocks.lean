import PrimeFactors.DivisorFourierSupport

/-!
# Exact arithmetic for a row of the finite Fourier sum

The symmetric proper-divisor support has one row for each integer from 2 to
the square root of the degree bound. In a fixed row, exponents repeat modulo
the grid period. A triangular sum gives their combined weight, even if the
cosine table was rounded independently at each grid node. The geometric
identity at the end concerns exact complex powers.
-/

namespace PrimeFactors.DivisorFourierBlocks
open Finset

/-- The gcd-reduced period always preserves the product exponent modulo M. -/
theorem period_dvd (a M : ℕ) : M ∣ a*(M/(a.gcd M)) := by
  let g := a.gcd M
  have af : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a M)
  have mf : M/g*g=M := Nat.div_mul_cancel (Nat.gcd_dvd_right a M)
  refine ⟨a/g,?_⟩
  change a*(M/g)=M*(a/g)
  calc a*(M/g) = (a/g*g)*(M/g) := by rw [af]
       _ = (M/g*g)*(a/g) := by ring
       _ = _ := by rw [mf]

theorem residue (a b j M r s : ℕ) (period : M∣a*r) :
    (a*(b+j*r)+s)%M=(a*b+s)%M := by
  obtain ⟨h,mul⟩ := period
  rw [show a*(b+j*r)+s=(a*b+s)+(a*r)*j by ring,mul,
    Nat.mul_assoc,Nat.add_mul_mod_self_left]

/-- Pair each off-diagonal term with its transpose. This works for any finite
swap-invariant support and any table of values at product indices. -/
theorem fold {R : Type*} [CommSemiring R] (S : Finset (ℕ×ℕ)) (symm : ∀ p∈S, p.swap∈S) (V : ℕ→R) :
    ∑ p∈S,(p.1:R)*V (p.1*p.2) =
      (∑ p∈S.filter (fun p => p.1=p.2),(p.1:R)*V (p.1*p.2)) +
      ∑ p∈S.filter (fun p => p.1<p.2),((p.1:R)+p.2)*V (p.1*p.2) := by
  let diag := S.filter fun p => p.1=p.2
  let off := S.filter fun p => p.1≠p.2
  let up := S.filter fun p => p.1<p.2
  let down := S.filter fun p => p.2<p.1
  let F (p : ℕ×ℕ) := (p.1:R)*V (p.1*p.2)
  have cut := S.sum_filter_add_sum_filter_not (fun p => p.1=p.2) F
  have cut2 := off.sum_filter_add_sum_filter_not (fun p => p.1<p.2) F
  have above : off.filter (fun p => p.1<p.2)=up := by
    ext p; simp [off,up]; omega
  have below : off.filter (fun p => ¬p.1<p.2)=down := by
    ext p
    simp only [off,down,mem_filter]
    constructor
    · rintro ⟨⟨hm,ne⟩,h⟩; exact ⟨hm,by omega⟩
    · rintro ⟨hm,h⟩; exact ⟨⟨hm,by omega⟩,by omega⟩
  rw [above,below] at cut2
  have swap : ∑ p∈down,F p=∑ p∈up,(p.2:R)*V (p.1*p.2) := by
    refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hm,hlt⟩ := mem_filter.mp hp
      apply mem_filter.mpr
      exact ⟨symm p hm,hlt⟩
    · intro p hp
      obtain ⟨hm,hlt⟩ := mem_filter.mp hp
      apply mem_filter.mpr
      exact ⟨symm p hm,hlt⟩
    · simp
    · simp
    · intro p _; simp [F,mul_comm (p.1) p.2]
  change (∑ p∈diag,F p)+(∑ p∈off,F p)=_ at cut
  change (∑ p∈S,F p)=(∑ p∈diag,F p)+∑ p∈up,_
  rw [←cut,←cut2,swap,←sum_add_distrib]
  apply congrArg (fun t => (∑ p∈diag,F p)+t)
  apply sum_congr rfl
  intro p _; dsimp only [F]; ring

/-- Apply the swap identity directly to the repository's proper-divisor polynomial. -/
theorem grid_fold (N m : ℕ) (z : ℂ) :
    DivisorAliasInterval.gridPolynomial N m z =
    (∑ p∈(DivisorFourierSupport.support (m*N)).filter (fun p => p.1=p.2),(p.1:ℂ)*z^(p.1*p.2)) +
      ∑ p∈(DivisorFourierSupport.support (m*N)).filter (fun p => p.1<p.2),
        ((p.1:ℂ)+p.2)*z^(p.1*p.2) := by
  rw [DivisorFourierSupport.grid_support]
  apply fold _ _ (fun e => z^e)
  intro p hp
  obtain ⟨pl,ql,upper⟩ := DivisorFourierSupport.mem_support.mp hp
  exact DivisorFourierSupport.mem_support.mpr ⟨ql,pl,(Nat.mul_comm ..) ▸ upper⟩

/-- Exact domain of each off-diagonal row and its square-root cap. -/
theorem upper_domain {x : ℕ×ℕ} {D : ℕ} :
    x∈(DivisorFourierSupport.support D).filter (fun p => p.1<p.2) ↔
      2≤x.1 ∧ x.1≤D.sqrt ∧ x.1<x.2 ∧ x.2≤D/x.1 := by
  rw [mem_filter,DivisorFourierSupport.mem_support]
  constructor
  · rintro ⟨⟨ap,_,mul⟩,lt⟩
    refine ⟨ap,Nat.le_sqrt.mpr ((Nat.mul_le_mul_left _ lt.le).trans mul),lt,?_⟩
    exact (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_comm ..) ▸ mul)
  · rintro ⟨ap,_,lt,div⟩
    exact ⟨⟨ap,by omega,(Nat.mul_comm ..) ▸ (Nat.le_div_iff_mul_le (by omega)).mp div⟩,lt⟩

/-- Any fixed scalar target residue retains at most one class of partners mod the reduced period. -/
theorem same_class {M a b c s v : ℕ} (mp : 0<M)
    (hb : (a*b+s)%M=v) (hc : (a*c+s)%M=v) :
    b%(M/a.gcd M)=c%(M/a.gcd M) := by
  have e : a*b+s ≡ a*c+s [MOD M] := hb.trans hc.symm
  simpa only [Nat.gcd_comm M a] using (e.add_right_cancel' s).cancel_left_div_gcd mp

/-- Exact length of the arithmetic progression u,u+r,... below n, for u<n. -/
def count (n r u : ℕ) := 1+(n-1-u)/r

private theorem fiber {r n u : ℕ} (rp : 0<r) (ur : u<r) (un : u<n) :
    (range n).filter (fun t => t%r=u)=(range (count n r u)).image (fun j => u+j*r) := by
  ext t
  constructor
  · rintro h
    obtain ⟨inside,rem⟩ := mem_filter.mp h
    have tn := mem_range.mp inside
    have repr : u+(t/r)*r=t := by
      have w := Nat.mod_add_div t r; rwa [rem,Nat.mul_comm r] at w
    apply mem_image.mpr
    refine ⟨t/r,mem_range.mpr ?_,repr⟩
    have div := (Nat.le_div_iff_mul_le rp).mpr (show t/r*r≤n-1-u by omega)
    dsimp only [count]; omega
  · rintro h
    obtain ⟨j,jm,rfl⟩ := mem_image.mp h
    have jmax : j≤(n-1-u)/r := by have jj := mem_range.mp jm; unfold count at jj; omega
    have nmax := (Nat.le_div_iff_mul_le rp).mp jmax
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ur]⟩

/-- One folded row as a sum over at most min(n,r) residue updates.
V may be an exact complex-phase projection or an independently rounded real table. -/
theorem row_sum (a b n M r s : ℕ) (rp : 0<r) (period : M∣a*r) (V : ℕ→ℝ) :
    (∑ t∈range n, ((a+b+t:ℕ):ℝ)*V ((a*(b+t)+s)%M)) =
      ∑ u∈range (min r n),
        (((count n r u)*(a+b+u)+r*((count n r u)*((count n r u)-1)/2):ℕ):ℝ)*
          V ((a*(b+u)+s)%M) := by
  have maps : ∀ t∈range n, t%r∈range (min r n) := by
    intro t tm
    exact mem_range.mpr (lt_min (Nat.mod_lt _ rp) ((Nat.mod_le ..).trans_lt (mem_range.mp tm)))
  rw [←sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro u um
  have ⟨ur,un⟩ := lt_min_iff.mp (mem_range.mp um)
  rw [fiber rp ur un,sum_image (by
    intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_right rp (Nat.add_left_cancel he))]
  let k := count n r u
  have same (j : ℕ) : (a*(b+(u+j*r))+s)%M=(a*(b+u)+s)%M := by
    simpa only [Nat.add_assoc] using residue a (b+u) j M r s period
  simp_rw [same]
  rw [←sum_mul]
  congr 1
  norm_cast
  calc
    (∑ j∈range k,(a+b+(u+j*r))) = ∑ j∈range k,((a+b+u)+j*r) := by
      simp only [Nat.add_assoc]
    _ = _ := by rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←sum_mul,sum_range_id]; simp only [Nat.cast_id]; dsimp only [k]; ring

/-- If the complete grid uses modulus N=pq and p is the smaller prime,
the fixed-coordinate loop through sqrt(mN) includes the revealing gcd at a=p. -/
theorem full_grid_visits_factor {p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (mp : 0<m) :
    p∈Icc 2 (m*(p*q)).sqrt ∧ p.gcd (p*q)=p ∧ 1<p ∧ p<p*q := by
  refine ⟨mem_Icc.mpr ⟨hp.two_le,Nat.le_sqrt.mpr ?_⟩,Nat.gcd_eq_left (dvd_mul_right ..),hp.one_lt,?_⟩
  · exact (Nat.mul_le_mul_left _ lt.le).trans (by simpa using Nat.mul_le_mul_right (p*q) mp)
  · simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos

/-- The floor endpoints are all distinct through the short side of the hyperbola.
So equal-floor-quotient grouping cannot coalesce consecutive folded rows. -/
theorem floor_drops {a D : ℕ} (ap : 0<a) (within : a+1≤D.sqrt) :
    D/(a+1)<D/a := by
  let q := D/(a+1)
  have low : a+1≤q := (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_sqrt.mp within)
  have bound : q*(a+1)≤D := Nat.div_mul_le_self D (a+1)
  show q+1≤D/a
  apply (Nat.le_div_iff_mul_le ap).mpr
  exact (show (q+1)*a≤q*(a+1) by nlinarith).trans bound

/-- The second row alone occupies every full-grid residue on the degree-4N toy family. -/
theorem row_two_full {N : ℕ} (odd : Odd N) (size : 2≤N) :
    min (N/(Nat.gcd 2 N)) (4*N/2-2) = N := by
  rw [odd.coprime_two_left.gcd_eq_one,Nat.div_one]
  omega

/-- A folded off-diagonal row uses a bounded number of field operations when
its root powers are available. The polynomial identity also holds at z=1. -/
theorem weighted_geometric (a z : ℂ) (k : ℕ) :
    (1-z)^2 * (∑ j∈range k,(a+j)*z^j) =
      a+(1-a)*z-(a+k)*z^k+(a+k-1)*z^(k+1) := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    rw [pow_succ z (k+1),pow_succ z k]
    ring

end PrimeFactors.DivisorFourierBlocks
