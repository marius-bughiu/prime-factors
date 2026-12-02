import PrimeFactors.CyclicReciprocalChordMass

/-! # Exact variance of the signed Jacobi prefix for a semiprime

Removing the frequencies divisible by either prime from the reciprocal-chord
mass yields the Jordan-totient factor (p²−1)(q²−1). -/

namespace PrimeFactors.JacobiPrefixVariance

open Finset JacobiPrefixMeanSquare CyclicReciprocalChordMass JacobiPrefixFourierBudget
open scoped Classical

private theorem scale {n m : ℕ} [NeZero n] [NeZero (m*n)] (mp : 0<m) (k : ℕ) :
    chordWeight ((m*k:ℕ):ZMod (m*n))=chordWeight (k:ZMod n) := by
  have coeff : ZMod.stdAddChar (-((m*k:ℕ):ZMod (m*n)))=ZMod.stdAddChar (-(k:ZMod n)) := by
    rw [show -(↑(m*k):ZMod (m*n))=((-((m*k:ℕ):ℤ):ℤ):ZMod (m*n)) by push_cast; rfl,
      show -(↑k:ZMod n)=((-(k:ℤ):ℤ):ZMod n) by push_cast; rfl,ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]
    congr 1; push_cast
    have m0 : (m:ℂ)≠0:=by exact_mod_cast mp.ne'
    have n0 : (n:ℂ)≠0:=by exact_mod_cast NeZero.ne n
    field_simp [m0,n0]; ring
  simp only [chordWeight,coeff]

private theorem multiples (p q : ℕ) [NeZero q] [NeZero (p*q)] (pp : 0<p) :
    ∑i∈(range (p*q)).filter (fun k=>p∣k),chordWeight (i:ZMod (p*q))=
      ∑i∈range q,chordWeight (i:ZMod q) := by
  have sets : (range (p*q)).filter (fun k=>p∣k)=(range q).image (fun j=>p*j) := by
    ext x; constructor
    · intro h; obtain ⟨le,⟨j,rfl⟩⟩:=mem_filter.mp h
      exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_left (mem_range.mp le)),rfl⟩
    · intro h; obtain ⟨j,hj,rfl⟩:=mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) pp),dvd_mul_right ..⟩
  rw [sets,sum_image (fun _ _ _ _ eq=>Nat.eq_of_mul_eq_mul_left pp eq)]
  exact sum_congr rfl (fun k _=>scale pp k)

private theorem multiples_as {d p q : ℕ} [NeZero d] [NeZero q] (sz : d=p*q) (pp : 0<p) :
    ∑i∈(range d).filter (fun k=>p∣k),chordWeight (i:ZMod d)=
      ∑i∈range q,chordWeight (i:ZMod q) := by
  subst d; exact multiples p q pp

private theorem full (n : ℕ) [NeZero n] :
    12*∑i∈range n,chordWeight (i:ZMod n)=(n:ℝ)^2-1 := by
  have h:=total (N:=n)
  have t:=sum_val (N:=n) (fun i=>chordWeight (i:ZMod n))
  simp only [ZMod.natCast_zmod_val] at t
  rwa [←t]

/-- Sum of the reciprocal squared chords on the unit frequencies. -/
theorem unit_mass {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)] (ne : p≠q) :
    12*∑k : ZMod (p*q), (if IsUnit k then chordWeight k else 0)=((p:ℝ)^2-1)*((q:ℝ)^2-1) := by
  classical
  let rho (k : ℕ):=chordWeight (k:ZMod (p*q))
  let C:=range (p*q)
  let A:=C.filter (fun k=>p∣k)
  let B:=C.filter (fun k=>q∣k)
  let U:=C.filter (fun k=>k.Coprime (p*q))
  have transfer:=sum_val (N:=p*q) (fun i=>if IsUnit (i:ZMod (p*q)) then chordWeight (i:ZMod (p*q)) else 0)
  simp only [ZMod.natCast_zmod_val,ZMod.isUnit_iff_coprime] at transfer
  rw [transfer,←sum_filter]
  change 12*∑k∈U,rho k=_
  have split : U∪(A∪B)=C := by
    ext x
    have cp : x.Coprime p ↔ ¬p∣x:=Nat.coprime_comm.trans hp.out.coprime_iff_not_dvd
    have cq : x.Coprime q ↔ ¬q∣x:=Nat.coprime_comm.trans hq.out.coprime_iff_not_dvd
    simp only [U,A,B,mem_union,mem_filter,Nat.coprime_mul_iff_right,cp,cq]; tauto
  have sep : Disjoint U (A∪B):=by
    apply disjoint_left.mpr; intro x hx inAB
    have pairs:=Nat.coprime_mul_iff_right.mp (mem_filter.mp hx).2
    rcases mem_union.mp inAB with a|b
    · exact (hp.out.coprime_iff_not_dvd.mp pairs.1.symm) (mem_filter.mp a).2
    · exact (hq.out.coprime_iff_not_dvd.mp pairs.2.symm) (mem_filter.mp b).2
  have both : ∑k∈A∩B,rho k=0:=by
    apply sum_eq_zero; intro k hk
    obtain ⟨a,b⟩:=mem_inter.mp hk
    have large:=((Nat.coprime_primes hp.out hq.out).mpr ne).mul_dvd_of_dvd_of_dvd (mem_filter.mp a).2 (mem_filter.mp b).2
    have low:=mem_range.mp (mem_filter.mp a).1
    have zero : k=0:=by by_contra z; exact (not_le_of_gt low) (Nat.le_of_dvd (Nat.pos_of_ne_zero z) large)
    simp [rho,zero,chordWeight]
  have add:=sum_union_inter (s₁:=A) (s₂:=B) (f:=rho)
  rw [both,add_zero] at add
  have eq:=sum_union (f:=rho) sep
  rw [split,add] at eq
  have left : ∑k∈A,rho k=∑i∈range q,chordWeight (i:ZMod q):=multiples p q hp.out.pos
  have right : ∑k∈B,rho k=∑i∈range p,chordWeight (i:ZMod p):=by
    change ∑k∈(range (p*q)).filter (fun k=>q∣k),chordWeight (k:ZMod (p*q))=_
    exact multiples_as (Nat.mul_comm p q) hq.out.pos
  rw [left,right] at eq
  have base : 12*∑k∈C,rho k=((p*q:ℕ):ℝ)^2-1:=full (p*q)
  push_cast at base
  nlinarith only [base,full p,full q,eq]

/-- The DC projection really is the mean of the input; unnormalized DFT
and inverse DFT conventions are explicit. -/
theorem projection_zero {N : ℕ} [NeZero N] (S : ZMod N→ℂ) (x : ZMod N) :
    projection S {0} x=(N:ℂ)⁻¹*∑y,S y := by
  simp [projection,ZMod.invDFT_apply,smul_eq_mul,ZMod.dft_apply_zero]

/-- The variance is the mean squared distance from the *ordinary* prefix
mean. The left has twelve times the endpoint-summed error, i.e. 12N times
that variance. -/
theorem variance {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ne : p≠q) (op : p≠2) (oq : q≠2) :
    let S:=ordinary (p*q)
    let avg:=((p*q:ℕ):ℂ)⁻¹*∑y,S y
    12*(∑x,‖S x-avg‖^2)=((p:ℝ)^2-1)*((q:ℝ)^2-1) := by
  let S:=ordinary (p*q)
  have eq:=exact_tail ne op oq ({0}:Finset (ZMod (p*q))) (mem_singleton_self _)
  simp only [projection_zero] at eq
  dsimp only
  rw [eq]
  rw [←unit_mass ne]
  congr 1
  rw [sum_filter]
  rw [←sum_add_sum_compl ({0}:Finset (ZMod (p*q))) (fun k=>if IsUnit k then chordWeight k else 0)]
  simp [chordWeight]

/-- The scalar also determines the positive factor sum through an exact
quadratic identity, conditional on acquiring its full precision. -/
theorem sum_identity (p q : ℕ) :
    ((p:ℝ)^2-1)*((q:ℝ)^2-1)=((p:ℝ)*q+1)^2-((p:ℝ)+q)^2 := by ring

end PrimeFactors.JacobiPrefixVariance
