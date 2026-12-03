import PrimeFactors.VariableLucasRank
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Minpoly

/-! # Integer zeros of a variable Lucas sequence

For nonzero integral P and Q, a positive-index term vanishes precisely
for the three ratios P²/Q=1,2,3. A repeated characteristic root
instead gives the nonzero term j(P/2)^(j−1). -/
namespace PrimeFactors.VariableLucasDegeneracy

open CyclotomicPascal VariableLucasRank

/-- Rational traces of a root of unity and its inverse are integers of
absolute value at most two. The order need not be known or minimal. -/
theorem integral_trace {w : ℂ} {j : ℕ} (jp : 0<j) (root : w^j=1)
    {x : ℚ} (trace : (x:ℂ)=w+w⁻¹) : ∃ z : ℤ, (z:ℚ)=x ∧ |z|≤2 := by
  have intW : IsIntegral ℤ w := IsIntegral.of_pow jp (by rw [root];exact isIntegral_one)
  have intInv : IsIntegral ℤ w⁻¹ := IsIntegral.of_pow jp (by rw [inv_pow,root,inv_one];exact isIntegral_one)
  have cx : IsIntegral ℤ (algebraMap ℚ ℂ x) := by change IsIntegral ℤ (x:ℂ); rw [trace];exact intW.add intInv
  have rx : IsIntegral ℤ x := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp cx
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨z,hz⟩:=IsIntegrallyClosed.algebraMap_eq_of_integral rx
  change (z:ℚ)=x at hz
  have eq : (z:ℂ)=w+w⁻¹ := by exact_mod_cast hz ▸ trace
  have norm := norm_add_le w w⁻¹
  rw [←eq,Complex.norm_intCast,norm_inv,Complex.norm_eq_one_of_pow_eq_one root jp.ne',inv_one] at norm
  refine ⟨z,hz,?_⟩
  exact_mod_cast norm

/-- Away from a repeated root, a positive-index zero forces a rational
integer trace in the interior of the interval [−2,2]. -/
theorem zero_cases {P Q : ℤ} (pn : P≠0) (qn : Q≠0) (dn : discriminant P Q≠0)
    {j : ℕ} (jp : 0<j) (zero : lucasU P Q j=0) :
    P^2=Q ∨ P^2=2*Q ∨ P^2=3*Q := by
  obtain ⟨s,hs⟩:=IsAlgClosed.exists_pow_nat_eq ((discriminant P Q:ℤ):ℂ) (by decide : 0<2)
  have sq : s^2=(P:ℂ)^2-4*(Q:ℂ) := by simpa only [discriminant,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_ofNat] using hs
  let u := ((P:ℂ)+s)/2
  let v := ((P:ℂ)-s)/2
  have tr : (P:ℂ)=u+v := by dsimp [u,v];ring
  have nm : u*v=(Q:ℂ) := by dsimp [u,v];linear_combination -sq/4
  have nz := mul_ne_zero_iff.mp (nm ▸ (by exact_mod_cast qn : (Q:ℂ)≠0) : u*v≠0)
  have hz:=lucasU_identity u v tr nm.symm j
  rw [zero,Int.cast_zero,mul_zero] at hz
  have root : (u/v)^j=1 := by rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ nz.2)];exact sub_eq_zero.mp hz.symm
  let x : ℚ:=(P:ℚ)^2/Q-2
  have trace : (x:ℂ)=u/v+(u/v)⁻¹ := by
    dsimp only [x];push_cast
    rw [tr,←nm,inv_div]
    field_simp [nz.1,nz.2];ring
  obtain ⟨z,hz,range⟩:=integral_trace jp root trace
  have val : P^2=(z+2)*Q := by
    have qpos : (Q:ℚ)≠0:=by exact_mod_cast qn
    have e : (P:ℚ)^2=((z:ℚ)+2)*Q := by
      dsimp only [x] at hz
      field_simp [qpos] at hz
      linear_combination -hz
    exact_mod_cast e
  obtain ⟨lower,upper⟩:=abs_le.mp range
  interval_cases z <;> norm_num at val
  · exact (pn val).elim
  · exact Or.inl val
  · exact Or.inr (Or.inl val)
  · exact Or.inr (Or.inr val)
  · exact (dn (sub_eq_zero.mpr val)).elim

/-- The repeated-root term, with all denominators cleared. -/
theorem repeated (P Q : ℤ) (same : P^2=4*Q) (n : ℕ) :
    2^n*lucasU P Q (n+1)=((n:ℤ)+1)*P^n := by
  induction n using Nat.twoStepInduction with
  | zero=>simp [lucasU]
  | one=>simp [lucasU]
  | more n h₀ h₁=>
    change 2^(n+2)*(P*lucasU P Q (n+2)-Q*lucasU P Q (n+1))=_
    push_cast at h₁ ⊢
    simp only [pow_succ] at h₁ ⊢
    linear_combination (2*P)*h₁-(4*Q)*h₀+((n:ℤ)+1)*P^n*same

/-- Nonzero signed parameters outside the three root-of-unity families
give a nonzero Lucas term at every positive index. -/
theorem nonzero {P Q : ℤ} (pn : P≠0) (qn : Q≠0)
    (one : P^2≠Q) (two : P^2≠2*Q) (three : P^2≠3*Q) {j : ℕ} (jp : 0<j) : term P Q j≠0 := by
  intro z
  have hz : lucasU P Q j=0 := Int.natAbs_eq_zero.mp z
  by_cases same : P^2=4*Q
  · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
    have h:=repeated P Q same n
    rw [hz,mul_zero] at h
    exact (mul_ne_zero (by positivity : (n:ℤ)+1≠0) (pow_ne_zero _ pn)) h.symm
  · rcases zero_cases pn qn (sub_ne_zero.mpr same) jp hz with h|h|h
    · exact one h
    · exact two h
    · exact three h

/-- The converse uses the fixed indices 3, 4 and 6 respectively. -/
theorem zero_witnesses (P Q : ℤ) :
    (P^2=Q → term P Q 3=0) ∧ (P^2=2*Q → term P Q 4=0) ∧ (P^2=3*Q → term P Q 6=0) := by
  have h3 : lucasU P Q 3=P^2-Q := by simp [lucasU];ring
  have h4 : lucasU P Q 4=P*(P^2-2*Q) := by simp [lucasU];ring
  have h6 : lucasU P Q 6=P*(P^2-Q)*(P^2-3*Q) := by simp [lucasU];ring
  exact ⟨fun h=>by simp [term,h3,h],fun h=>by simp [term,h4,h],fun h=>by simp [term,h6,h]⟩

private theorem zero_norm (P : ℤ) (n : ℕ) : lucasU P 0 (n+1)=P^n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change P*lucasU P 0 (n+1)-0*lucasU P 0 n=P^(n+1)
    rw [ih,pow_succ];ring

/-- Complete classification for all signed integer parameters, including
Q=0 and the repeated characteristic root. -/
theorem exists_zero_iff (P Q : ℤ) :
    (∃ j : ℕ, 0<j ∧ term P Q j=0) ↔ P=0 ∨ P^2=Q ∨ P^2=2*Q ∨ P^2=3*Q := by
  constructor
  · rintro ⟨j,jp,h⟩
    by_contra! no
    obtain ⟨pn,one,two,three⟩:=no
    by_cases qz : Q=0
    · subst Q
      obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
      exact (pow_ne_zero n pn) (by simpa only [term,zero_norm,Int.natAbs_eq_zero] using h)
    · exact nonzero pn qz one two three jp h
  · rintro (rfl|one|two|three)
    · exact ⟨2,by decide,by simp [term,lucasU]⟩
    · exact ⟨3,by decide,(zero_witnesses P Q).1 one⟩
    · exact ⟨4,by decide,(zero_witnesses P Q).2.1 two⟩
    · exact ⟨6,by decide,(zero_witnesses P Q).2.2 three⟩

/-- Weight one on the trace and weight two on the norm. -/
theorem rescale (c P Q : ℤ) (n : ℕ) :
    lucasU (c*P) (c^2*Q) (n+1)=c^n*lucasU P Q (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero=>simp [lucasU]
  | one=>simp [lucasU]
  | more n h₀ h₁=>
    change (c*P)*lucasU (c*P) (c^2*Q) (n+2)-(c^2*Q)*lucasU (c*P) (c^2*Q) (n+1)=
      c^(n+2)*(P*lucasU P Q (n+2)-Q*lucasU P Q (n+1))
    rw [h₁,h₀];simp only [pow_succ];ring

/-- A scaling unit leaves both the product's Jacobi index and the entire
scalar divisibility predicate unchanged, with no factorization assumptions. -/
theorem rescale_index_and_terms (c P Q : ℤ) (N : ℕ) (unit : c.gcd N=1) :
    index (discriminant (c*P) (c^2*Q)) N=index (discriminant P Q) N ∧
      ∀ j,N∣term (c*P) (c^2*Q) j ↔ N∣term P Q j := by
  have D : discriminant (c*P) (c^2*Q)=c^2*discriminant P Q := by unfold discriminant;ring
  have cop : N.Coprime c.natAbs := by
    apply Nat.Coprime.symm;simpa only [Nat.Coprime,Int.gcd_eq_natAbs,Int.natAbs_natCast] using unit
  constructor
  · rw [D,index,index,jacobiSym.mul_left,jacobiSym.sq_one' unit,one_mul]
  · intro j;cases j with
    | zero=>rfl
    | succ n=>
      change N∣(lucasU (c*P) (c^2*Q) (n+1)).natAbs ↔ N∣(lucasU P Q (n+1)).natAbs
      rw [rescale,Int.natAbs_mul,Int.natAbs_pow,(cop.pow_right n).dvd_mul_left]

end PrimeFactors.VariableLucasDegeneracy
