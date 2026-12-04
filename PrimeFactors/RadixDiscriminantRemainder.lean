import PrimeFactors.ReducibleRadixQuadratic

/-! # The remainder from a floored discriminant root

When the discriminant is nonnegative, rounding its larger root down leaves
a nonnegative product error smaller than the middle coefficient. A common
divisor larger than that error forces the exact square condition.
-/
namespace PrimeFactors.RadixDiscriminantRemainder

def upper (A S C : ℕ) := (S+(S^2-4*A*C).sqrt)/2
def lower (A S C : ℕ) := S-upper A S C
def remainder (A S C : ℕ) := upper A S C*lower A S C-A*C

private theorem sq_parity (n : ℕ) : n^2%2=n%2 := by
  rw [pow_two,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]

private theorem rounded {A S C : ℕ} (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C≤S^2) :
    let u := upper A S C
    let v := lower A S C
    let D := S^2-4*A*C
    let t := D.sqrt
    u+v=S ∧ A*C≤u*v ∧ remainder A S C<S ∧ (remainder A S C=0 ↔ t^2=D) := by
  let D := S^2-4*A*C
  let t := D.sqrt
  let u := upper A S C
  let v := lower A S C
  let R := remainder A S C
  change u+v=S ∧ A*C≤u*v ∧ R<S ∧ (R=0 ↔ t^2=D)
  have discr : S^2=D+4*(A*C) := by
    rw [←mul_assoc,Nat.sub_add_cancel nonneg]
  have lowSq : t^2 ≤ D := Nat.sqrt_le' _
  have highSq : D < (t+1)^2 := Nat.lt_succ_sqrt' _
  have ac := Nat.mul_pos ap cp
  have ts : t<S := by nlinarith
  have rounding : 2*u ≤ S+t ∧ S+t < 2*(u+1) := by
    change 2*((S+t)/2)≤S+t ∧ S+t<2*((S+t)/2+1)
    omega
  have uvSum : u+v=S := by change u+(S-u)=S; omega
  have exactParity (exactSq : t^2=D) : S%2=t%2 := by
    rw [←sq_parity S,←sq_parity t]
    omega
  have ordered : v≤u := by
    by_contra! h
    have z : t=0 := by omega
    have eq : t^2=D := by rw [z] at highSq ⊢; norm_num at highSq ⊢; omega
    have := exactParity eq
    omega
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le ordered
  have ht : h≤t := by omega
  have th : t≤h+1 := by omega
  have raw : A*C≤u*v := by
    have le := Nat.pow_le_pow_left ht 2
    rw [←uvSum,hh] at discr
    rw [hh]
    nlinarith
  have rEq : D=h^2+4*R := by
    have rr : R+A*C=u*v := Nat.sub_add_cancel raw
    rw [←uvSum,hh] at discr
    rw [hh] at rr
    nlinarith
  have fine : R≤h := by
    have le := Nat.pow_le_pow_left (show t+1≤h+2 by omega) 2
    nlinarith
  have vp : 0<v := by omega
  refine ⟨uvSum,raw,by omega,?_,?_⟩
  · intro z
    have sq : D=h^2 := by simpa [z] using rEq
    change D.sqrt^2=D
    rw [sq,Nat.sqrt_eq']
  · intro sq
    have parity := exactParity sq
    have eq : h=t := by omega
    rw [eq] at rEq
    omega

theorem bounds {A S C : ℕ} (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C≤S^2) :
    A*C≤upper A S C*lower A S C ∧ remainder A S C<S :=
  ⟨(rounded ap cp nonneg).2.1,(rounded ap cp nonneg).2.2.1⟩

theorem zero_iff {A S C : ℕ} (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C≤S^2) :
    remainder A S C=0 ↔ (S^2-4*A*C).sqrt^2 = S^2-4*A*C := (rounded ap cp nonneg).2.2.2

theorem identity {A S C : ℕ} (B : ℕ) (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C≤S^2) :
    (A*B+upper A S C)*(A*B+lower A S C) =
      A*(A*B^2+S*B+C)+remainder A S C := by
  have sum := (rounded ap cp nonneg).1
  have prod : remainder A S C+A*C=upper A S C*lower A S C := Nat.sub_add_cancel (bounds ap cp nonneg).1
  linear_combination A*B*sum + prod.symm

/-- The factor need only divide the candidate and the product. Primality
is unnecessary. -/
theorem square_of_common_divisor {A S C B N p : ℕ} (ap : 0<A) (cp : 0<C)
    (nonneg : 4*A*C≤S^2) (middle : S<B) (big : B≤p)
    (digits : N=A*B^2+S*B+C) (pn : p∣N) (candidate : p∣A*B+upper A S C) :
    (S^2-4*A*C).sqrt^2 = S^2-4*A*C := by
  have hit := dvd_mul_of_dvd_left candidate (A*B+lower A S C)
  rw [identity B ap cp nonneg,←digits] at hit
  have rem := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pn A)).mpr hit
  apply (zero_iff ap cp nonneg).mp
  by_contra! pos
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero pos) rem
  have := (bounds ap cp nonneg).2
  omega

end PrimeFactors.RadixDiscriminantRemainder
