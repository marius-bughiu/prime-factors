import PrimeFactors.ChebyshevTailBound

/-! A primality witness from a long chain of trace doublings ending at
minus two. At every odd prime divisor the lifted unit has exact order
2^(k+1), which divides either the predecessor or successor of that prime. -/
namespace PrimeFactors.TracePrimeCertificate

open Function ChebyshevOrbitShapeRealization TraceFoldedRight

private theorem map_iterates {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (k : ℕ) : f (step^[k] x)=step^[k] (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterate_succ_apply',step,map_sub,map_pow,map_ofNat,ih]

theorem local_order {l : ℕ} [Fact l.Prime] (large : 2<l) (x : ZMod l) {k : ℕ}
    (hit : step^[k] x = -2) : 2^(k+1)∣l-1 ∨ 2^(k+1)∣l+1 := by
  let f := algebraMap (ZMod l) (AlgebraicClosure (ZMod l))
  letI : Fact (2<l) := ⟨large⟩
  obtain ⟨z,lift,order⟩ := ChebyshevTailBound.lift_order x
  have observed : trace 1 (z^(2^k)) = (-2:AlgebraicClosure (ZMod l)) := by
    rw [←iterate_trace,←lift,←map_iterates f,hit]
    simp only [map_neg,map_ofNat]
  have minus : trace (1:(AlgebraicClosure (ZMod l))ˣ) (-1) = -2 := by simp [trace]; ring
  have pair := (trace_iff 1 (z^(2^k)) (-1)).mp (observed.trans minus.symm)
  have half : z^(2^k) = -1 := by
    apply Units.ext
    rcases mul_eq_zero.mp pair with eq | eq
    · exact sub_eq_zero.mp eq
    · simpa using sub_eq_zero.mp eq
  have different : (-1:(AlgebraicClosure (ZMod l))ˣ)≠1 := by
    intro same
    have eq := congrArg (fun u : (AlgebraicClosure (ZMod l))ˣ => (u:AlgebraicClosure (ZMod l))) same
    exact CharP.neg_one_ne_one (AlgebraicClosure (ZMod l)) l (by simpa using eq)
  have exact_order : orderOf z = 2^(k+1) := by
    apply orderOf_eq_prime_pow (p:=2)
    · rwa [half]
    · rw [pow_succ 2,pow_mul,half]
      simp
  rwa [exact_order] at order

/-- The witness seed is arbitrary. No assumption on how it was found is
needed, and verification never uses the unknown prime divisors. -/
theorem prime {n k : ℕ} (size : 1<n) (odd : Odd n) (large : n<(2^(k+1)-1)^2)
    (x : ZMod n) (hit : step^[k] x = -2) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨size,?_⟩
  intro m mm small dvd
  obtain ⟨l,lp,lm⟩ := Nat.exists_prime_and_dvd (show m≠1 by omega)
  letI : Fact l.Prime := ⟨lp⟩
  have ln := lm.trans dvd
  have lt : 2<l := by
    have := lp.two_le
    have := Nat.odd_iff.mp odd
    by_contra! h
    obtain rfl : l=2 := by omega
    have := Nat.mod_eq_zero_of_dvd ln
    omega
  let f := ZMod.castHom ln (ZMod l)
  have localHit : step^[k] (f x) = -2 := by rw [←map_iterates,hit,map_neg,map_ofNat]
  have low : 2^(k+1)-1 ≤ l := by
    rcases local_order lt (f x) localHit with lower|upper
    · have := Nat.le_of_dvd (show 0<l-1 by omega) lower; omega
    · have := Nat.le_of_dvd (show 0<l+1 by omega) upper; omega
  have bound := Nat.pow_le_pow_left (low.trans (Nat.le_of_dvd (by omega) lm)) 2
  have upper := Nat.le_sqrt.mp small
  exact (not_le_of_gt large) (bound.trans (by simpa only [pow_two] using upper))

/-- Take k trace doublings modulo n, always retaining a natural residue. -/
def residue (n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x%n
  | k+1, x => residue n k ((x*x+(n-2))%n)

theorem residue_cast {n : ℕ} (size : 1<n) (k x : ℕ) :
    ((residue n k x : ℕ) : ZMod n) = step^[k] (x:ZMod n) := by
  induction k generalizing x with
  | zero => exact ZMod.natCast_mod x n
  | succ k ih =>
    rw [residue,ih,iterate_succ_apply,ZMod.natCast_mod]
    congr 1
    rw [step,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show 2≤n by omega),ZMod.natCast_self]
    push_cast
    ring

/-- The kernel can decide all four arithmetic checks directly on a supplied witness. -/
def check (n k x : ℕ) : Bool := decide
  (1<n ∧ n%2=1 ∧ n<(2^(k+1)-1)^2 ∧ residue n k x=n-2)

theorem prime_of_check {n k x : ℕ} (ok : check n k x=true) : n.Prime := by
  obtain ⟨size,odd,large,hit⟩ := of_decide_eq_true ok
  apply prime size (Nat.odd_iff.mpr odd) large (x:ZMod n)
  rw [←residue_cast size,hit,Nat.cast_sub (show 2≤n by omega),ZMod.natCast_self]
  simp

/-- The strict size cutoff matters: the same final trace occurs modulo
9 at equality. Even 6 also reaches its target trace from zero. -/
theorem control : check 97 3 4=true ∧ check 97 3 1=false ∧
    residue 9 1 0=9-2 ∧ check 9 1 0=false ∧ residue 6 1 0=6-2 ∧ check 6 1 0=false := by
  decide +kernel

end PrimeFactors.TracePrimeCertificate
