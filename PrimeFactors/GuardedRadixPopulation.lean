import PrimeFactors.CarryFreeRadixProduct
import PrimeFactors.CarryFreeRadixPopulation
import PrimeFactors.ReducibleRadixQuadratic

/-! # Exact acceptance event for the square-guarded radix reader

For a product of two odd primes, a nonnegative square discriminant with
positive high and low coefficients forces the two prime factors to have
carry-free blocks at the same radix. -/
namespace PrimeFactors.GuardedRadixPopulation

open CarryFreeRadixProduct Finset
open private PrimeFactors.CarryFreeRadixPopulation.low_pos from PrimeFactors.CarryFreeRadixPopulation
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- Reject negative discriminants before taking natural-number subtraction. -/
abbrev Guard (B N : ℕ) : Prop :=
  let A := high B N
  let S := middle B N
  let C := low B N
  0 < A ∧ 0 < C ∧ 4*A*C ≤ S^2 ∧ (S^2-4*A*C).sqrt^2 = S^2-4*A*C

def guardedRead (B N : ℕ) : Option ℕ :=
  if Guard B N then some (readout B N) else none

/-- A fixed radix with positive leading blocks and both carry bounds. -/
def AdmitsAt (B p q : ℕ) : Prop := ∃ a b c d : ℕ,
  0<a ∧ 0<c ∧ p=a*B+b ∧ q=c*B+d ∧ b*d<B ∧ a*d+b*c<B

private theorem reassemble (B N : ℕ) :
    B*(B*high B N+middle B N)+low B N = N := by
  rw [high, middle, low, pow_two, ← Nat.div_div_eq_div_mul, Nat.div_add_mod, Nat.div_add_mod]

private theorem factors_agree {x y p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 1<x) (hy : 1<y) (eq : x*y=p*q) : (x=p ∧ y=q) ∨ (y=p ∧ x=q) := by
  have recover {t u : ℕ} (hu : 1<u) (prod : t*u=p*q) (dvd : p∣t) : t=p ∧ u=q := by
    obtain ⟨v, rfl⟩ := dvd
    have piece : v*u=q := Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [← Nat.mul_assoc])
    have prime : (v*u).Prime := piece.symm ▸ hq
    rcases Nat.prime_mul_iff.mp prime with ⟨_,b⟩ | ⟨_,rfl⟩
    · omega
    · exact ⟨Nat.mul_one p, by simpa only [Nat.one_mul] using piece⟩
  have dvd : p∣x*y := eq ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp dvd with h|h
  · exact Or.inl (recover hy eq h)
  · exact Or.inr (recover hx (by rwa [Nat.mul_comm y x]) h)

private theorem from_guard {B p q : ℕ} (hp : p.Prime) (hq : q.Prime) (bp : 0<B)
    (pass : Guard B (p*q)) : AdmitsAt B p q := by
  obtain ⟨ap,cp,nonneg,square⟩ := pass
  obtain ⟨a,b,c,d,ha,hb,hc,hd,A,S,C⟩ :=
    ReducibleRadixQuadratic.of_square ap cp nonneg square
  have lowBound : b*d<B := C ▸ Nat.mod_lt _ bp
  have middleBound : a*d+b*c<B := S ▸ Nat.mod_lt _ bp
  have prod : (a*B+b)*(c*B+d)=p*q := by
    have expansion := reassemble B (p*q)
    rw [A,S,C] at expansion
    calc
      _ = B*(B*(a*c)+(a*d+b*c))+b*d := by ring
      _ = _ := expansion
  obtain ⟨pe,qe⟩ | ⟨pe,qe⟩ := factors_agree hp hq
    (by have := Nat.mul_pos ha bp; omega) (by have := Nat.mul_pos hc bp; omega) prod
  · exact ⟨a,b,c,d,ha,hc,pe.symm,qe.symm,lowBound,middleBound⟩
  · exact ⟨c,d,a,b,hc,ha,pe.symm,qe.symm,by simpa only [Nat.mul_comm d b] using lowBound,
      by simpa only [Nat.mul_comm c b, Nat.mul_comm d a, Nat.add_comm (b*c)] using middleBound⟩

/-- The product-only square test is equivalent to an exact carry-free
representation of the actual primes at this particular binary width. -/
theorem guard_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 2<p) (ql : 2<q) (kp : 0<k) : Guard (2^k) (p*q) ↔ AdmitsAt (2^k) p q := by
  refine ⟨from_guard hp hq (Nat.two_pow_pos _),?_⟩
  rintro ⟨a,b,c,d,ap,cp,pe,qe,l,m⟩
  have bp := PrimeFactors.CarryFreeRadixPopulation.low_pos hp pl kp pe
  have dp := PrimeFactors.CarryFreeRadixPopulation.low_pos hq ql kp qe
  have prod : p*q = (a*2^k+b)*(c*2^k+d) := by rw [pe,qe]
  obtain ⟨A,S,C⟩ := digits prod l m
  have highPos := A.symm ▸ Nat.mul_pos ap cp
  have lowPos := C.symm ▸ Nat.mul_pos bp dp
  exact ⟨highPos,lowPos,(ReducibleRadixQuadratic.square_iff highPos lowPos).mpr
    ⟨a,b,c,d,ap,bp,cp,dp,A,S,C⟩⟩

/-- At an odd semiprime the guarded reader returns a prime exactly when the
fixed radix admits the specified blocks. -/
theorem success_iff {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 2<p) (ql : 2<q) (kp : 0<k) :
    (guardedRead (2^k) (p*q)=some p ∨ guardedRead (2^k) (p*q)=some q) ↔
      AdmitsAt (2^k) p q := by
  by_cases pass : Guard (2^k) (p*q)
  · have admits := (guard_iff hp hq pl ql kp).mp pass
    obtain ⟨a,b,c,d,ha,hc,pe,qe,l,m⟩ := admits
    have leading {x u v : ℕ} (eq : x=u*2^k+v) (vp : 0<v) : u<x := by
      rw [eq]
      have := Nat.le_mul_of_pos_right u (Nat.two_pow_pos k)
      omega
    have actual := recovers hp hq pe qe ha hc
      (leading pe (PrimeFactors.CarryFreeRadixPopulation.low_pos hp pl kp pe))
      (leading qe (PrimeFactors.CarryFreeRadixPopulation.low_pos hq ql kp qe)) l m
    simp only [guardedRead, if_pos pass, Option.some.injEq]
    exact ⟨fun _ => (guard_iff hp hq pl ql kp).mp pass, fun _ => actual⟩
  · simp only [guardedRead, if_neg pass, reduceCtorEq, or_self, false_iff]
    exact mt (guard_iff hp hq pl ql kp).mpr pass

/-- Eligible prime pairs where some positive binary width returns either prime. -/
noncomputable def hits : Finset (ℕ×ℕ) := by
  classical
  exact MixedPrefixSample.eligible.filter fun z => ∃ k : ℕ, 0<k ∧
    (guardedRead (2^k) (z.1*z.2)=some z.1 ∨ guardedRead (2^k) (z.1*z.2)=some z.2)

attribute [local irreducible] hits CarryFreeRadixPopulation.hits
  MixedPrefixSample.eligible MixedPrefixSample.sample MixedPrefixSample.ordered MixedPrefixSample.primes

theorem hits_eq : hits = CarryFreeRadixPopulation.hits := by
  classical
  ext ⟨p,q⟩
  simp only [hits,CarryFreeRadixPopulation.hits,mem_filter]
  apply and_congr_right
  intro eligible
  rw [MixedPrefixSample.eligible,MixedPrefixSample.sample,mem_filter] at eligible
  obtain ⟨pm,qm,_,_,_⟩ := MixedPrefixSample.mem_ordered.mp eligible.1
  simp only [MixedPrefixSample.primes,mem_filter,mem_Ico] at pm qm
  have xl : 2<MixedPrefixSample.X := by decide +kernel
  have same := fun {k : ℕ} (hk : 0<k) =>
    success_iff pm.2 qm.2 (xl.trans_le pm.1.1) (xl.trans_le qm.1.1) hk
  constructor
  · rintro ⟨k,kp,hit⟩
    obtain ⟨a,b,c,d,good⟩ := (same kp).mp hit
    exact ⟨k,a,b,c,d,kp,good⟩
  · rintro ⟨k,a,b,c,d,kp,good⟩
    exact ⟨k,kp,(same kp).mpr ⟨a,b,c,d,good⟩⟩

theorem fraction : 2^635 * hits.card < MixedPrefixSample.eligible.card := by
  rw [hits_eq]
  exact CarryFreeRadixPopulation.fraction

end PrimeFactors.GuardedRadixPopulation
