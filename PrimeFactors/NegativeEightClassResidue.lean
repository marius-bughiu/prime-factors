import PrimeFactors.NegativeEightMoments
import PrimeFactors.JacobiEighthParity

/-! # A low-bit congruence from the ninth Bernoulli polynomial

Pairing opposite residues in an odd character gives a mod-eight
comparison between the value at minus eight and the finite class-number
reading at zero. The proof uses no zero-location hypothesis. -/

namespace PrimeFactors.NegativeEightClassResidue

open Finset NegativeEightMoments

private def diff (d a : ℤ) := power9 d a+10*a-5*d

private theorem odd_eighth {a : ℤ} (odd : Odd a) : 32 ∣ a^8-1 := by
  obtain ⟨u,hu⟩ := odd
  obtain ⟨v,hv⟩ := Int.even_mul_succ_self u
  have square : a^2=1+8*v := by rw [hu]; nlinarith only [hv]
  refine ⟨v+12*v^2+64*v^3+128*v^4,?_⟩
  rw [show a^8=(a^2)^4 by ring,square]
  ring

/-- For either even conductor, pointwise divisibility holds before summing. -/
theorem point {b N a : ℤ} (branch : b=4 ∨ b=8) (odd : Odd a) : 8*b ∣ diff (b*N) a := by
  obtain ⟨z,hz⟩ := odd_eighth odd
  have pow : a^8=32*z+1 := by omega
  rcases branch with rfl|rfl
  · refine ⟨-10*a*z+180*N*z+5*N-30*N^2*a^7+336*N^4*a^5-2560*N^6*a^3+6144*N^8*a,?_⟩
    unfold diff power9
    rw [pow_succ a 8,pow]
    ring
  · refine ⟨-5*a*z+180*N*z+5*N-60*N^2*a^7+2688*N^4*a^5-81920*N^6*a^3+786432*N^8*a,?_⟩
    unfold diff power9
    rw [pow_succ a 8,pow]
    ring

/-- Pair terms across the midpoint when both unpaired endpoints vanish. -/
theorem sum_reflected_range (f : ℕ → ℤ) (m : ℕ) (zero : f 0=0) (mid : f m=0)
    (reflected : ∀ a, 0<a → a≤m → f (2*m-a)=f a) :
    ∑ a∈range (2*m),f a = 2*∑ a∈range m,f a := by
  rw [two_mul,sum_range_add]
  have flip := sum_range_reflect (fun a => f (m+a)) m
  have block : ∑ a∈range m, f (m+a) = ∑ a∈range m, f (a+1) := by
    refine flip.symm.trans (sum_congr rfl ?_)
    intro a ha
    have small := mem_range.mp ha
    exact (congrArg f (show m+(m-1-a)=2*m-(a+1) by omega)).trans
      (reflected (a+1) (by omega) small)
  have ends := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
  simp only [zero,mid,add_zero,zero_add] at ends
  rw [block,ends,two_mul]

/-- Finite class-number moment, oddness and vanishing on even integers are the
only character inputs. The analytic formula at minus eight identifies value
with an ordinary quadratic L-value separately. -/
theorem congruence {b N : ℕ} (branch : b=4 ∨ b=8) (oddN : Odd N) (χ : ℕ → ℤ)
    (even : ∀ a, Even a → χ a=0) (odd : ∀ a, 0<a → a<b*N → χ (b*N-a) = -χ a)
    (zero : ∑ a∈range (b*N), χ a=0) (h : ℤ) (classMoment : first (b*N) χ = -(b*N:ℕ)*h) :
    Delta 3 (value (b*N) χ) h := by
  let d := b*N
  let m := d/2
  have twice : 2*m=d := by dsimp [m,d]; rcases branch with rfl|rfl <;> omega
  have dpos : 0<d := by obtain ⟨u,hu⟩ := oddN; dsimp [d]; rcases branch with rfl|rfl <;> omega
  have em : Even m := by apply Nat.even_iff.mpr; dsimp [m,d]; rcases branch with rfl|rfl <;> omega
  let F (a : ℕ) := χ a * diff d a
  have symm (a : ℕ) (ap : 0<a) (am : a≤m) : F (2*m-a)=F a := by
    rw [twice]
    have lt : a<d := by omega
    have neg : χ (d-a) = -χ a := odd a ap lt
    have comp : diff (d:ℤ) ((d:ℤ)-a)= -diff d a := by unfold diff; rw [complement]; ring
    simp only [F,neg,Nat.cast_sub lt.le,comp,neg_mul_neg]
  have fold := sum_reflected_range F m (by simp [F,even 0 (by decide)]) (by simp [F,even m em]) symm
  rw [twice] at fold
  have divides : 8*(b:ℤ) ∣ ∑ a∈range m,F a := by
    apply Finset.dvd_sum
    intro a _
    by_cases ao : Odd a
    · apply dvd_mul_of_dvd_right _ (χ a)
      have br : (b:ℤ)=4 ∨ (b:ℤ)=8 := by rcases branch with rfl|rfl <;> simp
      simpa [d] using point (N:=(N:ℤ)) br (by exact_mod_cast ao : Odd (a:ℤ))
    · simp [F,even a (Nat.not_odd_iff_even.mp ao)]
  obtain ⟨z,hz⟩ := divides
  have sums : (∑ a∈range d,F a) = moment d χ + 10*first d χ := by
    unfold F diff moment first
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    have mass : (∑ a∈range d,χ a*(5*(d:ℤ)))=0 := by rw [←sum_mul,zero,zero_mul]
    rw [mass,sub_zero,mul_sum]
    congr 1
    apply sum_congr rfl
    intro a _
    ring
  rw [sums,hz] at fold
  change first d χ = -(d:ℤ)*h at classMoment
  rw [classMoment] at fold
  have identity : moment d χ=16*(b:ℤ)*z+10*(d:ℤ)*h := by linarith only [fold]
  refine ⟨z-5*N*h,45*(N:ℤ),?_,?_⟩
  · exact (by decide : Odd (45:ℤ)).mul (by exact_mod_cast oddN)
  · change (45*(N:ℤ):ℤ)*(value d χ-h)=_
    unfold value
    rw [identity]
    push_cast
    have nz : (d:ℚ)≠0 := by exact_mod_cast dpos.ne'
    field_simp [nz]
    dsimp [d]
    push_cast
    ring

end PrimeFactors.NegativeEightClassResidue
