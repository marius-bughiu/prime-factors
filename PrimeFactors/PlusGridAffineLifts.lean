import PrimeFactors.PlusGridParityKernel
import PrimeFactors.PersistentLocalSurvivors

/-! # Relations between the positive-square parity vectors at adjacent widths

Reflection folds the fine vector back onto the coarse vector. The
difference between the two compatible lifts of a coarse pair is governed
by the same two factor columns that enter the coarse observations. -/

namespace PrimeFactors.PlusGridAffineLifts

open HalfIndicatorKernel PlusGridParityKernel JacobiResidueLift DyadicParityLaneCollapse
open private PrimeFactors.JacobiResidueLift.factor_shift PrimeFactors.JacobiResidueLift.odd_cast
  from PrimeFactors.JacobiResidueLift

noncomputable abbrev raw (h p q b : ℕ) : Bit := (threeFloors h p q b : ℕ)

theorem fold {h p q b : ℕ} (hp : 0<h) (two : 2∣h) (op : Odd p) (oq : Odd q)
    (bo : Odd b) (bl : b≤h) :
    raw (2*h) p q b + raw (2*h) p q (h-b) = raw h p q b := by
  have reflect (w : ℕ) (wo : Odd w) :
      ((b*w/(2*h):ℕ):Bit)+(((h-b)*w/(2*h):ℕ):Bit) = ((w/2:ℕ):Bit)+((b*w/h:ℕ):Bit) := by
    have eq:=(ZMod.natCast_eq_natCast_iff ..).mpr (reflected hp two bo wo bl)
    simpa only [Nat.cast_add,Nat.mul_comm w] using eq
  have pqFold:=reflect (p*q) (op.mul oq)
  have pFold:=reflect p op
  have qFold:=reflect q oq
  obtain ⟨u,hu⟩:=op
  obtain ⟨v,hv⟩:=oq
  have product : p*q=2*(2*u*v+u+v)+1 := by rw [hu,hv]; ring
  have offset : (((p*q)/2:ℕ):Bit)+((p/2:ℕ):Bit)+((q/2:ℕ):Bit)=0 := by
    rw [show p*q/2=2*u*v+u+v by omega,show p/2=u by omega,show q/2=v by omega]
    push_cast
    simp only [show (2:Bit)=0 by decide,zero_mul,zero_add]
    ring_nf
    simp [show (2:Bit)=0 by decide]
  simp only [raw,threeFloors,Nat.cast_add]
  linear_combination pqFold+pFold+qFold+offset

/-- Adding h to both factors preserves their product modulo 2h. -/
theorem common_lift {h p q : ℕ} (he : Even h) (op : Odd p) (oq : Odd q) :
    (p+h)*(q+h) ≡ p*q [MOD 2*h] := by
  obtain ⟨i,hi⟩:=he
  obtain ⟨u,hu⟩:=op
  obtain ⟨v,hv⟩:=oq
  apply Int.natCast_modEq_iff.mp
  rw [Int.modEq_iff_dvd]
  refine ⟨-(u:ℤ)-v-i-1,?_⟩
  rw [hi,hu,hv]
  push_cast
  ring

/-- The fine-grid change is the sum of the two coarse factor columns
plus a constant independent of the sampled odd numerator. -/
theorem lift_difference {h p q : ℕ} (hp : 0<h) (he : Even h) (op : Odd p) (oq : Odd q) :
    ∀ b : ℕ, Odd b →
      raw (2*h) (p+h) (q+h) b + raw (2*h) p q b =
        (((p+q+h)/2:ℕ):Bit) + (half h b p:Bit)+(half h b q:Bit) := by
  let k:=(p+q+h)/2
  have evenSum := (op.add_odd oq).add he
  have ek : 2*k=p+q+h := by
    have := Nat.even_iff.mp evenSum
    dsimp [k]; omega
  have prod : (p+h)*(q+h)=p*q+(2*h)*k := by
    calc
      _=p*q+h*(p+q+h) := by ring
      _=_ := by rw [←ek]; ring
  intro b bo
  change _=(k:Bit)+_+_
  have shift (x : ℕ) : b*(x+h)/(2*h)=b*x/(2*h)+(b/2+half h b x) := by
    simpa [lift] using PrimeFactors.JacobiResidueLift.factor_shift hp bo x true
  have term : b*((p+h)*(q+h))/(2*h)=b*(p*q)/(2*h)+b*k := by
    rw [prod,show b*(p*q+2*h*k)=b*(p*q)+(2*h)*(b*k) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0<2*h)]
  simp only [raw,threeFloors,term,shift,Nat.cast_add,Nat.cast_mul,
    PrimeFactors.JacobiResidueLift.odd_cast bo,one_mul]
  ring_nf
  simp [show (2:Bit)=0 by decide]

/-- Every coarse modular pair lifts to the chosen fine product, even
when its original representatives have the other product bit. -/
theorem lift_pair {h p q n : ℕ} (op : Odd p) (coarse : p*q≡n [MOD h]) :
    ∃ Q, q≡Q [MOD h] ∧ p*Q≡n [MOD 2*h] := by
  obtain ⟨z,hz⟩:=(Int.natCast_modEq_iff.mpr coarse).dvd
  obtain ⟨u,hu⟩:=op
  by_cases even : z%2=0
  · refine ⟨q,Nat.ModEq.rfl,Int.natCast_modEq_iff.mp ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨z/2,?_⟩
    have zz : z=2*(z/2) := by omega
    rw [hz]
    push_cast
    linear_combination (h:ℤ)*zz
  · refine ⟨q+h,by simp [Nat.ModEq],Int.natCast_modEq_iff.mp ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨z/2-u,?_⟩
    have zz : z=2*(z/2)+1 := by omega
    push_cast at hz ⊢
    rw [hu] at hz ⊢
    push_cast at hz ⊢
    linear_combination hz+(h:ℤ)*zz

/-- The public square residue has a diagonal representative at any width. -/
theorem root {n : ℕ} (one : n%8=1) (k : ℕ) : ∃ x : ℕ, x*x≡n [MOD 2^k] := by
  have eq : (n:ℤ)=1+8*(n/8:ℕ) := by omega
  obtain ⟨a,ea⟩:=PersistentLocalSurvivors.dyadic_unit_square ((n/8:ℕ):ℤ) k
  refine ⟨a.val,(ZMod.natCast_eq_natCast_iff ..).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val,←ea,←eq,Int.cast_natCast]

end PrimeFactors.PlusGridAffineLifts
