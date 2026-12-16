import PrimeFactors.TiltedSixthMask

/-! For g=1,2,3 we keep the original coordinates and work modulo six.
For g=6 the original step twelve still gives the smaller mask. -/
namespace PrimeFactors.TiltedHybridMask

open TiltedSixthMask

/-- On a class with 6 ∣ Ax+By, z=(Ax+By)/6 must be even. Then
z/2 is exactly the original quotient, including for negative inputs. -/
def short (g : ℕ) (z : ℤ) := if z%2=0 then mask g (z/2) else 0

theorem short_iff {g : ℕ} (dg : g ∣ 6) (z : ℤ) :
    short g z=1 ↔ 2 ∣ z ∧ IsCoprime (g:ℤ) (z/2) := by
  by_cases e : z%2=0 <;> simp [short,e,Int.dvd_iff_emod_eq_zero,mask_iff dg]

theorem quotient {g : ℕ} (dg : g ∣ 6) {A B x y z : ℤ} (line : A*x+B*y=6*z) :
    short g z=1 ↔ ∃ w : ℤ, A*x+B*y=12*w ∧ IsCoprime (g:ℤ) w := by
  rw [short_iff dg]
  constructor
  · rintro ⟨hz,hw⟩
    exact ⟨z/2, by omega,hw⟩
  · rintro ⟨w,eq,hw⟩
    exact ⟨⟨w,by omega⟩,by rwa [show z/2=w by omega]⟩

/-- A fixed x class modulo six forces just one y class before masking. -/
theorem progression {A B : ℤ} (unit : IsCoprime 12 B) (x : ℤ) :
    ∃ r : ℤ, ∀ X y : ℤ, 6 ∣ X-x → (6 ∣ A*X+B*y ↔ 6 ∣ y-r) := by
  have cop : IsCoprime B 6 := (unit.of_isCoprime_of_dvd_left (by decide)).symm
  simpa only [sub_zero] using TiltedParity.unique_class (A:=A) cop 0 x

/-- The progression indices enter the quotient with steps A and B. -/
theorem rectangle {A B u v z : ℤ} (start : A*u+B*v=6*z) (i j : ℤ) :
    (A*(u+6*i)+B*(v+6*j))/6 = z+A*i+B*j := by
  have e : A*(u+6*i)+B*(v+6*j) = (z+A*i+B*j)*6 := by
    linear_combination start
  rw [e,Int.mul_ediv_cancel _ (by decide : (6:ℤ) ≠ 0)]

/-- Twice the real part of the fourth root i^z. -/
def fourth (z : ℤ) : ℤ := if z%4=0 then 2 else if z%4=2 then -2 else 0

/-- The extra fourth-root modes also see unit steps, up to conjugation. -/
theorem unit_four {A : ℤ} (unit : IsCoprime 12 A) : A%4=1 ∨ A%4=3 := by
  have := unit_step unit
  omega

private theorem periodic_fourth {x y : ℤ} (h : x%4=y%4) :
    fourth x=fourth y := by unfold fourth; rw [h]

/-- The imaginary coordinate is the real coordinate shifted by minus one. -/
theorem fourth_add (x y : ℤ) :
    2*fourth (x+y) = fourth x*fourth y-fourth (x-1)*fourth (y-1) := by
  have check : ∀ i j : Fin 4,
      2*fourth ((i.val:ℤ)+j.val) = fourth i.val*fourth j.val -
        fourth ((i.val:ℤ)-1)*fourth ((j.val:ℤ)-1) := by decide +kernel
  let i : Fin 4 := ⟨(x%4).toNat,by omega⟩
  let j : Fin 4 := ⟨(y%4).toNat,by omega⟩
  have ex : x%4=(i.val:ℤ)%4 := by dsimp [i]; omega
  have ey : y%4=(j.val:ℤ)%4 := by dsimp [j]; omega
  rw [periodic_fourth ex,periodic_fourth ey,
      periodic_fourth (x:=x+y) (y:=(i.val:ℤ)+j.val) (by omega),
      periodic_fourth (x:=x-1) (y:=(i.val:ℤ)-1) (by omega),
      periodic_fourth (x:=y-1) (y:=(j.val:ℤ)-1) (by omega)]
  exact check i j

private theorem periodic_mask (g : ℕ) {x y : ℤ} (e : x%6=y%6) :
    mask g x = mask g y := by
  change (if g.Coprime (x%6).toNat then (1:ℤ) else 0) =
    (if g.Coprime (y%6).toNat then (1:ℤ) else 0)
  rw [e]

private theorem periodic_short (g : ℕ) {x y : ℤ} (e : x%12=y%12) :
    short g x = short g y := by
  rw [short,short,show x%2=y%2 by omega,periodic_mask g (x:=x/2) (y:=y/2) (by omega)]

/-- Exact expansions at step six. Family three uses the sixth-root
expansion shifted by three, which only changes the phases. -/
theorem expansions (z : ℤ) :
    2*short 1 z = 1+parity z ∧
    4*short 2 z = 1+parity z-fourth z ∧
    short 3 z = mask 6 (z+3) ∧
    6*short 3 z = expression 6 (z+3) := by
  have check : ∀ i : Fin 12,
      2*short 1 i.val = 1+parity i.val ∧
      4*short 2 i.val = 1+parity i.val-fourth i.val ∧
      short 3 i.val = mask 6 ((i.val:ℤ)+3) := by decide +kernel
  let i : Fin 12 := ⟨(z%12).toNat,by omega⟩
  have e : z%12=(i.val:ℤ)%12 := by dsimp [i]; omega
  have h := check i
  have pe : parity z = parity i.val := by unfold parity; rw [show z%2=(i.val:ℤ)%2 by omega]
  have fe : fourth z = fourth i.val := by unfold fourth; rw [show z%4=(i.val:ℤ)%4 by omega]
  have m : short 3 z = mask 6 (z+3) := by
    rw [periodic_short 3 e,periodic_mask 6 (y:=(i.val:ℤ)+3) (by omega)]
    exact h.2.2
  rw [periodic_short 1 e,periodic_short 2 e,pe,fe]
  exact ⟨h.1,h.2.1,m,by rw [m,expansion (by decide : 6 ∣ 6)]⟩

theorem residues (z : ℤ) :
    (short 1 z=1 ↔ z%2=0) ∧ (short 2 z=1 ↔ z%4=2) ∧
    (short 3 z=1 ↔ z%6=2 ∨ z%6=4) := by
  have check : ∀ i : Fin 12,
      (short 1 i.val=1 ↔ (i.val:ℤ)%2=0) ∧ (short 2 i.val=1 ↔ (i.val:ℤ)%4=2) ∧
      (short 3 i.val=1 ↔ (i.val:ℤ)%6=2 ∨ (i.val:ℤ)%6=4) := by decide +kernel
  let i : Fin 12 := ⟨(z%12).toNat,by omega⟩
  have e : z%12=(i.val:ℤ)%12 := by dsimp [i]; omega
  rw [periodic_short 1 e,periodic_short 2 e,periodic_short 3 e,
    show z%2=(i.val:ℤ)%2 by omega,show z%4=(i.val:ℤ)%4 by omega,show z%6=(i.val:ℤ)%6 by omega]
  exact check i

noncomputable def originals (g : ℕ) :=
  if g=6 then classes 6 else (Finset.range 6).filter fun r => Nat.gcd r 6=g

theorem counts : (originals 1).card=2 ∧ (originals 2).card=2 ∧
    (originals 3).card=1 ∧ (originals 6).card=2 := by decide +kernel

/-- Charge each real parity term once and the conjugate fourth-root pair
twice. The shifted and unshifted sixth-root masks share the same price. -/
noncomputable def chargeAt (g : ℕ) : ℚ :=
  (originals g).card * (if g=1 then (1+1)/2 else if g=2 then (1+1+2)/4
                         else charge 6 (3/2)/(classes 6).card)

theorem charges : chargeAt 1=2 ∧ chargeAt 2=2 ∧ chargeAt 3=3/2 ∧ chargeAt 6=3 := by
  obtain ⟨a,b,c,d⟩ := counts
  norm_num [chargeAt,a,b,c,d,class_counts.2.2.2,mixed.1]

end PrimeFactors.TiltedHybridMask
