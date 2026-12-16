import PrimeFactors.TiltedRadix

/-! Exact additive expansion of the primitive quotient condition without
splitting an original class modulo 12 into further progressions.
The integer pair (a,b) represents (a+b√(-3))/2. -/
namespace PrimeFactors.TiltedSixthMask

private def rem6 (w : ℤ) : Fin 6 := ⟨(w%6).toNat,by omega⟩

private theorem residue (w : ℤ) : w ≡ ((rem6 w).val:ℤ) [ZMOD 6] := by
  change w%6 = (((w%6).toNat:ℤ)%6)
  omega

/-- Twice the real part and twice the coefficient of √(-3). -/
def wave (w : ℤ) : ℤ × ℤ :=
  match (rem6 w).val with
  | 0 => (2,0)
  | 1 => (1,1)
  | 2 => (-1,1)
  | 3 => (-2,0)
  | 4 => (-1,-1)
  | _ => (1,-1)

theorem periodic {x y : ℤ} (e : x ≡ y [ZMOD 6]) : wave x = wave y := by
  have h : rem6 x = rem6 y := Fin.ext (congrArg Int.toNat e)
  unfold wave
  rw [h]

/-- Every table entry represents a complex number of modulus one. -/
theorem norm (w : ℤ) : (wave w).1^2 + 3*(wave w).2^2 = 4 := by
  have check : ∀ i : Fin 6, (wave i.val).1^2 + 3*(wave i.val).2^2 = 4 := by decide +kernel
  rw [periodic (residue w)]
  exact check _

/-- Addition of phases is complex multiplication, with no division
or floating-point evaluation in the proof. -/
theorem addition (x y : ℤ) :
    2*(wave (x+y)).1 = (wave x).1*(wave y).1-3*(wave x).2*(wave y).2 ∧
    2*(wave (x+y)).2 = (wave x).1*(wave y).2+(wave x).2*(wave y).1 := by
  have check : ∀ i j : Fin 6,
      2*(wave ((i.val:ℤ)+j.val)).1 =
        (wave i.val).1*(wave j.val).1-3*(wave i.val).2*(wave j.val).2 ∧
      2*(wave ((i.val:ℤ)+j.val)).2 =
        (wave i.val).1*(wave j.val).2+(wave i.val).2*(wave j.val).1 := by decide +kernel
  rw [periodic ((residue x).add (residue y)),periodic (residue x),periodic (residue y)]
  exact check _ _

def parity (w : ℤ) : ℤ := if w%2=0 then 1 else -1

theorem third (w : ℤ) : wave (3*w) = (2*parity w,0) := by
  have check : ∀ i : Fin 6, wave (3*(i.val:ℤ)) = (2*parity i.val,0) := by decide +kernel
  have e := (residue w).of_dvd (show (2:ℤ) ∣ 6 by decide)
  change w%2 = ((rem6 w).val:ℤ)%2 at e
  unfold parity
  rw [periodic ((residue w).mul_left 3),e]
  exact check _

/-- The mask uses the original signed quotient and any divisor of six. -/
def mask (g : ℕ) (w : ℤ) : ℤ := if g.Coprime (rem6 w).val then 1 else 0

theorem mask_iff {g : ℕ} (dg : g ∣ 6) (w : ℤ) :
    mask g w = 1 ↔ IsCoprime (g:ℤ) w := by
  have d : (g:ℤ) ∣ 6 := by exact_mod_cast dg
  obtain ⟨k,hk⟩ := d.trans (Int.modEq_iff_dvd.mp (residue w))
  simp only [mask,ite_eq_left_iff,zero_ne_one,imp_false,not_not,←Nat.isCoprime_iff_coprime]
  constructor
  · rintro ⟨x,y,h⟩
    refine ⟨x+y*k,y,?_⟩
    linear_combination h - y*hk
  · rintro ⟨x,y,h⟩
    refine ⟨x-y*k,y,?_⟩
    linear_combination h + y*hk

/-- Coefficients in order of frequencies 0, 3, ±2, ±1 modulo 6. -/
def coeff (g : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  match g with
  | 1 => (6,0,0,0)
  | 2 => (3,-3,0,0)
  | 3 => (4,0,-2,0)
  | 6 => (2,-2,-1,1)
  | _ => (0,0,0,0)

def expression (g : ℕ) (w : ℤ) : ℤ :=
  let (c₀,c₃,c₂,c₁) := coeff g
  c₀ + c₃*parity w + c₂*(wave (2*w)).1 + c₁*(wave w).1

/-- Conjugate pairs are combined as twice their real parts. -/
theorem expansion {g : ℕ} (dg : g ∣ 6) (w : ℤ) :
    6 * mask g w = expression g w := by
  have check : ∀ i : Fin 7, i.val ∣ 6 → ∀ j : Fin 6,
      6 * (if i.val.Coprime j.val then (1:ℤ) else 0) = expression i.val j.val := by
    decide +kernel
  have e := (residue w).of_dvd (show (2:ℤ) ∣ 6 by decide)
  change w%2 = ((rem6 w).val:ℤ)%2 at e
  have small : g < 7 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dg)
  have h := check ⟨g,small⟩ dg (rem6 w)
  unfold mask expression
  simp only [parity,e,periodic ((residue w).mul_left 2),periodic (residue w)]
  exact h

/-- The original residue classes need no division by g. Along a rectangle
the quotient's steps are the multipliers A and B themselves. -/
theorem rectangle {A B u v w : ℤ} (start : A*u+B*v=12*w) (i j : ℤ) :
    (A*(u+12*i)+B*(v+12*j))/12 = w+A*i+B*j := by
  have e : A*(u+12*i)+B*(v+12*j) = (w+A*i+B*j)*12 := by
    linear_combination start
  rw [e,Int.mul_ediv_cancel _ (by decide : (12:ℤ) ≠ 0)]

theorem unit_step {A : ℤ} (unit : IsCoprime 12 A) : A%6=1 ∨ A%6=5 := by
  have h := (mask_iff (g:=6) (by decide) A).mpr
    (unit.of_isCoprime_of_dvd_left (by decide))
  have choices : ∀ i : Fin 6, (if Nat.Coprime 6 i.val then (1:ℤ) else 0) = 1 →
      i.val=1 ∨ i.val=5 := by decide +kernel
  have := choices (rem6 A) h
  simp only [rem6] at this
  omega

/-- The two frequency steps are unchanged up to conjugation, also
when the coordinate intervals have signed starting values. -/
theorem signed_steps {A B u v w : ℤ} (unitA : IsCoprime 12 A) (unitB : IsCoprime 12 B)
    (start : A*u+B*v=12*w) :
    ∃ a b : ℤ, (a=1 ∨ a= -1) ∧ (b=1 ∨ b= -1) ∧ ∀ k i j : ℤ,
      wave (k*((A*(u+12*i)+B*(v+12*j))/12)) = wave (k*w+k*a*i+k*b*j) := by
  have sign (c : ℤ) (h : IsCoprime 12 c) : ∃ t : ℤ, (t=1 ∨ t= -1) ∧ c ≡ t [ZMOD 6] := by
    rcases unit_step h with e|e
    · exact ⟨1,Or.inl rfl,e⟩
    · exact ⟨-1,Or.inr rfl,e⟩
  obtain ⟨a,ha,ea⟩ := sign A unitA
  obtain ⟨b,hb,eb⟩ := sign B unitB
  refine ⟨a,b,ha,hb,fun k i j => ?_⟩
  rw [rectangle start,mul_add,mul_add,←mul_assoc k A,←mul_assoc k B]
  apply periodic
  exact (((ea.mul_left k).mul_right i).add_left (k*w)).add ((eb.mul_left k).mul_right j)

/-- A fixed start and two independent index phases separate into products
of one-variable coordinates. -/
theorem factor (s x y : ℤ) :
    4*(wave (s+x+y)).1 =
      (wave s).1*((wave x).1*(wave y).1-3*(wave x).2*(wave y).2) -
      3*(wave s).2*((wave x).1*(wave y).2+(wave x).2*(wave y).1) := by
  rw [add_assoc, ←(addition x y).1, ←(addition x y).2]
  linear_combination 2*(addition s (x+y)).1

/-- At each original x class there is one y class modulo 12. -/
noncomputable def classes (g : ℕ) := (Finset.range 12).filter fun r => Nat.gcd r 6 = g

theorem class_counts :
    (classes 1).card=4 ∧ (classes 2).card=4 ∧
    (classes 3).card=2 ∧ (classes 6).card=2 := by decide +kernel

/-- Each conjugate pair contributes two complex summands. The
primitive sixth roots have a separate per-summand price p. -/
noncomputable def charge (g : ℕ) (p : ℚ) : ℚ :=
  let (c₀,c₃,c₂,c₁) := coeff g
  (classes g).card * ((|c₀|:ℤ) + (|c₃|:ℤ) + 2*(|c₂|:ℤ) + 2*(|c₁|:ℤ)*p) / 6

theorem charges (p : ℚ) :
    charge 1 p=4 ∧ charge 2 p=4 ∧ charge 3 p=8/3 ∧ charge 6 p=2+2*p/3 := by
  obtain ⟨a,b,c,d⟩ := class_counts
  norm_num [charge,coeff,a,b,c,d]
  ring

theorem mixed :
    charge 6 (3/2)=3 ∧ charge 6 (9/4)=7/2 := by
  rw [(charges _).2.2.2,(charges _).2.2.2]
  norm_num

/-- Using the improved cost 3/2 for the mixed character. -/
theorem improved :
    charge 1 (3/2)=4 ∧ charge 2 (3/2)=4 ∧ charge 3 (3/2)=8/3 ∧ charge 6 (3/2)=3 := by
  obtain ⟨a,b,c,_⟩ := charges (3/2)
  exact ⟨a,b,c,mixed.1⟩

/-- Apply an error bound per complex summand, with the two members
of each conjugate pair already combined to a real contribution. -/
theorem error (g : ℕ) {p E x₀ x₃ x₂ x₁ : ℚ}
    (b₀ : |x₀| ≤ E) (b₃ : |x₃| ≤ E) (b₂ : |x₂| ≤ 2*E) (b₁ : |x₁| ≤ 2*p*E) :
    let (c₀,c₃,c₂,c₁) := coeff g
    (classes g).card * |c₀*x₀ + c₃*x₃ + c₂*x₂ + c₁*x₁| / 6 ≤ charge g p * E := by
  unfold charge
  obtain ⟨a,b,c,d⟩ := coeff g
  dsimp only
  have term (t : ℤ) {x y : ℚ} (h : |x| ≤ y) : |(t:ℚ)*x| ≤ (↑|t|:ℚ)*y := by
    rw [abs_mul,Int.cast_abs]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have e := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (term a b₀) (term b b₃))) (term c b₂))) (term d b₁))
  have h := mul_le_mul_of_nonneg_left e (show (0:ℚ) ≤ (classes g).card by positivity)
  push_cast at h ⊢
  linarith only [h]

end PrimeFactors.TiltedSixthMask
