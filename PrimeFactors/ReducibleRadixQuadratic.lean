import PrimeFactors.CarryFreeRadixProduct

/-! # The exact square test for a quadratic with positive end coefficients

The discriminant determines two cross products. Their gcd with the leading
coefficient reconstructs positive integral linear factors, including a
repeated root and factors whose coefficients have a common divisor.
-/
namespace PrimeFactors.ReducibleRadixQuadratic

/-- Canonical reconstruction after labeling the cross products U,V.
Dividing by their common scale with A makes the pair c,d primitive. -/
theorem reconstruct {A C U V : ℕ} (ap : 0<A) (cp : 0<C) (prod : U*V=A*C) :
    let a := A.gcd U
    let c := A/a
    let d := U/a
    let b := V/c
    0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ c.Coprime d ∧ c∣V ∧
      A=a*c ∧ U=a*d ∧ V=b*c ∧ C=b*d := by
  let a := A.gcd U
  let c := A/a
  let d := U/a
  let b := V/c
  change 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ c.Coprime d ∧ c∣V ∧
    A=a*c ∧ U=a*d ∧ V=b*c ∧ C=b*d
  have uv : 0<U*V := prod ▸ Nat.mul_pos ap cp
  have up : 0<U := Nat.pos_of_mul_pos_right uv
  have vp : 0<V := Nat.pos_of_mul_pos_left uv
  have ag : 0<a := Nat.gcd_pos_of_pos_left U ap
  have ac : a*c=A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A U)
  have ad : a*d=U := Nat.mul_div_cancel' (Nat.gcd_dvd_right A U)
  have cg : 0<c := Nat.pos_of_mul_pos_left (ac ▸ ap)
  have dg : 0<d := Nat.pos_of_mul_pos_left (ad ▸ up)
  have cop : c.Coprime d := Nat.coprime_div_gcd_div_gcd ag
  have crossEq : d*V=c*C := Nat.eq_of_mul_eq_mul_left ag (by
    rw [←mul_assoc,←mul_assoc,ad,ac,prod])
  have cv : c∣V := cop.dvd_of_dvd_mul_left ⟨C,crossEq⟩
  have cb : c*b=V := Nat.mul_div_cancel' cv
  have bg : 0<b := Nat.pos_of_mul_pos_left (cb ▸ vp)
  have bd : C=b*d := Nat.eq_of_mul_eq_mul_left cg (by
    calc c*C = d*V := crossEq.symm
         _ = c*(b*d) := by rw [←cb]; ring)
  exact ⟨ag,bg,cg,dg,cop,cv,ac.symm,ad.symm,cb.symm.trans (mul_comm ..),bd⟩

private theorem sq_parity (n : ℕ) : n^2%2=n%2 := by
  rw [pow_two,Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h]

/-- The nonnegative square discriminant forces the parity needed for
integer roots. They are positive since their product is positive. -/
theorem roots_of_square {A S C : ℕ} (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C ≤ S^2)
    (square : (S^2-4*A*C).sqrt^2 = S^2-4*A*C) :
    ∃ U V : ℕ, 0<V ∧ V≤U ∧ S=U+V ∧ U*V=A*C := by
  let t := (S^2-4*A*C).sqrt
  have eq : S^2=t^2+4*(A*C) := by
    change S^2=(S^2-4*A*C).sqrt^2+4*(A*C)
    rw [square,←mul_assoc,Nat.sub_add_cancel nonneg]
  have lt : t<S := by
    have := Nat.mul_pos ap cp
    nlinarith
  have parity : S%2=t%2 := by
    rw [←sq_parity S,←sq_parity t]
    omega
  let h := (S-t)/2
  have gap : S=t+2*h := by dsimp [h]; omega
  have hp : 0<h := by omega
  refine ⟨t+h,h,hp,by omega,by omega,?_⟩
  rw [gap] at eq
  nlinarith

theorem of_square {A S C : ℕ} (ap : 0<A) (cp : 0<C) (nonneg : 4*A*C ≤ S^2)
    (square : (S^2-4*A*C).sqrt^2 = S^2-4*A*C) :
    ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ A=a*c ∧ S=a*d+b*c ∧ C=b*d := by
  obtain ⟨U,V,_,_,sum,prod⟩ := roots_of_square ap cp nonneg square
  obtain ⟨ag,bg,cg,dg,_,_,ac,ad,bc,bd⟩ := reconstruct ap cp prod
  exact ⟨_,_,_,_,ag,bg,cg,dg,ac,sum.trans (congrArg₂ (·+·) ad bc),bd⟩

private theorem discriminant_of_roots (x y : ℕ) :
    4*(x*y)≤(x+y)^2 ∧ ((x+y)^2-4*(x*y)).sqrt^2=(x+y)^2-4*(x*y) := by
  wlog le : x≤y generalizing x y
  · simpa only [add_comm y x,mul_comm y x] using this y x (le_of_not_ge le)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  have sum : (x+(x+t))^2=t^2+4*(x*(x+t)) := by ring
  have gap : (x+(x+t))^2-4*(x*(x+t))=t^2 := Nat.sub_eq_of_eq_add sum
  exact ⟨by omega,by rw [gap,Nat.sqrt_eq']⟩

/-- With positive end coefficients, the two-part public guard is equivalent
to factoring the formal quadratic into two positive linear polynomials. -/
theorem square_iff {A S C : ℕ} (ap : 0<A) (cp : 0<C) :
    (4*A*C ≤ S^2 ∧ (S^2-4*A*C).sqrt^2 = S^2-4*A*C) ↔
      ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ A=a*c ∧ S=a*d+b*c ∧ C=b*d := by
  constructor
  · exact fun ⟨bound,sq⟩ => of_square ap cp bound sq
  · rintro ⟨a,b,c,d,_,_,_,_,rfl,rfl,rfl⟩
    rw [show 4*(a*c)*(b*d)=4*(a*d*(b*c)) by ring]
    exact discriminant_of_roots (a*d) (b*c)

end PrimeFactors.ReducibleRadixQuadratic
