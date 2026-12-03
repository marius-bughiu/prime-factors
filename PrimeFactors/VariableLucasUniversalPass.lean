import PrimeFactors.VariableLucasDegeneracy

/-! # The degenerate ordinary scalar tests always pass

For every odd modulus with nonzero Jacobi symbol of the discriminant,
the four parameter families admitting a positive zero have an actual
integer zero at their public test index. No factorization is assumed. -/
namespace PrimeFactors.VariableLucasUniversalPass

open CyclotomicPascal VariableLucasRank VariableLucasDegeneracy

private theorem after_zero {P Q : ℤ} {k : ℕ} (zero : lucasU P Q k=0) (n : ℕ) :
    lucasU P Q (k+n)=lucasU P Q (k+1)*lucasU P Q n := by
  induction n using Nat.twoStepInduction with
  | zero=>simp [lucasU,zero]
  | one=>simp [lucasU]
  | more n h₀ h₁=>
    change P*lucasU P Q (k+(n+1))-Q*lucasU P Q (k+n)=lucasU P Q (k+1)*(P*lucasU P Q (n+1)-Q*lucasU P Q n)
    rw [h₁,h₀];ring

/-- An integer zero recurs at every multiple of its index, including zero. -/
theorem zero_multiple {P Q : ℤ} {k n : ℕ} (zero : term P Q k=0) (mult : k∣n) : term P Q n=0 := by
  obtain ⟨t,rfl⟩:=mult
  have hz:=Int.natAbs_eq_zero.mp zero
  apply Int.natAbs_eq_zero.mpr
  induction t with
  | zero=>rfl
  | succ t ih=>rw [Nat.mul_succ,Nat.add_comm,after_zero hz,ih,mul_zero]

/-- At odd moduli the character of -3 is just the character of the
numerator modulo three, including zero. -/
theorem symbol_neg_three {n : ℕ} (odd : Odd n) : jacobiSym (-3) n=jacobiSym n 3 := by
  have parity:=Nat.odd_iff.mp odd
  rw [show (-3:ℤ)= -1*3 by decide,jacobiSym.mul_left,jacobiSym.at_neg_one odd]
  rcases (by omega : n%4=1 ∨ n%4=3) with one|three
  · rw [ZMod.χ₄_nat_one_mod_four one,one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four' (a:=3) (by decide) one
  · rw [ZMod.χ₄_nat_three_mod_four three,neg_one_mul]
    rw [show jacobiSym 3 n= -jacobiSym n 3 from jacobiSym.quadratic_reciprocity_three_mod_four (a:=3) (by decide) three,neg_neg]

private theorem at_six {n : ℕ} (odd : Odd n) (nz : jacobiSym (-3) n≠0) : 6∣index (-3) n := by
  have parity:=Nat.odd_iff.mp odd
  have val : jacobiSym (-3) n=jacobiSym ((n%3:ℕ):ℤ) 3 := by
    rw [symbol_neg_three odd,Int.natCast_mod]
    exact jacobiSym.mod_left (n:ℤ) 3
  rcases (by omega : n%3=0 ∨ n%3=1 ∨ n%3=2) with e|e|e <;> rw [e] at val <;> norm_num at val
  · exact (nz val).elim
  · rw [index,if_pos val];omega
  · rw [index,if_neg (by omega)];omega

private theorem at_four {n : ℕ} (odd : Odd n) : 4∣index (-1) n := by
  have parity:=Nat.odd_iff.mp odd
  rw [index,jacobiSym.at_neg_one odd]
  rcases (by omega : n%4=1 ∨ n%4=3) with one|three
  · rw [ZMod.χ₄_nat_one_mod_four one,if_pos rfl];omega
  · rw [ZMod.χ₄_nat_three_mod_four three,if_neg (by decide)];omega

private theorem remove_square (c a : ℤ) (n : ℕ) (nz : jacobiSym (c^2*a) n≠0) :
    jacobiSym (c^2*a) n=jacobiSym a n := by
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at nz ⊢
  rcases jacobiSym.trichotomy c n with h|h|h <;> simp [h] at nz ⊢

/-- Each excluded family has zero at the public index for *every* odd
eligible modulus, even if the modulus has more than two prime factors. -/
theorem universal (P Q : ℤ) {n : ℕ} (odd : Odd n) (nz : jacobiSym (discriminant P Q) n≠0)
    (deg : P=0 ∨ P^2=Q ∨ P^2=2*Q ∨ P^2=3*Q) : term P Q (index (discriminant P Q) n)=0 := by
  have six (c : ℤ) (D : discriminant P Q=c^2*(-3)) : 6∣index (discriminant P Q) n := by
    rw [D] at nz ⊢
    have e:=remove_square c (-3) n nz
    simpa only [index,e] using at_six odd (e ▸ nz)
  rcases deg with rfl|one|two|three
  · apply zero_multiple (k:=2) (by simp [term,lucasU])
    have parity:=Nat.odd_iff.mp odd
    unfold index;split <;> omega
  · apply zero_multiple ((zero_witnesses P Q).1 one)
    exact (by decide : 3∣6).trans (six P (by unfold discriminant;linear_combination 4*one))
  · have D : discriminant P Q=P^2*(-1) := by unfold discriminant;linear_combination 2*two
    rw [D] at nz ⊢
    have e:=remove_square P (-1) n nz
    apply zero_multiple ((zero_witnesses P Q).2.1 two)
    simpa only [index,e] using at_four odd
  · have div : (3:ℤ)∣P^2 := ⟨Q,three⟩
    have pr : Prime (3:ℤ):=by norm_num
    obtain ⟨c,hc⟩:=pr.dvd_of_dvd_pow div
    have Qc : Q=3*c^2 := by rw [hc] at three;nlinarith only [three]
    apply zero_multiple ((zero_witnesses P Q).2.2 three)
    exact six c (by unfold discriminant;rw [hc,Qc];ring)

/-- Even for a single eligible modulus greater than one, the four families
are exactly the cases where the tested term itself is zero in the integers. -/
theorem exact_at (P Q : ℤ) {n : ℕ} (big : 1<n) (odd : Odd n) (nz : jacobiSym (discriminant P Q) n≠0) :
    term P Q (index (discriminant P Q) n)=0 ↔ P=0 ∨ P^2=Q ∨ P^2=2*Q ∨ P^2=3*Q := by
  refine ⟨fun h=>(exists_zero_iff P Q).mp ⟨_,?_,h⟩,universal P Q odd nz⟩
  unfold index; split <;> omega

/-- At the same composite the negative-three and negative-one characters
give different public test indices. The nonprimitive example also vanishes. -/
theorem control_55 : index (-3) 55=54 ∧ index (-4) 55=56 ∧ index (-12) 55=54 ∧
    term 1 1 54=0 ∧ term 2 2 56=0 ∧ term 6 12 54=0 := by
  have a : index (-3) 55=54 := by norm_num [index]
  have b : index (-4) 55=56 := by norm_num [index]
  have c : index (-12) 55=54 := by norm_num [index]
  refine ⟨a,b,c,?_,?_,?_⟩
  · rw [←a];exact universal 1 1 (by decide) (by norm_num [discriminant]) (by decide)
  · rw [←b];exact universal 2 2 (by decide) (by norm_num [discriminant]) (by decide)
  · rw [←c];exact universal 6 12 (by decide) (by norm_num [discriminant]) (by decide)

/-- The discriminants -3 and -27 define the same quadratic field.
The second parameter choice fails the ordinary scalar test at 25. -/
theorem same_field_control : discriminant 1 1= -3 ∧ discriminant 1 7= -27 ∧ index (-3) 25=24 ∧
    index (-27) 25=24 ∧ term 1 1 24=0 ∧ lucasU 1 7 24=5268188640 ∧ (term 1 7 24)%25=15 := by
  refine ⟨by decide,by decide,by norm_num [index],by norm_num [index],?_,?_,?_⟩
  · exact zero_multiple ((zero_witnesses 1 1).1 (by decide)) (by decide)
  · decide +kernel
  · decide +kernel

end PrimeFactors.VariableLucasUniversalPass
