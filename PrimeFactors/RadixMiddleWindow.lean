import PrimeFactors.CarryFreeRadixProduct

/-! Any candidate retaining the leading coefficient and only varying the
middle coefficient in [0,S] has at most one possible multiple of p. -/
namespace PrimeFactors.RadixMiddleWindow

open CarryFreeRadixProduct

theorem quotient (B n : ℕ) : n/B = high B n*B + middle B n := by
  rw [high,middle,pow_two,←Nat.div_div_eq_div_mul,Nat.mul_comm (n/B/B),Nat.div_add_mod]

theorem sandwich {B n u : ℕ} (bp : 0<B) (inside : u≤middle B n) :
    (high B n*B+u)*B≤n ∧ n<(high B n*B+u+B)*B := by
  have sm : middle B n<B := Nat.mod_lt _ bp
  have all := quotient B n
  exact ⟨(Nat.le_div_iff_mul_le bp).mp (by omega),(Nat.div_lt_iff_lt_mul bp).mp (by omega)⟩

theorem forced {p q B u : ℕ} (bp : 0<B) (small : B≤p) (inside : u≤middle B (p*q))
    (dvd : p∣high B (p*q)*B+u) : high B (p*q)*B+u = p*(q/B) := by
  have pp := bp.trans_le small
  obtain ⟨j,hj⟩ := dvd
  obtain ⟨lo,hi⟩ := sandwich bp inside
  rw [hj] at lo hi
  have below : j*B≤q := Nat.le_of_mul_le_mul_left (by rwa [←Nat.mul_assoc]) pp
  have above : q<(j+1)*B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    calc
      p*q < (p*j+B)*B := hi
      _ ≤ (p*j+p)*B := Nat.mul_le_mul_right _ (Nat.add_le_add_left small _)
      _ = p*((j+1)*B) := by ring
  have down := (Nat.le_div_iff_mul_le bp).mpr below
  have up := (Nat.div_lt_iff_lt_mul bp).mpr above
  rw [hj, show q/B=j by omega]

theorem partner {p q B u : ℕ} (bp : 0<B) (small : B≤p) (inside : u≤middle B (p*q))
    (dvd : p∣high B (p*q)*B+u) : p*(q%B)=(middle B (p*q)-u)*B+low B (p*q) := by
  have whole : p*q=p*q/B*B+low B (p*q) := (Nat.div_add_mod' (p*q) B).symm
  have split : p*q=p*(q/B)*B+p*(q%B) := by
    rw [Nat.mul_assoc,←Nat.mul_add,Nat.div_add_mod']
  have highEq := forced bp small inside dvd
  have uEq := Nat.add_sub_of_le inside
  have relation : p*q/B=p*(q/B)+(middle B (p*q)-u) := by
    rw [←highEq,quotient]
    omega
  rw [relation,Nat.add_mul] at whole
  omega

theorem remainder_bound {p q B u : ℕ} (bp : 0<B) (small : B≤p) (inside : u≤middle B (p*q))
    (dvd : p∣high B (p*q)*B+u) : p*(q%B)<B^2 := by
  rw [partner bp small inside dvd,pow_two]
  have short : middle B (p*q)-u+1≤B := by have := Nat.mod_lt (p*q/B) bp; unfold middle; omega
  calc
    _ < (middle B (p*q)-u)*B + B := Nat.add_lt_add_left (Nat.mod_lt _ bp) _
    _ = (middle B (p*q)-u+1)*B := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ short

end PrimeFactors.RadixMiddleWindow
