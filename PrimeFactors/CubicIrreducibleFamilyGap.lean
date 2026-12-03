import PrimeFactors.CubicIrreducibleFamilyCount

/-! A fixed positive gap bounds the *number* of matching irreducible
cubics independently of the size of the two integers. Twin primes have
either two matches or none at the smaller prime. -/
namespace PrimeFactors.CubicIrreducibleFamilyGap

open CubicIrreducibleFamily CubicIrreducibleFamilyCount
open scoped Classical
open private bdiv from PrimeFactors.CubicIrreducibleFamilyCount
variable {p : ℕ}

/-- At q=p+e+2, reducing M modulo the first and last branch exponents
gives divisors of e²+e+1 and (e+2)²+3 respectively. -/
theorem small_divisors (e : ℕ) :
    (M p).gcd (p+e+1)∣M e ∧ (M p).gcd (2*p+e+3)∣(e+2)^2+3 := by
  let d:=(M p).gcd (p+e+1)
  let t:=(M p).gcd (2*p+e+3)
  have dn : (d:ℤ)∣(M p:ℕ) := by exact_mod_cast (Nat.gcd_dvd_left (M p) (p+e+1))
  have dh : (d:ℤ)∣(p:ℤ)+e+1 := by exact_mod_cast (Nat.gcd_dvd_right (M p) (p+e+1))
  have tn : (t:ℤ)∣(M p:ℕ) := by exact_mod_cast (Nat.gcd_dvd_left (M p) (2*p+e+3))
  have th : (t:ℤ)∣2*(p:ℤ)+e+3 := by exact_mod_cast (Nat.gcd_dvd_right (M p) (2*p+e+3))
  have first:=dvd_sub dn (dvd_mul_of_dvd_left dh ((p:ℤ)-e))
  have third:=dvd_sub (dvd_mul_of_dvd_right tn (4:ℤ)) (dvd_mul_of_dvd_left th (2*(p:ℤ)-e-1))
  have eq : ((M p:ℕ):ℤ)-((p:ℤ)+e+1)*(p-e)=(M e:ℕ) := by simp [M];ring
  have eq' : 4*((M p:ℕ):ℤ)-(2*(p:ℤ)+e+3)*(2*p-e-1)=(e+2:ℤ)^2+3 := by simp [M];ring
  rw [eq] at first;rw [eq'] at third
  exact ⟨by exact_mod_cast first,by exact_mod_cast third⟩

private theorem charged (h : ℕ) : contribution p h+1≤(M p).gcd h := by
  have bp : 0<baseSize p:=Nat.gcd_pos_of_pos_left _ (by decide)
  have cpos:=Nat.gcd_pos_of_pos_left h bp
  have pos:=Nat.gcd_pos_of_pos_left h (Nat.succ_pos (p^2+p))
  change 0<(M p).gcd h at pos
  unfold contribution
  omega

variable [Fact p.Prime]

/-- At a positive even gap d=e+2, at most (2d²−2d+3)/3 irreducible
coefficient pairs can match, with no bound on p. -/
theorem fixed_gap (e : ℕ) : 3*(matching p (p+e+2)).card+3≤M e+(e+2)+((e+2)^2+3) := by
  obtain ⟨a,b⟩:=small_divisors (p:=p) e
  have k:=numerator (p:=p) (p+e+2) (by omega)
  rw [show p+e+2-1=p+e+1 by omega,show gap p (p+e+2)=e+2 by unfold gap;omega,
    show p+e+2+p+1=2*p+e+3 by omega] at k
  have l:=(charged (p:=p) (p+e+1)).trans (Nat.le_of_dvd (Nat.succ_pos _) a)
  have m:=(charged (p:=p) (e+2)).trans (Nat.gcd_le_right _ (by omega))
  have r:=(charged (p:=p) (2*p+e+3)).trans (Nat.le_of_dvd (by positivity) b)
  change contribution p (p+e+1)+1≤M e at l
  omega

private theorem base_div (h : ℕ) : (baseSize p).gcd h∣(M p).gcd h :=
  Nat.gcd_dvd_gcd_of_dvd_left _ (bdiv p (Fact.out : p.Prime).pos)

private theorem c_one {h : ℕ} (dv : (M p).gcd h∣7) : (baseSize p).gcd h=1 := by
  have a : (baseSize p).gcd h∣3 := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have b:=(base_div h).trans dv
  have gcd:=Nat.dvd_gcd a b
  exact Nat.dvd_one.mp gcd

/-- For q=p+2, only the third Frobenius image can match. The exact
answer depends only on the smaller odd prime's residue modulo seven. -/
theorem twins (po : 2<p) : (matching p (p+2)).card=if p%7=2 then 2 else 0 := by
  have pp : p.Prime:=Fact.out
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have ⟨a,b⟩:=small_divisors (p:=p) 0
  simp only [Nat.add_zero,Nat.zero_add,show M 0=1 by decide,show 2^2+3=7 by decide] at a b
  have l : (M p).gcd (p+1)=1:=Nat.dvd_one.mp a
  have m : (M p).gcd 2=1 := by
    have pm : M p%2=1 := by simp [M,Nat.add_mod,Nat.pow_mod,odd]
    have w:=Nat.gcd_rec 2 (M p)
    rw [Nat.gcd_comm (M p) 2,w,pm];decide
  have h : (M p).gcd (2*p+3)=if p%7=2 then 7 else 1 := by
    split_ifs with good
    · have a7 : 7∣M p:=by apply Nat.dvd_of_mod_eq_zero;simp [M,Nat.add_mod,Nat.pow_mod,good]
      have b7 : 7∣2*p+3:=by apply Nat.dvd_of_mod_eq_zero;omega
      exact Nat.dvd_antisymm b (Nat.dvd_gcd a7 b7)
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp b with one|seven
      · exact one
      · have d:=Nat.gcd_dvd_right (M p) (2*p+3)
        rw [seven] at d
        omega
  have c1:=Nat.dvd_one.mp (l ▸ base_div (p:=p) (p+1))
  have c2:=Nat.dvd_one.mp (m ▸ base_div (p:=p) 2)
  have c3:=c_one b
  have k:=numerator (p:=p) (p+2) (by omega)
  rw [show p+2-1=p+1 by omega,show gap p (p+2)=2 by unfold gap;omega,show p+2+p+1=2*p+3 by omega] at k
  simp only [contribution,l,m,h,c1,c2,c3] at k
  split_ifs at k ⊢ <;> omega

private theorem prime_choice {t h k : ℕ} (kp : k.Prime) (div : t.gcd h∣k) :
    t.gcd h=if k∣t ∧ k∣h then k else 1 := by
  split_ifs with both
  · exact Nat.dvd_antisymm div (Nat.dvd_gcd both.1 both.2)
  · rcases (Nat.dvd_prime kp).mp div with one|eq
    · exact one
    · exact (both (eq ▸ And.intro (Nat.gcd_dvd_left t h) (Nat.gcd_dvd_right t h))).elim

/-- At the larger twin, the two possible nonzero branches have sizes
four and two. The middle branch is empty at both twins. -/
theorem larger_twin (po : 3<p) : (matching p (p-2)).card=
    (if p%13=3 then 4 else 0)+(if p%7=4 then 2 else 0) := by
  let d:=(M p).gcd (p-3)
  let t:=(M p).gcd (2*p-1)
  have dn : (d:ℤ)∣(M p:ℕ) := by exact_mod_cast (Nat.gcd_dvd_left (M p) (p-3))
  have dh : (d:ℤ)∣(p:ℤ)-3 := by
    have h : (d:ℤ)∣((p-3:ℕ):ℤ):=by exact_mod_cast (Nat.gcd_dvd_right (M p) (p-3))
    simpa only [Nat.cast_sub (by omega : 3≤p),Nat.cast_ofNat] using h
  have tn : (t:ℤ)∣(M p:ℕ) := by exact_mod_cast (Nat.gcd_dvd_left (M p) (2*p-1))
  have th : (t:ℤ)∣2*(p:ℤ)-1 := by
    have h : (t:ℤ)∣((2*p-1:ℕ):ℤ):=by exact_mod_cast (Nat.gcd_dvd_right (M p) (2*p-1))
    simpa only [Nat.cast_sub (by omega : 1≤2*p),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using h
  have dd : d∣13 := by
    have e:=dvd_sub dn (dvd_mul_of_dvd_left dh ((p:ℤ)+4))
    rw [show ((M p:ℕ):ℤ)-((p:ℤ)-3)*(p+4)=13 by simp [M];ring] at e
    exact_mod_cast e
  have td : t∣7 := by
    have e:=dvd_sub (dvd_mul_of_dvd_right tn (4:ℤ)) (dvd_mul_of_dvd_left th (2*(p:ℤ)+3))
    rw [show 4*((M p:ℕ):ℤ)-(2*(p:ℤ)-1)*(2*p+3)=7 by simp [M];ring] at e
    exact_mod_cast e
  have sel13 : 13∣M p ∧ 13∣p-3 ↔ p%13=3 := by
    constructor
    · rintro ⟨_,h⟩;omega
    · intro h;exact ⟨Nat.dvd_of_mod_eq_zero (by simp [M,Nat.add_mod,Nat.pow_mod,h]),by omega⟩
  have sel7 : 7∣M p ∧ 7∣2*p-1 ↔ p%7=4 := by
    constructor
    · rintro ⟨_,h⟩;omega
    · intro h;exact ⟨Nat.dvd_of_mod_eq_zero (by simp [M,Nat.add_mod,Nat.pow_mod,h]),by omega⟩
  have l:=prime_choice (by decide : Nat.Prime 13) dd
  have r:=prime_choice (by decide : Nat.Prime 7) td
  simp only [sel13] at l;simp only [sel7] at r
  have pp : p.Prime:=Fact.out
  have odd:=Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have m : (M p).gcd 2=1 := by
    have pm : M p%2=1 := by simp [M,Nat.add_mod,Nat.pow_mod,odd]
    rw [Nat.gcd_comm (M p) 2,Nat.gcd_rec 2 (M p),pm];decide
  have c1 : (baseSize p).gcd (p-3)=1 := by
    have a : (baseSize p).gcd (p-3)∣3 := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
    exact Nat.dvd_one.mp (Nat.dvd_gcd a ((base_div _).trans dd))
  have c2:=Nat.dvd_one.mp (m ▸ base_div (p:=p) 2)
  have c3:=c_one td
  have k:=numerator (p:=p) (p-2) (by omega)
  rw [show p-2-1=p-3 by omega,show gap p (p-2)=2 by unfold gap;omega,show p-2+p+1=2*p-1 by omega] at k
  simp only [contribution,l,m,r,c1,c2,c3] at k
  split_ifs at k ⊢ <;> omega

/-- The selected twin pair 2081,2083 attains both nonzero branches
at its larger prime. The count uses the proved general formula. -/
theorem six_at_larger : Nat.Prime 2081 ∧ ∃hp : Fact (Nat.Prime 2083),
    (@matching 2083 2081 hp).card=6 := by
  letI : Fact (Nat.Prime 2083):=⟨by decide +kernel⟩
  refine ⟨by decide +kernel,inferInstance,?_⟩
  exact larger_twin (p:=2083) (by decide)

end PrimeFactors.CubicIrreducibleFamilyGap
