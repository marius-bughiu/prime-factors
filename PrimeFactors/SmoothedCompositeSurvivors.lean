import PrimeFactors.SmoothedSquareSurvivors
import PrimeFactors.SignCollisions

/-! Pairing distinct scaled primes of equal Jacobi signature produces
many different nonsquare composites in the actual factor interval. -/
namespace PrimeFactors.SmoothedCompositeSurvivors
open Finset SmoothedCharacterWindow SmoothedSquareSurvivors
set_option exponentiation.threshold 4096

noncomputable def decoys {k : ℕ} (D : Fin k → ℕ) (lo hi : ℕ) : Finset ℕ := by
  classical
  exact (candidates D lo hi).filter fun f => ¬ IsSquare f ∧ ¬ f.Prime

private theorem between {a b lo hi : ℕ} (l : lo ≤ a^2) (u : a^2 ≤ hi)
    (l' : lo ≤ b^2) (u' : b^2 ≤ hi) : lo ≤ a*b ∧ a*b ≤ hi := by
  rw [sq] at l u l' u'
  rcases le_total a b with h|h
  · exact ⟨l.trans (Nat.mul_le_mul_left _ h),(Nat.mul_le_mul_right _ h).trans u'⟩
  · exact ⟨l'.trans (Nat.mul_le_mul_right _ h),(Nat.mul_le_mul_left _ h).trans u⟩

private theorem nonsquare {p a b : ℕ} (pr : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ IsSquare (a*p*b) := by
  rintro ⟨v,hv⟩
  have dv : p ∣ v*v := hv ▸ dvd_mul_of_dvd_left (dvd_mul_left p a) b
  obtain ⟨w,rfl⟩ := (pr.dvd_mul.mp dv).elim id id
  have e : p*(a*b) = p*(p*(w*w)) := by
    calc
      _ = a*p*b := by ring
      _ = _ := hv.trans (by ring)
  exact (pr.dvd_mul.mp (show p ∣ a*b from ⟨w*w,Nat.eq_of_mul_eq_mul_left pr.pos e⟩)).elim ha hb

private theorem same_sign {a b d : ℕ} (unit : a.Coprime d) (unit' : b.Coprime d)
    (same : decide (jacobiSym (a:ℤ) d = 1) = decide (jacobiSym (b:ℤ) d = 1)) :
    TwoCharacterWindow.char d (a*b) = 1 := by
  have na := jacobiSym.ne_zero (by simpa only [Int.gcd_natCast_natCast] using unit.gcd_eq_one :
    (a:ℤ).gcd d = 1)
  have nb := jacobiSym.ne_zero (by simpa only [Int.gcd_natCast_natCast] using unit'.gcd_eq_one :
    (b:ℤ).gcd d = 1)
  rw [TwoCharacterWindow.char,Nat.cast_mul,jacobiSym.mul_left]
  rcases jacobiSym.trichotomy (a:ℤ) d with h|h|h <;>
    rcases jacobiSym.trichotomy (b:ℤ) d with g|g|g <;> simp_all

/-- All 256 positive signs and exclusion of squares still leave this many
different composites. The base primes are used to count, never enumerated. -/
theorem population (D : Fin 256 → ℕ) (Y : Fin 16 → ℕ) (lo hi : ℕ)
    (three : ∀ i, D i % 4 = 3) (size : ∀ i, D i ≤ 2^1024)
    (units : ∀ j, (Y j).Coprime 60 ∧ ∀ i, (Y j).Coprime (D i))
    (fits : ∀ j, 0 < Y j ∧ Y j < 2^501 ∧ lo ≤ (Y j*((16+j.val)*2^497))^2 ∧
      (Y j*((17+j.val)*2^497))^2 ≤ hi) :
    2^726 ≤ (decoys D lo hi).card := by
  classical
  obtain ⟨P,bin,many,good⟩ := good_bases D Y lo hi three size units fits
  let v (p : ℕ) := Y (bin p)*p
  let f (p : ℕ) (i : Fin 256) := decide (jacobiSym (v p:ℤ) (D i) = 1)
  have prime {p : ℕ} (hp : p ∈ P) := (good p hp).2.2.1
  have avoid {p : ℕ} (hp : p ∈ P) (j : Fin 16) : ¬ p ∣ Y j := by
    intro dv
    have := Nat.le_of_dvd (fits j).1 dv
    exact (not_le_of_gt (good p hp).1) (this.trans (fits j).2.1.le)
  have label {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P) (dv : p ∣ v q) : p = q :=
    (Nat.prime_dvd_prime_iff_eq (prime hp) (prime hq)).mp
      (((prime hp).dvd_mul.mp dv).resolve_left (avoid hp _))
  have large {p : ℕ} (hp : p ∈ P) : v p ≠ 1 := by
    intro eq
    apply (prime hp).not_dvd_one
    rw [←eq]
    exact dvd_mul_left p _
  let pairs := P.offDiag.filter (fun z => f z.1 = f z.2)
  have count : 2^727 ≤ pairs.card := SignCollisions.distinct_pairs P f many.le (by simp)
  have le : pairs.card ≤ ((decoys D lo hi) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun z => (v z.1 * v z.2,decide (z.1 < z.2)))
    · rintro ⟨p,q⟩ hz
      obtain ⟨hpq,eq⟩ := mem_filter.mp hz
      obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp hpq
      obtain ⟨_,_,_,l,u,c,t⟩ := good p hp
      obtain ⟨_,_,_,l',u',c',t'⟩ := good q hq
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        (between l u l' u'), Nat.coprime_mul_iff_left.mpr ⟨c,c'⟩,?_⟩,
        nonsquare (prime hp) (avoid hp _) (fun h => ne (label hp hq h)),
        Nat.not_prime_mul (large hp) (large hq)⟩,mem_univ _⟩
      intro i
      exact same_sign (t i) (t' i) (congrFun eq i)
    rintro ⟨p,q⟩ h₁ ⟨r,s⟩ h₂ h
    obtain ⟨hp,hq,ne⟩ := mem_offDiag.mp (mem_filter.mp h₁).1
    obtain ⟨hr,hs,_⟩ := mem_offDiag.mp (mem_filter.mp h₂).1
    simp only [Prod.mk.injEq,decide_eq_decide] at h ⊢
    have into {t : ℕ} (ht : t ∈ P) (dv : t ∣ v p * v q) : t = r ∨ t = s := by
      rw [h.1] at dv
      exact ((prime ht).dvd_mul.mp dv).imp (label ht hr) (label ht hs)
    have ep := into hp (dvd_mul_of_dvd_left (show p ∣ v p from dvd_mul_left p _) _)
    have eq := into hq (dvd_mul_of_dvd_right (show q ∣ v q from dvd_mul_left q _) _)
    change p ≠ q at ne
    omega
  rw [card_product,card_univ,Fintype.card_bool] at le
  omega

end PrimeFactors.SmoothedCompositeSurvivors
