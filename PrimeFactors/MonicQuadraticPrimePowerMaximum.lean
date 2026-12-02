import PrimeFactors.MonicQuadraticRootCount
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # Sharp upper bounds for monic quadratics at prime powers

The two candidate residue classes at an even prime-power exponent either
coincide or both lift to a finer modulus. The prime two is included. -/
namespace PrimeFactors.MonicQuadraticPrimePowerMaximum

open Finset MonicQuadraticRootCount
open private shifts translated from PrimeFactors.MonicQuadraticRootCount

private theorem split_power {p : ℕ} (hp : p.Prime) {u v i j : ℕ}
    (prod : p^(i+j+1)∣u*v) : p^(i+1)∣u ∨ p^(j+1)∣v := by
  by_cases hu : u=0
  · exact Or.inl (hu ▸ dvd_zero _)
  by_cases hv : v=0
  · exact Or.inr (hv ▸ dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hu hv),Nat.factorization_mul hu hv,
    Finsupp.add_apply] at prod
  rw [hp.pow_dvd_iff_le_factorization hu,hp.pow_dvd_iff_le_factorization hv]
  omega

private noncomputable def lane (d m a : ℕ) := (range d).filter fun z=>m∣z+a

private theorem lane_le {d m S : ℕ} (mp : 0<m) (decomp : d=S*m) (a : ℕ) :
    (lane d m a).card≤S := by
  rw [←card_range S]
  apply card_le_card_of_injOn (s:=lane d m a) (t:=range S) (fun z=>z/m)
  · intro z hz
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr ((mem_range.mp (mem_filter.mp hz).1).trans_eq decomp))
  · intro x hx y hy quo
    change x/m=y/m at quo
    have same := Nat.ModEq.add_right_cancel' a ((Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2).symm)
    calc x=x%m+m*(x/m) := (Nat.mod_add_div ..).symm
         _ = y%m+m*(y/m) := by rw [show x%m=y%m from same,quo]
         _ = y := Nat.mod_add_div ..

private theorem cover {d m a : ℕ} (rule : ∀ z, d∣z*(z+a) → m∣z ∨ m∣z+a) :
    shifts d a⊆lane d m 0∪lane d m a := by
  intro z hz
  obtain ⟨hl,hd⟩:=mem_filter.mp hz
  rcases rule z hd with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hl,by simpa only [add_zero] using h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hl,h⟩)

/-- At odd exponent 2j+1 the ceiling is 2p^j. -/
theorem odd {p : ℕ} (hp : p.Prime) (j : ℕ) (b c : ℤ) :
    (roots (p^(2*j+1)) b c).card≤2*p^j := by
  by_cases filled : (roots (p^(2*j+1)) b c).Nonempty
  · obtain ⟨a,mapped,_⟩:=translated (pow_pos hp.pos _) b c filled
    have dec : p^(2*j+1)=p^j*p^(j+1):=by rw [←pow_add]; congr 1; omega
    have one := lane_le (pow_pos hp.pos (j+1)) dec
    have sub:=cover (d:=p^(2*j+1)) (m:=p^(j+1)) (a:=a) (fun z h=>
      split_power hp (by simpa only [two_mul] using h))
    exact (mapped.trans ((card_le_card sub).trans (card_union_le ..))).trans
      ((Nat.add_le_add (one 0) (one a)).trans_eq (two_mul ..).symm)
  · rw [not_nonempty_iff_eq_empty.mp filled,card_empty]; exact Nat.zero_le _

/-- At even exponent 2j the ceiling is p^j, with no exception at p=2. -/
theorem even {p : ℕ} (hp : p.Prime) (j : ℕ) (b c : ℤ) :
    (roots (p^(2*j)) b c).card≤p^j := by
  cases j with
  | zero=> simpa only [mul_zero,pow_zero] using (card_le_card (filter_subset _ (range 1)) :
              (roots 1 b c).card≤(range 1).card)
  | succ k=>
    let d:=p^(2*(k+1))
    by_cases filled : (roots d b c).Nonempty
    · obtain ⟨a,mapped,_⟩:=translated (pow_pos hp.pos _) b c filled
      have rule {z : ℕ} (h : d∣z*(z+a)) :
          (p^(k+1)∣z ∨ p^(k+2)∣z+a) ∧ (p^(k+2)∣z ∨ p^(k+1)∣z+a) := by
        have h1 : p^(k+(k+1)+1)∣z*(z+a):=by simpa only [d,show 2*(k+1)=k+(k+1)+1 by omega] using h
        have h2 : p^((k+1)+k+1)∣z*(z+a):=by simpa only [d,show 2*(k+1)=(k+1)+k+1 by omega] using h
        exact ⟨split_power hp h1,split_power hp h2⟩
      have dv : p^(k+1)∣p^(k+2):=pow_dvd_pow _ (by omega)
      by_cases common : p^(k+1)∣a
      · have sub : shifts d a⊆lane d (p^(k+1)) 0 := by
          intro z hz
          have rz:=rule (mem_filter.mp hz).2
          have div : p^(k+1)∣z:=rz.1.elim id fun h=>(Nat.dvd_add_iff_left common).mpr (dv.trans h)
          exact mem_filter.mpr ⟨(mem_filter.mp hz).1,by simpa only [add_zero] using div⟩
        have dec : d=p^(k+1)*p^(k+1):=by unfold d; rw [two_mul,pow_add]
        exact mapped.trans ((card_le_card sub).trans (lane_le (pow_pos hp.pos _) dec 0))
      · have sub:=cover (d:=d) (m:=p^(k+2)) (a:=a) (fun z h=>by
          obtain ⟨h1,h2⟩:=rule h
          rcases h1 with h1|h1
          · rcases h2 with h2|h2
            · exact Or.inl h2
            · exact (common ((Nat.dvd_add_iff_right h1).mpr h2)).elim
          · exact Or.inr h1)
        have dec : d=p^k*p^(k+2):=by unfold d; rw [←pow_add]; congr 1; omega
        have one:=lane_le (pow_pos hp.pos (k+2)) dec
        have cap : p^k+p^k≤p^(k+1):=by
          rw [←two_mul,pow_succ]; simpa only [Nat.mul_comm] using Nat.mul_le_mul_right (p^k) hp.two_le
        have lim:=(Nat.add_le_add (one 0) (one a)).trans cap
        exact (mapped.trans ((card_le_card sub).trans (card_union_le ..))).trans lim
    · change (roots d b c).card≤_
      rw [not_nonempty_iff_eq_empty.mp filled,card_empty]; exact Nat.zero_le _

end PrimeFactors.MonicQuadraticPrimePowerMaximum
