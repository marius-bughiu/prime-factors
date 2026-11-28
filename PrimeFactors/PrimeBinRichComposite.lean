import PrimeFactors.Primorial1481
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators

/-! Many distinct primes outside the fixed wheel {2,3} can divide one nuisance
index in a complete additive residue bin. This is an obstruction to a specified
factor shape of *each* nuisance. It makes no claim about aggregate coefficients. -/
namespace PrimeFactors.PrimeBinRichComposite
open Finset
set_option exponentiation.threshold 4096

private theorem small_dvd_six {p : ℕ} (pp : p.Prime) (small : p<5) : p∣6 := by
  interval_cases p <;> norm_num at *

private theorem missing_prime {B W : ℕ} (wp : 0<W) (short : W<primorial B) :
    ∃ p≤B, p.Prime ∧ ¬p∣W := by
  by_contra! all
  have divides : primorial B∣W := by
    apply Finset.prod_primes_dvd
    · intro l h; exact (mem_filter.mp h).2.prime
    · intro l h
      obtain ⟨hl,pr⟩ := mem_filter.mp h
      exact all l (Nat.le_of_lt_succ (mem_range.mp hl)) pr
  exact (not_le_of_gt short) (Nat.le_of_dvd wp divides)

/-- At each step the new prime divides none of the period, the old product, or
six. The size premise depends on the iteration number, not on any hidden prime. -/
theorem select {B M : ℕ} (mp : 0<M) (k : ℕ)
    (supply : ∀ j<k, 6*M*B^j < primorial B) :
    ∃ S : Finset ℕ, S.card=k ∧ (∀ p∈S, 5≤p ∧ p≤B ∧ p.Prime ∧ ¬p∣M) ∧
      S.prod id ≤ B^k ∧ (S.prod id).Coprime M := by
  induction k with
  | zero => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨S,card,good,cap,unit⟩ := ih (fun j hj => supply j (Nat.lt_succ_of_lt hj))
    have rp : 0<S.prod id := Finset.prod_pos fun p hp => (good p hp).2.2.1.pos
    have budget := (Nat.mul_le_mul_left (6*M) cap).trans_lt (supply k (Nat.lt_succ_self k))
    obtain ⟨p,pb,pp,new⟩ := missing_prime (by positivity : 0<6*M*S.prod id) budget
    have avoid : ¬p∣M := fun d => new (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d 6) _)
    have fresh : p∉S := fun h => new (dvd_mul_of_dvd_right (dvd_prod_of_mem id h) _)
    have lo : 5≤p := by
      by_contra! bad
      exact new (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (small_dvd_six pp bad) _) _)
    refine ⟨insert p S,by rw [card_insert_of_not_mem fresh,card],?_,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · exact ⟨lo,pb,pp,avoid⟩
      · exact good z h
    · rw [prod_insert fresh,pow_succ']
      exact Nat.mul_le_mul pb cap
    · rw [prod_insert fresh]
      exact Nat.coprime_mul_iff_left.mpr ⟨pp.coprime_iff_not_dvd.mpr avoid,unit⟩

/-- Select the positive CRT representative in [1,rM] and keep it in the bin.
Starting at 1 also handles the residue zero in either modulus. -/
private theorem multiple_in_bin {N M r : ℕ} (np : 0<N) (mp : 0<M) (rp : 0<r)
    (unit : r.Coprime M) : ∃ x, 0<x ∧ x≤r*M ∧ Nat.ModEq M x N ∧ r∣x := by
  let h := Nat.chineseRemainder unit (r-1) (N-1)
  let x := 1+(h:ℕ)
  have top := Nat.chineseRemainder_lt_mul unit (r-1) (N-1) rp.ne' mp.ne'
  change (h:ℕ)<r*M at top
  have hr := h.prop.1.add_left 1
  have hn := h.prop.2.add_left 1
  have fixr : 1+(r-1)=r := by omega
  have fixn : 1+(N-1)=N := by omega
  rw [fixr] at hr
  rw [fixn] at hn
  exact ⟨x,by dsimp [x]; omega,by dsimp [x]; omega,hn,(hr.dvd_iff dvd_rfl).mpr dvd_rfl⟩

/-- All selected divisors occur on the *same* off-target index. -/
theorem rich {k B N M D : ℕ} (kp : 0<k) (np : 0<N) (mp : 0<M)
    (supply : ∀ j<k, 6*M*B^j < primorial B) (room : B^k*M≤D)
    (free : ∀ p, 5≤p → p≤B → p.Prime → ¬p∣N) :
    ∃ x, 2≤x ∧ x≤D ∧ x≠N ∧ Nat.ModEq M x N ∧
      ∃ S : Finset ℕ, S.card=k ∧ (∀ p∈S, 5≤p ∧ p≤B ∧ p.Prime ∧ ¬p∣M) ∧ S.prod id ∣ x := by
  obtain ⟨S,card,good,cap,unit⟩ := select mp k supply
  have rp : 0<S.prod id := Finset.prod_pos fun p hp => (good p hp).2.2.1.pos
  obtain ⟨x,xp,top,cong,mult⟩ := multiple_in_bin np mp rp unit
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by rwa [card])
  obtain ⟨pl,pb,pp,_⟩ := good p hp
  have pd : p∣x := (dvd_prod_of_mem id hp).trans mult
  have px := Nat.le_of_dvd xp pd
  refine ⟨x,by omega,top.trans ((Nat.mul_le_mul_right _ cap).trans room),
    fun eq => free p pl pb pp (eq ▸ pd),cong,S,card,good,mult⟩

private theorem small_free {p q : ℕ} (pp : p.Prime) (qp : q.Prime)
    (pl : 2^1023≤p) (ql : 2^1023≤q) :
    ∀ l : ℕ, 5≤l → l≤1481 → l.Prime → ¬l∣p*q := by
  intro l _ lb lp div
  have small : 1481<(2:ℕ)^1023 := by decide +kernel
  rcases lp.dvd_mul.mp div with left|right
  · exact (lb.trans_lt (small.trans_le pl)).ne ((Nat.prime_dvd_prime_iff_eq lp pp).mp left)
  · exact (lb.trans_lt (small.trans_le ql)).ne ((Nat.prime_dvd_prime_iff_eq lp qp).mp right)

/-- At a period of at most 2^1024, the degree-4N bin contains a nuisance
index divisible by at least 97 distinct primes between 5 and 1481. -/
theorem full_size {p q M : ℕ} (pp : p.Prime) (qp : q.Prime) (pl : 2^1023≤p)
    (ql : 2^1023≤q) (bits : 2^2047≤p*q) (mp : 0<M) (cap : M≤2^1024) :
    ∃ x, 2≤x ∧ x≤4*(p*q) ∧ x≠p*q ∧ Nat.ModEq M x (p*q) ∧
      ∃ S : Finset ℕ, S.card=97 ∧
      (∀ l∈S, 5≤l ∧ l≤1481 ∧ l.Prime ∧ ¬l∣M) ∧ S.prod id ∣ x := by
  apply rich (by decide) (Nat.mul_pos pp.pos qp.pos) mp
  · intro j hj
    have le := Nat.pow_le_pow_right (by decide : 0<1481) (by omega : j≤96)
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 6 cap) le).trans_lt
      ((by decide +kernel : 6*(2:ℕ)^1024*1481^96<2^2048).trans Primorial1481.bound)
  · exact (Nat.mul_le_mul_left _ cap).trans
      ((by decide +kernel : 1481^97*(2:ℕ)^1024 ≤ 4*2^2047).trans (Nat.mul_le_mul_left _ bits))
  · exact small_free pp qp pl ql

/-- An offset with two distinct outside primes suffices to rule out allowing only
one distinct outside prime, regardless of the exponents in that proposed shape. -/
theorem two_outside {p q M : ℕ} (pp : p.Prime) (qp : q.Prime) (pl : 2^1023≤p)
    (ql : 2^1023≤q) (bits : p*q<2^2048) (mp : 0<M) (room : 1481^2*M≤4*(p*q)) :
    ∃ x, 2≤x ∧ x≤4*(p*q) ∧ x≠p*q ∧ Nat.ModEq M x (p*q) ∧
      ∃ S : Finset ℕ, S.card=2 ∧
      (∀ l∈S, 5≤l ∧ l≤1481 ∧ l.Prime ∧ ¬l∣M) ∧ S.prod id ∣ x := by
  apply rich (by decide) (Nat.mul_pos pp.pos qp.pos) mp _ room (small_free pp qp pl ql)
  intro j hj
  have upper := Nat.pow_le_pow_right (by decide : 0<1481) (by omega : j≤1)
  rw [pow_one] at upper
  have ratio := Nat.mul_le_mul_right M (by decide +kernel : 4*(6*1481)≤1481^2)
  have low : 6*M*1481≤p*q := by nlinarith only [ratio,room]
  exact (Nat.mul_le_mul_left (6*M) upper).trans_lt (low.trans_lt (bits.trans Primorial1481.bound))

end PrimeFactors.PrimeBinRichComposite
