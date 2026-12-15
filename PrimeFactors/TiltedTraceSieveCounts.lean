import PrimeFactors.TwoCharacterWindow
import PrimeFactors.AffineNonsquareSign

/-! A finite bilinear character bound for the stationary-weight rectangle.
The only external analytic input is the explicit interval Pólya–Vinogradov
estimate, represented by TwoCharacterWindow.PublishedPV. -/
namespace PrimeFactors.TiltedTraceSieveCounts

open Finset TwoCharacterWindow ReciprocalSumCharacter

private theorem abs_jac (a : ℤ) (d : ℕ) : |jacobiSym a d| ≤ 1 := by
  rcases jacobiSym.trichotomy a d with h|h|h <;> rw [h] <;> decide

private theorem whole {d : ℕ} [NeZero d] (negative : ∃ x, char d x = -1) (s : ℕ) :
    total d s 1 d = 0 := by
  obtain ⟨a,ha⟩ := negative
  have cop : a.Coprime d := by
    by_contra bad
    have hz : char d a = 0 := jacobiSym.eq_zero_iff.mpr ⟨NeZero.ne d,
      by simpa only [Int.gcd_natCast_natCast] using bad⟩
    omega
  let v := ZMod.unitOfCoprime a cop
  have neg : sign (v : ZMod d) = -1 := by
    rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, sign_cast]
    exact ha
  let e : Equiv.Perm (ZMod d) :=
    ⟨fun x => (v : ZMod d)*x,fun x => (↑v⁻¹ : ZMod d)*x,
     fun x => by simp [←mul_assoc],fun x => by simp [←mul_assoc]⟩
  have perm := Equiv.sum_comp e (sign (d:=d))
  change (∑ x : ZMod d, sign ((v:ZMod d)*x)) = ∑ x : ZMod d, sign x at perm
  simp only [sign_mul,neg,neg_one_mul,sum_neg_distrib] at perm
  have vanish : ∑ x : ZMod d, sign x = 0 := by omega
  calc
    total d s 1 d = ∑ x : ZMod d, sign ((s:ZMod d)+x) := by
      refine sum_bij (fun i _ => (i:ZMod d)) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro a ha b hb eq
        simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha),
          Nat.mod_eq_of_lt (mem_range.mp hb)] using congrArg ZMod.val eq
      · exact fun x _ => ⟨x.val,mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
      · intro i _
        simpa [char] using (sign_cast (d:=d) ((s+i:ℕ):ℤ)).symm
    _ = _ := (Equiv.sum_comp (Equiv.addLeft (s:ZMod d)) sign).trans vanish

private theorem short {d : ℕ} [NeZero d] (negative : ∃ x, char d x = -1) (s len : ℕ) :
    |total d s 1 len| ≤ (d:ℤ) := by
  induction len using Nat.strong_induction_on generalizing s with
  | h len ih =>
    by_cases small : len < d
    · have h := (abs_sum_le_sum_abs (fun i => char d (s+1*i)) (range len)).trans
        (sum_le_sum (fun i _ => abs_jac (s+1*i:ℕ) d))
      exact h.trans (by simp; omega)
    have pos := NeZero.pos d
    have decomp : total d s 1 len = total d s 1 d + total d (s+d) 1 (len-d) := by
      unfold total
      conv_lhs => rw [show len=d+(len-d) by omega,sum_range_add]
      simp only [one_mul,add_assoc]
    rw [decomp,whole negative,zero_add]
    exact ih (len-d) (by omega) _

/-- On every unit-step progression the Jacobi sum costs at most
66 times the square root of the modulus. Small moduli use complete periods. -/
theorem progression (pv : PublishedPV) {d step : ℕ}
    (odd : Odd d) (ns : ¬ IsSquare d) (bits : d ≤ 2^406) (cop : step.Coprime d)
    (s len : ℕ) : (|total d s step len|:ℝ) ≤ 66*Real.sqrt d := by
  have pos := odd.pos
  letI : NeZero d := ⟨pos.ne'⟩
  have neg : ∃ x, char d x = -1 := AffineNonsquareSign.nonprincipal odd ns
  obtain ⟨t,eq⟩ := progression_eq s step len cop
  rw [← Int.cast_abs,eq,Int.cast_abs]
  by_cases large : 1000 ≤ d
  · apply (pv d (by omega) odd neg t len).trans
    have db : (d:ℝ) ≤ (2:ℝ)^406 := by exact_mod_cast bits
    have lg := Real.log_le_log (show 0<(d:ℝ) by exact_mod_cast pos) db
    rw [Real.log_pow] at lg
    have pi : (3.1415:ℝ) ≤ Real.pi := Real.pi_gt_d4.le
    have sqrtTwo : (1.414:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have den : (4.44:ℝ) ≤ Real.pi*Real.sqrt 2 :=
      (by norm_num : (4.44:ℝ) ≤ 3.1415*1.414).trans (mul_le_mul pi sqrtTwo (by norm_num) Real.pi_pos.le)
    have frac : (Real.log d+6)/(Real.pi*Real.sqrt 2) ≤ 65 := by
      apply (div_le_iff₀ (by positivity)).mpr
      norm_num at lg
      linarith [Real.log_two_lt_d9]
    rw [mul_comm (66:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  · have le : (|total d t 1 len|:ℝ) ≤ d := by exact_mod_cast short neg t len
    apply le.trans
    have rs : Real.sqrt d ≤ 66 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by
      have h : (d:ℝ) < 1000 := by exact_mod_cast Nat.lt_of_not_ge large
      linarith⟩)
    simpa [Real.mul_self_sqrt (Nat.cast_nonneg d)] using
      mul_le_mul_of_nonneg_right rs (Real.sqrt_nonneg (d:ℝ))

private theorem jac_product (x : ℤ) (s : Finset ℕ) (pos : ∀ p ∈ s, 1 < p) :
    (∏ p ∈ s, jacobiSym x p) = jacobiSym x (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | @insert p s hp ih =>
    have pp := pos p (mem_insert_self ..)
    have ps : ∀ q ∈ s, 1 < q := fun q h => pos q (mem_insert_of_mem h)
    rw [prod_insert hp,prod_insert hp,ih ps,jacobiSym.mul_right' _ (by omega)
      (prod_pos (fun q h => (show 0<1 by decide).trans (ps q h))).ne']

private theorem bilinear (pv : PublishedPV) {d : ℕ} (co : Nat.Coprime 12 d)
    (ns : ¬ IsSquare d) (bits : d ≤ 2^406) (a b U V : ℕ) (n : ℤ) :
    jacobiSym n d * total d a 12 U * total d b 12 V ≤ 66^2 * (d:ℤ) := by
  have odd := Nat.coprime_two_left.mp (co.of_dvd_left (by decide : 2 ∣ 12))
  have p := mul_le_mul (progression pv odd ns bits co a U) (progression pv odd ns bits co b V)
    (abs_nonneg _) (by positivity)
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (Nat.cast_nonneg d), ← sq] at p
  have le : |total d a 12 U| * |total d b 12 V| ≤ 66^2 * (d:ℤ) := by exact_mod_cast p
  apply (le_abs_self _).trans
  rw [mul_assoc,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (by positivity) (abs_jac n d)).trans le

/-- Summing the local root majorant over the two independent progressions
costs their area plus one product of local errors. Every nonempty subset
uses its own odd nonsquare conductor. The starts can be shifted by complete
periods so that signed weights are represented by natural numbers. -/
theorem rectangle (pv : PublishedPV) (s : Finset ℕ)
    (large : ∀ p ∈ s, 1 < p) (sf : Squarefree (∏ p ∈ s, p))
    (cop : Nat.Coprime 12 (∏ p ∈ s, p)) (bits : (∏ p ∈ s, p) ≤ 2^406)
    (a b U V : ℕ) (n : ℤ) :
    (∑ i ∈ range U, ∑ j ∈ range V, ∏ p ∈ s,
      (1+jacobiSym (n*↑(a+12*i:ℕ)*↑(b+12*j:ℕ)) p)) ≤
        (U:ℤ)*V + 66^2 * ∏ p ∈ s, (1+(p:ℤ)) := by
  let term (t : Finset ℕ) := jacobiSym n (∏ p ∈ t, p) *
    total (∏ p ∈ t, p) a 12 U * total (∏ p ∈ t, p) b 12 V
  have expand : (∑ i ∈ range U, ∑ j ∈ range V, ∏ p ∈ s,
      (1+jacobiSym (n*↑(a+12*i:ℕ)*↑(b+12*j:ℕ)) p)) = ∑ t ∈ s.powerset, term t := by
    simp_rw [prod_one_add]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro t ht
    have pos : ∀ p ∈ t, 1 < p := fun p hp => large p (mem_powerset.mp ht hp)
    simp_rw [jac_product _ t pos]
    rw [sum_comm]
    simp only [jacobiSym.mul_left,term,total,char,mul_sum,sum_mul]
  rw [expand]
  calc
    _ ≤ ∑ t ∈ s.powerset,
          ((if t=∅ then (U:ℤ)*V else 0) + 66^2 * ∏ p ∈ t, (p:ℤ)) := by
      apply sum_le_sum
      intro t ht
      by_cases empty : t=∅
      · simp [empty,term,total,char,jacobiSym.one_right]
      rw [if_neg empty,zero_add,← Nat.cast_prod]
      have sub := mem_powerset.mp ht
      have div := prod_dvd_prod_of_subset t s (fun p : ℕ => p) sub
      have bound := Nat.le_of_dvd (prod_pos fun p hp => (show 0<1 by decide).trans (large p hp)) div
      apply bilinear pv (cop.of_dvd_right div) _ (bound.trans bits)
      obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr empty
      have pos := large p (sub hp)
      have lo := Nat.le_of_dvd (prod_pos fun q hq => (show 0<1 by decide).trans (large q (sub hq)))
        (dvd_prod_of_mem (fun q : ℕ => q) hp)
      rintro ⟨x,hx⟩
      have unit := (sf.squarefree_of_dvd div) x hx.symm.dvd
      have one : x=1 := Nat.isUnit_iff.mp unit
      rw [hx,one,one_mul] at lo
      exact (not_le_of_gt pos) lo
    _ = _ := by rw [sum_add_distrib,←mul_sum,←prod_one_add]; simp

end PrimeFactors.TiltedTraceSieveCounts
