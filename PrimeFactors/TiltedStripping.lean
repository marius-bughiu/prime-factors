import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-! Strip a known factorization of L from w = u^h with w^L = 1.
Each supplied prime, including repetitions, costs at most one power and gcd.
A proper gcd stops the scan. A clean pass certifies the same exact order at
both primes, giving a public residue class for the unknown factor sum. -/
namespace PrimeFactors.TiltedStripping

variable {N p q : ℕ}

/-- The representative is reduced before taking a gcd. -/
noncomputable def probe (w : (ZMod N)ˣ) (e : ℕ) : ℕ :=
  ((w : ZMod N)^e - 1).val.gcd N

/-- Left returns a factor. Right returns the surviving exponent. -/
noncomputable def scan (w : (ZMod N)ˣ) (d : ℕ) : List ℕ → ℕ ⊕ ℕ
  | [] => .inr d
  | r :: rs =>
    let g := probe w (d/r)
    if g = N then scan w (d/r) rs
    else if g = 1 then scan w d rs
    else .inl g

/-- Every surviving exponent still kills the given unit raised to h at the
whole modulus. This implication does not require the prime-list checks. -/
theorem scan_kills {h L d : ℕ} {u : (ZMod N)ˣ} {rs : List ℕ}
    (survives : scan (u^h) L rs = .inr d) (witness : u^(L*h) = 1) :
    u^(h*d) = 1 := by
  rw [Nat.mul_comm L h, pow_mul] at witness
  rw [pow_mul]
  induction rs generalizing L with
  | nil =>
    have eq : L = d := Sum.inr.inj survives
    exact eq ▸ witness
  | cons r rs ih =>
    rw [scan] at survives
    split at survives
    · rename_i full
      apply ih survives
      have div := Nat.gcd_eq_right_iff_dvd.mp full
      have zero : (((u^h : (ZMod N)ˣ) : ZMod N)^(L/r) - 1).val = 0 := by
        by_cases nz : N = 0
        · subst N
          exact Nat.zero_dvd.mp div
        letI : NeZero N := ⟨nz⟩
        exact Nat.eq_zero_of_dvd_of_lt div (ZMod.val_lt _)
      apply Units.ext
      exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp zero)
    · split at survives
      · exact ih survives witness
      · contradiction

/-- The unknown reduction is used only in the proof. -/
noncomputable def localUnit (w : (ZMod N)ˣ) (div : p ∣ N) : (ZMod p)ˣ :=
  Units.map (ZMod.castHom div (ZMod p)).toMonoidHom w

private theorem local_test [NeZero N] (w : (ZMod N)ˣ) (div : p ∣ N) (e : ℕ) :
    p ∣ probe w e ↔ orderOf (localUnit w div) ∣ e := by
  let f := ZMod.castHom div (ZMod p)
  rw [probe, Nat.dvd_gcd_iff, and_iff_left div, ← ZMod.natCast_zmod_eq_zero_iff_dvd,
    ← map_natCast f, ZMod.natCast_zmod_val, map_sub, map_pow, map_one, sub_eq_zero,
    orderOf_dvd_iff_pow_eq_one, Units.ext_iff]
  rfl

/-- The unprocessed factors still cover every excess prime power. -/
private def Covers (o d k : ℕ) : Prop := o ∣ d ∧ d ∣ o*k

private theorem keep {o d k r : ℕ} (od : Covers o d (r*k)) (op : 0 < o)
    (prime : r.Prime) (miss : ¬o ∣ d/r) : Covers o d k := by
  obtain ⟨c, hc⟩ := od.1
  have notdiv : ¬r ∣ c := by
    rintro ⟨a, ha⟩
    apply miss
    rw [hc, ha, show o*(r*a)=r*(o*a) by ring, Nat.mul_div_cancel_left _ prime.pos]
    exact dvd_mul_right ..
  have cv := od.2
  rw [hc] at cv
  have ck := (prime.coprime_iff_not_dvd.mpr notdiv).symm.dvd_of_dvd_mul_left
    ((Nat.mul_dvd_mul_iff_left op).mp cv)
  exact ⟨od.1, hc.symm ▸ Nat.mul_dvd_mul_left o ck⟩

private theorem cut {o d k r : ℕ} (od : Covers o d (r*k))
    (prime : r.Prime) (rd : r ∣ d) (hit : o ∣ d/r) : Covers o (d/r) k := by
  refine ⟨hit, (Nat.mul_dvd_mul_iff_left prime.pos).mp ?_⟩
  rw [Nat.mul_div_cancel' rd, mul_left_comm]
  exact od.2

private theorem exact_order {o d : ℕ} (od : Covers o d 1) : o = d :=
  Nat.dvd_antisymm od.1 (by simpa only [mul_one] using od.2)

private theorem local_pos (w : (ZMod N)ˣ) (div : p ∣ N) :
    0 < orderOf (localUnit w div) := by
  exact orderOf_pos _

private theorem scan_correct [NeZero N] (hp : p.Prime) (hq : q.Prime)
    (dp : p ∣ N) (dq : q ∣ N) (w : (ZMod N)ˣ) (d : ℕ) (rs : List ℕ)
    (primes : ∀ r ∈ rs, Nat.Prime r) (tail : rs.prod ∣ d)
    (left : Covers (orderOf (localUnit w dp)) d rs.prod)
    (right : Covers (orderOf (localUnit w dq)) d rs.prod) :
    match scan w d rs with
    | .inl g => 1 < g ∧ g < N ∧ g ∣ N
    | .inr t => t ∣ d ∧ orderOf (localUnit w dp) = t ∧ orderOf (localUnit w dq) = t := by
  induction rs generalizing d with
  | nil => exact ⟨dvd_rfl, exact_order left, exact_order right⟩
  | cons r rs ih =>
    have prime := primes r List.mem_cons_self
    have rest (s : ℕ) (hs : s ∈ rs) := primes s (List.mem_cons_of_mem _ hs)
    rw [List.prod_cons] at left right tail
    have rd : r ∣ d := dvd_trans (dvd_mul_right ..) tail
    rw [scan]
    by_cases full : probe w (d/r) = N
    · rw [if_pos full]
      have smaller : rs.prod ∣ d/r := by
        apply (Nat.mul_dvd_mul_iff_left prime.pos).mp
        rw [Nat.mul_div_cancel' rd]
        exact tail
      have rec := ih (d/r) rest smaller
        (cut left prime rd ((local_test w dp _).mp (full.symm ▸ dp)))
        (cut right prime rd ((local_test w dq _).mp (full.symm ▸ dq)))
      cases test : scan w (d/r) rs with
      | inl g => rw [test] at rec; exact rec
      | inr t =>
        rw [test] at rec
        exact ⟨dvd_trans rec.1 (Nat.div_dvd_of_dvd rd), rec.2⟩
    rw [if_neg full]
    by_cases cop : probe w (d/r) = 1
    · rw [if_pos cop]
      apply ih d rest (dvd_trans (dvd_mul_left ..) tail)
      · apply keep left (local_pos w dp) prime
        rw [← local_test, cop]
        exact fun e => hp.ne_one (Nat.dvd_one.mp e)
      · apply keep right (local_pos w dq) prime
        rw [← local_test, cop]
        exact fun e => hq.ne_one (Nat.dvd_one.mp e)
    rw [if_neg cop]
    have dv : probe w (d/r) ∣ N := Nat.gcd_dvd_right ..
    have pn := Nat.pos_of_ne_zero (NeZero.ne N)
    have le := Nat.le_of_dvd pn dv
    have pg := Nat.pos_of_dvd_of_pos dv pn
    exact ⟨by omega, by omega, dv⟩

private theorem initial {L : ℕ} (w : (ZMod N)ˣ) (div : p ∣ N) (kill : w^L = 1) :
    Covers (orderOf (localUnit w div)) L L := by
  refine ⟨orderOf_dvd_of_pow_eq_one ?_, dvd_mul_left ..⟩
  let f := Units.map (ZMod.castHom div (ZMod p)).toMonoidHom
  change (f w)^L = 1
  rw [← map_pow, kill, map_one]

private theorem ambient (hp : p.Prime) (x : (ZMod p)ˣ) : orderOf x ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  exact orderOf_dvd_of_pow_eq_one (ZMod.units_pow_card_sub_one_eq_one p x)

/-- A pair of equal orders forces a square modulus on the sum. -/
theorem square_modulus {d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (dp : d ∣ p-1) (dq : d ∣ q-1) :
    d^2 ∣ p*q+1-(p+q) ∧ p+q ≡ p*q+1 [MOD d^2] := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  rw [Nat.succ_sub_one] at dp dq
  rw [show (a+1)*(b+1)+1=(a+1+(b+1))+a*b by ring,
      Nat.modEq_iff_dvd' (Nat.le_add_right ..), Nat.add_sub_cancel_left, pow_two]
  exact ⟨Nat.mul_dvd_mul dp dq, Nat.mul_dvd_mul dp dq⟩

/-- One pass over any supplied prime factorization of L, including repeated
factors. Only the public product, u, h and the list are used by the scan.
The witness also works at h=0, when the surviving order is trivial. -/
theorem strip_or_split {h L : ℕ} (hp : p.Prime) (hq : q.Prime) (u : (ZMod (p*q))ˣ)
    (witness : u^(L*h) = 1) (rs : List ℕ) (product : rs.prod = L)
    (primes : ∀ r ∈ rs, Nat.Prime r) :
    match scan (u^h) L rs with
    | .inl g => 1 < g ∧ g < p*q ∧ g ∣ p*q
    | .inr d =>
      0 < d ∧ d ∣ L ∧ orderOf (localUnit (u^h) (dvd_mul_right p q)) = d ∧
      orderOf (localUnit (u^h) (dvd_mul_left q p)) = d ∧
      d ∣ p-1 ∧ d ∣ q-1 ∧ d^2 ∣ p*q+1-(p+q) ∧ p+q ≡ p*q+1 [MOD d^2] := by
  letI : NeZero (p*q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have kill : (u^h)^L = 1 := by rw [←pow_mul, Nat.mul_comm h L, witness]
  have dp := dvd_mul_right p q
  have dq := dvd_mul_left q p
  have out := scan_correct hp hq dp dq (u^h) L rs primes (dvd_of_eq product)
    (by rw [product]; exact initial _ _ kill) (by rw [product]; exact initial _ _ kill)
  cases eq : scan (u^h) L rs with
  | inl g => rw [eq] at out; exact out
  | inr d =>
    rw [eq] at out
    obtain ⟨dl,op,oq⟩ := out
    have dpp : d ∣ p-1 := op ▸ ambient hp _
    have dqq : d ∣ q-1 := oq ▸ ambient hq _
    exact ⟨op ▸ local_pos _ dp, dl, op, oq, dpp, dqq, square_modulus hp hq dpp dqq⟩

/-- All candidates below U in the recovered residue class. -/
noncomputable def sums (N d U : ℕ) : Finset ℕ :=
  ((Finset.range ((U-1)/d^2 + 1)).image (fun i => (N+1) % d^2 + d^2*i)).filter (· < U)

theorem mem_sums {d U : ℕ} (bound : p+q < U) (same : p+q ≡ p*q+1 [MOD d^2]) :
    p+q ∈ sums (p*q) d U := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p+q)/d^2,
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩, bound⟩
  change (p+q) % d^2 = (p*q+1) % d^2 at same
  rw [← same, Nat.mod_add_div]

theorem card_sums (N d U : ℕ) : (sums N d U).card ≤ (U-1)/d^2 + 1 := by
  apply (Finset.card_filter_le ..).trans
  exact Finset.card_image_le.trans (Finset.card_range _).le

set_option exponentiation.threshold 4096 in
/-- Distinct factors leave a strict upper endpoint. The exact rounded bound
therefore needs at most 2^405 candidates, including the first residue. -/
theorem bounded_sums {d : ℕ} (distinct : p ≠ q) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (large : 2^310 ≤ d) (same : p+q ≡ p*q+1 [MOD d^2]) :
    p+q ∈ sums (p*q) d (2^1025) ∧ (sums (p*q) d (2^1025)).card ≤ 2^405 := by
  have small : p+q < 2^1025 := by
    rw [show (2:ℕ)^1025=2^1024+2^1024 by decide +kernel]
    omega
  have big : 2^620 ≤ d^2 := by
    rw [show (2:ℕ)^620=(2^310)^2 by decide +kernel]
    exact Nat.pow_le_pow_left large 2
  refine ⟨mem_sums small same, (card_sums _ _ _).trans ?_⟩
  have h : (2^1025-1)/d^2 ≤ (2^1025-1)/2^620 := Nat.div_le_div_left big (by decide +kernel)
  exact (Nat.succ_le_succ h).trans (by decide +kernel)

end PrimeFactors.TiltedStripping
