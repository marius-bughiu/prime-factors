import PrimeFactors.TiltedTrial
import PrimeFactors.TiltedPrimes
import PrimeFactors.TiltedBSGS
import Mathlib.Algebra.GCDMonoid.Finset

/-! A deterministic choice for the weighted search. A short global
return gives a fully factored multiple of the order of the original
base. Either one stripping step splits the product or the exact
common orders accumulate into a large modulus for the sum. -/
namespace PrimeFactors.TiltedDeterministic
open TiltedStripping TiltedPrimes TiltedTraceBand
set_option exponentiation.threshold 2048

private theorem list_length (rs : List ℕ) (pr : ∀ r ∈ rs, Nat.Prime r) :
    2^rs.length ≤ rs.prod := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.length_cons,List.prod_cons,pow_succ,mul_comm]
    exact Nat.mul_le_mul (pr r (by simp)).two_le
      (ih fun a ha => pr a (by simp [ha]))

/-- Factor the return index only. The other 130 factors are fixed. -/
noncomputable def factors (h : ℕ) := stridePrimes ++ h.primeFactorsList

theorem factors_spec {h : ℕ} (pos : 0 < h) (small : h ≤ 2*height) :
    (factors h).prod = (24*modulus^2)*h ∧ (∀ r ∈ factors h, Nat.Prime r) ∧
    (factors h).length ≤ 536 ∧ h.sqrt < 2^204 := by
  have pm : ∀ r ∈ h.primeFactorsList, Nat.Prime r :=
    fun _ hr => Nat.prime_of_mem_primeFactorsList hr
  have sz := list_length _ pm
  rw [Nat.prod_primeFactorsList pos.ne'] at sz
  have lt : h < 2^407 := lt_of_le_of_lt small (by decide +kernel)
  have short : h.primeFactorsList.length < 407 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (sz.trans_lt lt)
  unfold factors
  refine ⟨?_,?_,?_,Nat.sqrt_lt.mpr (lt.trans (by decide +kernel))⟩
  · rw [List.prod_append,stridePrimes_spec.1,Nat.prod_primeFactorsList pos.ne']
  · intro r hr
    exact (List.mem_append.mp hr).elim (stridePrimes_spec.2.1 r) (pm r)
  · rw [List.length_append,stridePrimes_spec.2.2]
    omega

variable {p q : ℕ}

/-- Strip the entire killing exponent, keeping the contribution from
the return index as well as that from the stride. -/
theorem full_order (hp : p.Prime) (hq : q.Prime) (u : (ZMod (p*q))ˣ)
    {h : ℕ} (pos : 0 < h) (small : h ≤ 2*height)
    (kill : (u^(24*modulus^2 : ℕ))^h = 1) :
    match scan u ((24*modulus^2)*h) (factors h) with
    | .inl g => 1 < g ∧ g < p*q ∧ g ∣ p*q
    | .inr d => 0 < d ∧ d ∣ p-1 ∧ d ∣ q-1 ∧ orderOf (localUnit u (dvd_mul_right p q)) = d ∧
        orderOf (localUnit u (dvd_mul_left q p)) = d := by
  rw [←pow_mul] at kill
  have list := factors_spec pos small
  have spec := strip_or_split (h:=1) (L:=24*modulus^2*h) hp hq u (by rw [mul_one]; exact kill)
    (factors h) list.1 list.2.1
  rw [pow_one] at spec
  cases eq : scan u (24*modulus^2*h) (factors h) with
  | inl g => rw [eq] at spec; exact spec
  | inr d =>
    rw [eq] at spec
    obtain ⟨dp,_,op,oq,lp,lq,_⟩ := spec
    exact ⟨dp,lp,lq,op,oq⟩

/-- All 450 early returns cannot leave a small joint order. The
algorithm computes the lcm from public scan outputs. The two hidden
group orders occur only in the proof. -/
theorem joint (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q)))
    (h d : ℕ → ℕ) (returns : ∀ a ∈ bases, 0 < h a ∧ h a ≤ 2*height ∧
      (u a ^ (24*modulus^2 : ℕ))^(h a) = 1 ∧
      scan (u a) (24*modulus^2*h a) (factors (h a)) = .inr (d a)) :
    let D := bases.lcm d
    2^310 < D ∧ D ∣ p-1 ∧ D ∣ q-1 ∧
      p+q ∈ sums (p*q) D (2^1025) ∧ (sums (p*q) D (2^1025)).card ≤ 2^405 := by
  intro D
  have cert (a : ℕ) (ha : a ∈ bases) :
      d a ∣ p-1 ∧ d a ∣ q-1 ∧ orderOf (localUnit (u a) (dvd_mul_right p q)) = d a := by
    obtain ⟨pos,small,kill,scanEq⟩ := returns a ha
    have order := full_order hp hq (u a) pos small kill
    rw [scanEq] at order
    obtain ⟨_,dp,dq,op,_⟩ := order
    exact ⟨dp,dq,op⟩
  have dp : D ∣ p-1 := Finset.lcm_dvd fun a ha => (cert a ha).1
  have dq : D ∣ q-1 := Finset.lcm_dvd fun a ha => (cert a ha).2.1
  have pos := Nat.pos_of_dvd_of_pos dp (Nat.sub_pos_of_lt hp.one_lt)
  have large : 2^310 < D := by
    apply exponent_bound hp width pos (fun a => localUnit (u a) (dvd_mul_right p q))
    · intro a ha
      change ZMod.castHom (dvd_mul_right p q) (ZMod p) (u a : ZMod (p*q)) = _
      rw [lift a ha,map_natCast]
    · intro a ha
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [(cert a ha).2.2]
      exact Finset.dvd_lcm ha
  exact ⟨large,dp,dq,bounded_sums ne bp bq large.le (square_modulus hp hq dp dq).2⟩

/-- All 450 input residues are units by the factor size promise. -/
theorem lifts (hp : p.Prime) (hq : q.Prime) (width : 2^1023 ≤ p) (ord : p ≤ q) :
    ∃ u : ℕ → (ZMod (p*q))ˣ, ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q)) := by
  refine ⟨fun a => if h : a.Coprime (p*q) then ZMod.unitOfCoprime a h else 1,?_⟩
  intro a ha
  have ap : a < p := (bases_size ha).trans_lt ((by decide +kernel : 4096 < 2^1023).trans_le width)
  have cop : a.Coprime (p*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes (bases_prime ha) hp).mpr ap.ne,
     (Nat.coprime_primes (bases_prime ha) hq).mpr (ap.trans_le ord).ne⟩
  simp only [dif_pos cop,ZMod.coe_unitOfCoprime]

open TiltedBSGS

/-- Exhausting the fixed list with an insufficient combined order is
impossible. The three outcomes are a base suitable for miss_preflight,
a proper gcd from the order scan, or a bounded list of ordinary sums. -/
theorem alternatives (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (width : 2^1023 ≤ p) (bp : p ≤ 2^1024) (bq : q ≤ 2^1024)
    (u : ℕ → (ZMod (p*q))ˣ) (lift : ∀ a ∈ bases, (u a : ZMod (p*q)) = (a : ZMod (p*q))) :
    let L := 24*modulus^2
    (∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) (2^203) (11*2^200) height j k) ∨
    (∃ a ∈ bases, ∃ h g : ℕ, 0 < h ∧ h ≤ 2*height ∧ (u a ^ L)^h = 1 ∧
      scan (u a) (L*h) (factors h) = .inl g ∧ 1 < g ∧ g < p*q ∧ g ∣ p*q) ∨
    ∃ h d : ℕ → ℕ, (∀ a ∈ bases, 0 < h a ∧ h a ≤ 2*height ∧ (u a ^ L)^(h a) = 1 ∧
      scan (u a) (L*h a) (factors (h a)) = .inr (d a)) ∧
      p+q ∈ sums (p*q) (bases.lcm d) (2^1025) ∧
      (sums (p*q) (bases.lcm d) (2^1025)).card ≤ 2^405 := by
  classical
  intro L
  by_cases miss : ∃ a ∈ bases, ¬∃ j k, Hit (u a ^ L) (2^203) (11*2^200) height j k
  · exact Or.inl miss
  right
  push_neg at miss
  have ret (a : ℕ) (ha : a ∈ bases) : ∃ h : ℕ, 0 < h ∧ h ≤ 2*height ∧ (u a ^ L)^h = 1 :=
    (hit_iff (by decide +kernel : 0 < 2^203) positions.1.le).mp (miss a ha)
  choose! h hh using ret
  by_cases split : ∃ a ∈ bases, ∃ g, scan (u a) (L*h a) (factors (h a)) = .inl g
  · obtain ⟨a,ha,g,run⟩ := split
    obtain ⟨pos,small,kill⟩ := hh a ha
    have result := full_order hp hq (u a) pos small kill
    rw [run] at result
    exact Or.inl ⟨a,ha,h a,g,pos,small,kill,run,result⟩
  right
  have kept (a : ℕ) (ha : a ∈ bases) : ∃ d : ℕ, 0 < h a ∧ h a ≤ 2*height ∧
      (u a ^ L)^(h a) = 1 ∧ scan (u a) (L*h a) (factors (h a)) = .inr d := by
    obtain ⟨pos,small,kill⟩ := hh a ha
    cases run : scan (u a) (L*h a) (factors (h a)) with
    | inl g => exact (split ⟨a,ha,g,run⟩).elim
    | inr d => exact ⟨d,pos,small,kill,rfl⟩
  choose! d hd using kept
  exact ⟨h,d,hd,(joint hp hq ne width bp bq u lift h d hd).2.2.2⟩

/-- Entire preselection budget, excluding arithmetic and dictionary
costs. These comparisons do not assume any distribution of orders. -/
theorem selection_budget :
    bases.card*(38*2^199) < 2^214 ∧ bases.card*536 = 241200 ∧
    bases.card*2^204 < 2^213 := by
  rw [bases_card]
  decide +kernel

/-- On the 34-bit control the three prime divisors of 888 cannot be
removed at either factor. The resulting square stride leaves a single
possible sum throughout the public interval. -/
theorem return_control :
    2^888 % 11645436241 = (1:ℕ) ∧
    (∀ r ∈ ([2,3,37] : List ℕ), Nat.gcd (2^(888/r)-1) 11645436241 = 1) ∧
    (11645436241+1) % 888^2 = (92353+126097:ℕ) ∧ (2:ℕ)^18 < 888^2 := by
  decide +kernel

/-- A separate bounded control exercises the joint-order path. -/
theorem joint_control :
    Nat.Prime 31 ∧ Nat.Prime 211 ∧ 31*211 = (6541:ℕ) ∧
    19^15 % 6541 = (1:ℕ) ∧ 23^10 % 6541 = (1:ℕ) ∧
    Nat.lcm 15 10 = 30 ∧ (6541+1) % 30^2 = (31+211:ℕ) := by
  decide +kernel

theorem gcd_controls :
    601*1801 = (1082401:ℕ) ∧ Nat.Prime 601 ∧ Nat.Prime 1801 ∧
    86857*100393 = (8719834801:ℕ) ∧ Nat.Prime 86857 ∧ Nat.Prime 100393 := by
  norm_num

end PrimeFactors.TiltedDeterministic
