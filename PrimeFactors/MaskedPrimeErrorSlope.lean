import Mathlib.NumberTheory.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
import PrimeFactors.DivisorSignal

/-! A finite two-scale observable for the reciprocal weighting of the compact
RH proof. The principal-character mask below is an additional operation. -/
namespace PrimeFactors.MaskedPrimeErrorSlope

open Finset ArithmeticFunction
open private log_gap_of_unit_step from PrimeFactors.DivisorSignal

/-- The value of the principal character on the integer n. -/
noncomputable def principal (N n : ℕ) : ℝ := if n.Coprime N then 1 else 0

/-- Modulus-one non-split prime-power summand at an integer endpoint. -/
noncomputable def term (d : ℕ) [Fact d.Prime] (t n : ℕ) : ℝ :=
  vonMangoldt n * (1 - (legendreSym d n : ℝ)) * (1 / (n:ℝ) - 1 / (t:ℝ))

/-- The uncentered finite sum, before subtracting the logarithmic main term. -/
noncomputable def raw (d : ℕ) [Fact d.Prime] (t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 t, term d t n

/-- The same sum with a separately imposed principal character modulo the input N. -/
noncomputable def masked (d : ℕ) [Fact d.Prime] (N t : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 t, principal N n * term d t n

noncomputable def missing (d : ℕ) [Fact d.Prime] (N t : ℕ) : ℝ :=
  raw d t - masked d N t

/-- Two publicly chosen endpoints X and 2X, with the same input N and auxiliary prime d. -/
noncomputable def slope (d : ℕ) [Fact d.Prime] (N X : ℕ) : ℝ :=
  missing d N (2*X) - missing d N X

private theorem support {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (nonunit : ¬n.Coprime (p*q)) (nz : vonMangoldt n ≠ 0) :
    ∃ r k, (r=p ∨ r=q) ∧ 0<k ∧ n=r^k := by
  obtain ⟨r,k,hr,kp,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp nz)
  have div : r ∣ p*q := by
    by_contra miss
    exact nonunit ((hr.coprime_iff_not_dvd.mpr miss).pow_left k)
  exact ⟨r,k,(hr.dvd_mul.mp div).imp (Nat.prime_dvd_prime_iff_eq hr hp).mp
    (Nat.prime_dvd_prime_iff_eq hr hq).mp,kp,rfl⟩

private theorem restrict {N d t : ℕ} [Fact d.Prime] (S : Finset ℕ) (sub : S⊆Icc 1 t)
    (bad : ∀ n∈S, ¬n.Coprime N)
    (off : ∀ n∈Icc 1 t, n∉S → ¬n.Coprime N → term d t n=0) :
    missing d N t = ∑ n∈S, term d t n := by
  rw [missing, raw, masked, ←sum_sub_distrib]
  calc
    _ = ∑ n∈S, (term d t n - principal N n * term d t n) := by
      apply (sum_subset sub _).symm
      intro n hn outside
      by_cases unit : n.Coprime N
      · simp only [principal, if_pos unit, one_mul, sub_self]
      · simp only [off n hn outside unit, mul_zero, sub_self]
    _ = _ := sum_congr rfl fun n h => by simp only [principal, if_neg (bad n h), zero_mul, sub_zero]

/-- Every omitted term except the two primes has zero weight below the smaller square. -/
theorem missing_eq {p q t : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (cover : q≤t) (short : t<p^2) (d : ℕ) [Fact d.Prime] :
    missing d (p*q) t = term d t p + term d t q := by
  classical
  let S : Finset ℕ := {p,q}
  have sub : S⊆Icc 1 t := by
    intro v hv
    rcases mem_insert.mp hv with eq|other
    · exact eq ▸ mem_Icc.mpr ⟨hp.pos, lt.le.trans cover⟩
    · exact mem_singleton.mp other ▸ mem_Icc.mpr ⟨hq.pos, cover⟩
  have bad (n) (hn : n∈S) : ¬n.Coprime (p*q) := by
    rcases mem_insert.mp hn with eq|h
    · subst n; exact fun c => hp.coprime_iff_not_dvd.mp c (dvd_mul_right _ _)
    · obtain rfl := mem_singleton.mp h
      exact fun c => hq.coprime_iff_not_dvd.mp c (dvd_mul_left _ _)
  have off (n) (hn : n∈Icc 1 t) (outside : n∉S) (nonunit : ¬n.Coprime (p*q)) : term d t n=0 := by
    suffices h : vonMangoldt n=0 by simp [term,h]
    by_contra live
    obtain ⟨r,k,which,kp,rfl⟩ := support hp hq nonunit live
    have pr : p≤r := which.elim (fun h => h ▸ le_rfl) (fun h => h ▸ lt.le)
    have one : k=1 := by
      by_contra ne
      have low := Nat.pow_le_pow_right (hp.pos.trans_le pr) (show 2≤k by omega)
      have := Nat.pow_le_pow_left pr 2
      have := (mem_Icc.mp hn).2
      omega
    exact outside (by simpa only [one,pow_one,S,mem_insert,mem_singleton] using which)
  simpa [S,lt.ne] using restrict S sub bad off

/-- The slope holds for all local signs, including ramification at d. -/
theorem identity {p q X : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) (cover : q≤X)
    (short : 2*X<p^2) (d : ℕ) [Fact d.Prime] :
    slope d (p*q) X =
      ((1-(legendreSym d p : ℝ))*Real.log p+(1-(legendreSym d q : ℝ))*Real.log q) / (2*X) := by
  have xp : (X:ℝ)≠0 := by exact_mod_cast (hq.pos.trans_le cover).ne'
  rw [slope, missing_eq hp hq lt (cover.trans (by omega)) short,
    missing_eq hp hq lt cover (by omega)]
  simp only [term, vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hq, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

private theorem symbol_pow (d : ℕ) [Fact d.Prime] (r k : ℕ) :
    legendreSym d (r^k:ℕ) = (legendreSym d r)^k := by
  rw [Nat.cast_pow]
  exact map_pow (legendreSym.hom d) (r:ℤ) k

/-- At the negative-sign prime only odd powers contribute. Its cube may equal
the endpoint, since the reciprocal kernel vanishes at that endpoint. -/
theorem one_negative {s u d t : ℕ} [Fact d.Prime] (hs : s.Prime) (hu : u.Prime)
    (negative : legendreSym d s = -1) (positive : legendreSym d u = 1)
    (cover : s≤t) (short : t≤s^3) :
    missing d (s*u) t = term d t s := by
  classical
  have smem : s∈Icc 1 t := mem_Icc.mpr ⟨hs.pos,cover⟩
  have sub : {s}⊆Icc 1 t := singleton_subset_iff.mpr smem
  have bad (n) (hn : n∈({s}:Finset ℕ)) : ¬n.Coprime (s*u) := by
    obtain rfl := mem_singleton.mp hn
    exact fun h => hs.coprime_iff_not_dvd.mp h (dvd_mul_right _ _)
  have off (n) (hn : n∈Icc 1 t) (miss : n∉({s}:Finset ℕ)) (nonunit : ¬n.Coprime (s*u)) :
      term d t n=0 := by
    by_cases zero : vonMangoldt n=0
    · simp [term,zero]
    by_cases edge : n=t
    · simp [term,edge]
    obtain ⟨r,k,which,kp,rfl⟩ := support hs hu nonunit zero
    rcases which with rfl|rfl
    · have ke : k=2 := by
        have upper : k<3 := by
          by_contra! h
          have lower := Nat.pow_le_pow_right hs.pos h
          have := (mem_Icc.mp hn).2
          omega
        have not_one : k≠1 := fun h => miss (by simp [h])
        omega
      simp only [term,symbol_pow,negative,ke]
      norm_num
    · rw [term,symbol_pow,positive]
      simp
  simpa only [sum_singleton] using restrict {s} sub bad off

/-- The selected factor can be the larger or the smaller one. -/
theorem signed_slope {s u d X : ℕ} [Fact d.Prime] (hs : s.Prime) (hu : u.Prime)
    (negative : legendreSym d s = -1) (positive : legendreSym d u = 1)
    (cover : s≤X) (short : 2*X≤s^3) :
    slope d (s*u) X = Real.log s / X := by
  have xp : (X:ℝ)≠0 := by exact_mod_cast (hs.pos.trans_le cover).ne'
  rw [slope, one_negative hs hu negative positive (cover.trans (by omega)) short,
    one_negative hs hu negative positive cover (by omega)]
  simp only [term,vonMangoldt_apply_prime hs,negative,Nat.cast_mul,Nat.cast_ofNat,Int.cast_neg,Int.cast_one]
  field_simp
  ring

/-- A public negative sign selects exactly one factor. The sign of that
factor is part of the conclusion, so no orientation is needed as input. -/
theorem selected {d p q X N : ℕ} [Fact d.Prime] (hp : p.Prime) (hq : q.Prime) (product : N=p*q)
    (lt : p<q) (cover : q≤X) (short : 2*X≤p^3) (negative : legendreSym d N = -1) :
    (legendreSym d p = -1 ∧ legendreSym d q = 1 ∧ slope d N X = Real.log p / X) ∨
    (legendreSym d p = 1 ∧ legendreSym d q = -1 ∧ slope d N X = Real.log q / X) := by
  subst N
  rw [Nat.cast_mul,legendreSym.mul] at negative
  rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp negative with ⟨a,b⟩|⟨a,b⟩
  · right
    refine ⟨a,b,?_⟩
    rw [Nat.mul_comm]
    exact signed_slope hq hp b a cover (short.trans (Nat.pow_le_pow_left lt.le 3))
  · exact Or.inl ⟨a,b,signed_slope hp hq a b (lt.le.trans cover) short⟩

private theorem log_spacing {a b X : ℕ} (pos : 0<a) (lt : a<b) (high : b≤X) :
    1/(X:ℝ)^2 ≤ Real.log b/X - Real.log a/X := by
  have hX : 0<(X:ℝ) := by exact_mod_cast ((pos.trans lt).trans_le high)
  have cap : 2*((X:ℝ)/2)=(X:ℝ) := by ring
  have gap := log_gap_of_unit_step (a:=(a:ℝ)) (b:=(b:ℝ)) (X:=(X:ℝ)/2)
    (by exact_mod_cast pos) (by exact_mod_cast (show a+1≤b by omega)) (by rw [cap];exact_mod_cast high)
  rw [cap] at gap
  calc
    1/(X:ℝ)^2 = (1/X)/X := by ring
    _ ≤ (Real.log b-Real.log a)/X := (div_le_div_iff_of_pos_right hX).mpr gap
    _ = _ := sub_div ..

/-- Two distinct integer candidates cannot both agree with one measurement
at absolute error strictly below 1/(2X²). -/
theorem unique_within {a b X : ℕ} (ap : 0<a) (bp : 0<b) (ax : a≤X) (bx : b≤X)
    (z : ℝ) (ha : |z-Real.log a/X|<1/(2*(X:ℝ)^2)) (hb : |z-Real.log b/X|<1/(2*(X:ℝ)^2)) :
    a=b := by
  rw [abs_lt] at ha hb
  have two : 1/(X:ℝ)^2 = 2*(1/(2*(X:ℝ)^2)) := by ring
  rcases lt_trichotomy a b with lt|eq|gt
  · linarith only [log_spacing ap lt bx,two,ha.1,hb.2,ha.2,hb.1]
  · exact eq
  · linarith only [log_spacing bp gt ax,two,ha.1,hb.2,ha.2,hb.1]

/-- The gap between the last two integer labels, divided by two. -/
noncomputable def radius (X : ℕ) : ℝ := Real.log ((X:ℝ)/(X-1)) / (2*X)

private theorem end_gap {a b X : ℕ} (ap : 0<a) (lt : a<b) (high : b≤X) :
    2*radius X ≤ Real.log b/X - Real.log a/X := by
  have ha : (0:ℝ)<a := by exact_mod_cast ap
  have hb : (0:ℝ)<b := by exact_mod_cast ap.trans lt
  have step : (a:ℝ)+1≤b := by exact_mod_cast (show a+1≤b by omega)
  have cap : (b:ℝ)≤X := by exact_mod_cast high
  have hX : (0:ℝ)<X := hb.trans_le cap
  have hx : (0:ℝ)<X-1 := by linarith
  have ratio : (X:ℝ)/(X-1)≤b/a := (div_le_div_iff₀ hx ha).mpr (by
    nlinarith only [cap,mul_nonneg hX.le (show 0≤(b:ℝ)-a-1 by linarith only [step])])
  have logs := Real.log_le_log (div_pos hX hx) ratio
  rw [Real.log_div hb.ne' ha.ne'] at logs
  calc
    2*radius X = Real.log ((X:ℝ)/(X-1))/X := by unfold radius;ring
    _ ≤ (Real.log b-Real.log a)/X := (div_le_div_iff_of_pos_right hX).mpr logs
    _ = _ := sub_div ..

/-- Exact uniform radius for distinguishing all positive integer candidates
through X. When the radius is exceeded their last two labels share a midpoint. -/
theorem sharp_radius {X : ℕ} (hx : 2≤X) (ε : ℝ) :
    (∀ a b : ℕ, 0<a → 0<b → a≤X → b≤X → ∀ z : ℝ,
      |z-Real.log a/X|<ε → |z-Real.log b/X|<ε → a=b) ↔ ε≤radius X := by
  constructor
  · intro separated
    by_contra! wide
    have hX : (0:ℝ)<X := by exact_mod_cast (show 0<X by omega)
    have small : (0:ℝ)<X-1 := by
      have two : (2:ℝ)≤X := by exact_mod_cast hx
      linarith
    have natural : ((X-1:ℕ):ℝ)=(X:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    let a := Real.log ((X:ℝ)-1)/X
    let b := Real.log X/X
    have gap : b-a=2*radius X := by
      unfold a b radius
      rw [Real.log_div hX.ne' small.ne']
      ring
    have ab : a≤b := (div_le_div_iff_of_pos_right hX).mpr (Real.log_le_log small (by linarith))
    have low : |(a+b)/2-a|<ε := by rw [abs_of_nonneg (by linarith)];linarith
    have high : |(a+b)/2-b|<ε := by rw [abs_of_nonpos (by linarith)];linarith
    have eq := separated (X-1) X (by omega) (by omega) (by omega) le_rfl ((a+b)/2)
      (by simpa only [natural] using low) high
    omega
  · intro size a b ap bp ax bx z left right
    rw [abs_lt] at left right
    rcases lt_trichotomy a b with lt|eq|gt
    · linarith only [end_gap ap lt bx,size,left.2,right.1]
    · exact eq
    · linarith only [end_gap bp gt ax,size,right.2,left.1]

/-- At the simpler sufficient tolerance, any matching candidate is an actual prime divisor. -/
theorem recover {p q d N X a : ℕ} [Fact d.Prime] (hp : p.Prime) (hq : q.Prime)
    (product : N=p*q) (lt : p<q) (cover : q≤X) (short : 2*X≤p^3)
    (negative : legendreSym d N = -1) (ap : 0<a) (ax : a≤X) (z : ℝ)
    (observed : |z-slope d N X|<1/(2*(X:ℝ)^2))
    (candidate : |z-Real.log a/X|<1/(2*(X:ℝ)^2)) :
    a.Prime ∧ a∣N ∧ legendreSym d a = -1 := by
  rcases selected hp hq product lt cover short negative with ⟨neg,_,h⟩|⟨_,neg,h⟩
  · rw [h] at observed
    obtain rfl := unique_within ap hp.pos ax (lt.le.trans cover) z candidate observed
    exact ⟨hp,product ▸ dvd_mul_right _ _,neg⟩
  · rw [h] at observed
    obtain rfl := unique_within ap hq.pos ax cover z candidate observed
    exact ⟨hq,product ▸ dvd_mul_left _ _,neg⟩

section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

/-- Two publicly computable twists select opposite factors of the same input. -/
theorem sample :
    legendreSym 7 6767 = -1 ∧ legendreSym 23 6767 = -1 ∧
    slope 7 6767 128 = Real.log 101 / 128 ∧ slope 23 6767 128 = Real.log 67 / 128 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · exact signed_slope (s:=101) (u:=67) (d:=7) (X:=128) (by decide) (by decide)
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact signed_slope (s:=67) (u:=101) (d:=23) (X:=128) (by decide) (by decide)
      (by norm_num) (by norm_num) (by decide) (by decide)
end

end PrimeFactors.MaskedPrimeErrorSlope
