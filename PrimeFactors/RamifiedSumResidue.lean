import PrimeFactors.PrimePower
import Mathlib.Data.Nat.Squarefree
import Mathlib.RingTheory.Coprime.Lemmas

/-! # One extra sum class from the singular primes of a supplied residue

The inputs are a known product N and an observed sum modulo a positive odd
squarefree modulus m coprime to N. A gcd selects exactly the primes of m
dividing the actual factor difference. At every selected prime one additional
digit is forced. A single extended gcd computes their combined offset.
-/

namespace PrimeFactors.RamifiedSumResidue

def disc (N : ℕ) (s : ℤ) : ℤ := s^2-4*N

def gain (N m : ℕ) (s : ℤ) : ℕ := Nat.gcd m (disc N s).natAbs

def slope (N m : ℕ) (s : ℤ) : ℤ := 2*s*(m/gain N m s : ℕ)

/-- The canonical offset t modulo g, for the putative sum s + m*t. -/
def digit (N m : ℕ) (s : ℤ) : ℤ :=
  let g : ℤ := gain N m s
  (-(disc N s/g)*Int.gcdA (slope N m s) g)%g

/-- The canonical sum representative modulo m*g. -/
def decode (N m : ℕ) (s : ℤ) : ℤ :=
  (s+m*digit N m s)%((m:ℤ)*gain N m s)

theorem gain_dvd_modulus (N m : ℕ) (s : ℤ) : gain N m s ∣ m := Nat.gcd_dvd_left ..
theorem gain_dvd_disc (N m : ℕ) (s : ℤ) : (gain N m s : ℤ) ∣ disc N s :=
  Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)

theorem gain_pos (N : ℕ) {m : ℕ} (mp : 0<m) (s : ℤ) : 0<gain N m s :=
  Nat.gcd_pos_of_pos_left _ mp

/-- This gcd detects exactly the common divisor with the actual gap. The
representative s may be negative, and no ordering of the two factors is needed. -/
theorem gain_eq_gap_gcd {m p q : ℕ} {s : ℤ} (sf : Squarefree m)
    (observed : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    gain (p*q) m s = Nat.gcd m ((p:ℤ)-q).natAbs := by
  have changeDisc : ((p:ℤ)-q)^2 ≡ disc (p*q) s [ZMOD (m:ℤ)] := by
    have e := (observed.pow 2).sub_right (4*(p*q:ℕ):ℤ)
    unfold disc
    convert e using 1
    push_cast
    ring
  apply Nat.dvd_antisymm
  · let g := gain (p*q) m s
    have gm : g∣m := gain_dvd_modulus ..
    refine Nat.dvd_gcd gm (((sf.squarefree_of_dvd gm).dvd_pow_iff_dvd (n:=2) (by decide)).mp ?_)
    rw [←Int.natAbs_pow,←Int.natCast_dvd]
    apply Int.modEq_zero_iff_dvd.mp
    exact (changeDisc.of_dvd (Int.natCast_dvd_natCast.mpr gm)).trans (gain_dvd_disc ..).modEq_zero_int
  · let h := Nat.gcd m ((p:ℤ)-q).natAbs
    have hm : h∣m := Nat.gcd_dvd_left ..
    have hg : (h:ℤ)∣(p:ℤ)-q := Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
    refine Nat.dvd_gcd hm (Int.natCast_dvd.mp ?_)
    apply Int.modEq_zero_iff_dvd.mp
    exact (changeDisc.of_dvd (Int.natCast_dvd_natCast.mpr hm)).symm.trans
      ((dvd_pow hg (by decide : 2≠0)).modEq_zero_int)

theorem gain_dvd_gap {m p q : ℕ} {s : ℤ} (sf : Squarefree m)
    (observed : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    (gain (p*q) m s:ℤ)∣(p:ℤ)-q := by
  rw [gain_eq_gap_gcd sf observed]
  exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)

/-- Coprimality of the combined slope holds even at g=1. -/
theorem slope_coprime {m N : ℕ} (sf : Squarefree m) (odd : m.Coprime 2)
    (unit : m.Coprime N) (s : ℤ) : IsCoprime (slope N m s) (gain N m s : ℤ) := by
  let g := gain N m s
  have gm : g∣m := gain_dvd_modulus ..
  have gmz : (g:ℤ)∣m := Int.natCast_dvd_natCast.mpr gm
  have two : IsCoprime (2:ℤ) g := (odd.isCoprime.of_isCoprime_of_dvd_left gmz).symm
  have copN := (unit.isCoprime.of_isCoprime_of_dvd_left gmz).symm
  have fourN : IsCoprime (4*(N:ℤ)) g := by
    simpa only [show (2:ℤ)*2=4 by decide] using (two.mul_left two).mul_left copN
  obtain ⟨v,hv⟩ := gain_dvd_disc N m s
  have eq : s*s=4*(N:ℤ)+(g:ℤ)*v := by dsimp [disc] at hv; dsimp [g]; linarith only [hv]
  have ss := fourN.add_mul_left_left v
  rw [←eq] at ss
  have cofactor : Nat.Coprime (m/g) g :=
    Nat.coprime_of_squarefree_mul (by rwa [Nat.div_mul_cancel gm])
  exact (two.mul_left ss.of_mul_left_left).mul_left cofactor.isCoprime

private theorem linear {a b g t : ℤ} (co : IsCoprime a g) :
    g∣b+a*t ↔ t ≡ -b*Int.gcdA a g [ZMOD g] := by
  have bez := Int.gcd_eq_gcd_ab a g
  rw [Int.isCoprime_iff_gcd_eq_one.mp co, Nat.cast_one] at bez
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨-Int.gcdA a g*w-t*Int.gcdB a g,?_⟩
    linear_combination -Int.gcdA a g*hw - t*bez
  · rintro ⟨w,hw⟩
    refine ⟨b*Int.gcdB a g-a*w,?_⟩
    linear_combination b*bez - a*hw

/-- Of all integer offsets, exactly one class modulo g makes the discriminant
divisible by g². The calculation includes signed offsets and signed discriminants. -/
theorem offset_iff {m N : ℕ} (mp : 0<m) (sf : Squarefree m) (odd : m.Coprime 2)
    (unit : m.Coprime N) (s t : ℤ) :
    (gain N m s : ℤ)^2 ∣ disc N (s+m*t) ↔ t ≡ digit N m s [ZMOD (gain N m s:ℤ)] := by
  let g : ℤ := gain N m s
  let h : ℤ := (m/gain N m s:ℕ)
  let u := disc N s/g
  have gp : 0<g := by dsimp [g]; exact_mod_cast gain_pos N mp s
  have md : (m:ℤ)=g*h := by dsimp only [g,h]; exact_mod_cast (Nat.mul_div_cancel' (gain_dvd_modulus N m s)).symm
  have d : disc N s=g*u := (Int.mul_ediv_cancel' (gain_dvd_disc N m s)).symm
  have ex : disc N (s+m*t)=g*(u+slope N m s*t + g*(h*t)^2) := by
    have ident : disc N (s+m*t)=disc N s+2*s*(m:ℤ)*t+((m:ℤ)*t)^2 := by unfold disc; ring
    rw [ident,d,md]
    change g*u+2*s*(g*h)*t+(g*h*t)^2 = g*(u+2*s*h*t+g*(h*t)^2)
    ring
  change g^2∣disc N (s+m*t) ↔ _
  rw [ex,pow_two,mul_dvd_mul_iff_left gp.ne',dvd_add_left (dvd_mul_right g ((h*t)^2))]
  have raw := linear (t:=t) (b:=u) (slope_coprime sf odd unit s)
  exact raw.trans ⟨fun ht => ht.trans (Int.mod_modEq _ _).symm,fun ht => ht.trans (Int.mod_modEq _ _)⟩

/-- The quadratic condition and the supplied base residue together describe one
class modulo m*g. This equivalence applies to every candidate X, independently
of whether X is the actual sum. -/
theorem candidate_iff {m N : ℕ} (mp : 0<m) (sf : Squarefree m) (odd : m.Coprime 2)
    (unit : m.Coprime N) (s X : ℤ) :
    (X ≡ s [ZMOD (m:ℤ)] ∧ (gain N m s:ℤ)^2∣disc N X) ↔
      X ≡ decode N m s [ZMOD (m:ℤ)*gain N m s] := by
  let g : ℤ := gain N m s
  let d := digit N m s
  have canonical : decode N m s ≡ s+m*d [ZMOD (m:ℤ)*g] := Int.mod_modEq _ _
  constructor
  · rintro ⟨obs,ram⟩
    obtain ⟨t,rfl⟩ := Int.modEq_iff_add_fac.mp obs.symm
    have off := (offset_iff mp sf odd unit s t).mp ram
    exact ((off.mul_left' (c:=(m:ℤ))).add_left s).trans canonical.symm
  · intro h
    obtain ⟨w,hw⟩ := Int.modEq_iff_add_fac.mp (h.trans canonical).symm
    have eq : X=s+m*(d+g*w) := by rw [hw]; ring
    rw [eq]
    refine ⟨(Int.modEq_iff_add_fac.mpr ⟨_,rfl⟩).symm,
      (offset_iff mp sf odd unit s (d+g*w)).mpr ?_⟩
    exact (Int.modEq_iff_add_fac.mpr ⟨w,rfl⟩).symm

/-- For any true product and observed sum residue, the returned stronger class
contains the actual sum. The factors may be supplied in either order. -/
theorem factor_sum {m p q : ℕ} {s : ℤ} (mp : 0<m) (sf : Squarefree m)
    (odd : m.Coprime 2) (unit : m.Coprime (p*q)) (observed : (p:ℤ)+q ≡ s [ZMOD (m:ℤ)]) :
    (p:ℤ)+q ≡ decode (p*q) m s [ZMOD (m:ℤ)*gain (p*q) m s] := by
  apply (candidate_iff mp sf odd unit s ((p:ℤ)+q)).mp
  refine ⟨observed,?_⟩
  have id : disc (p*q) ((p:ℤ)+q)=((p:ℤ)-q)^2 := by unfold disc; push_cast; ring
  rw [id]
  exact pow_dvd_pow_of_dvd (gain_dvd_gap sf observed) 2

theorem decode_bounds {m : ℕ} (mp : 0<m) (N : ℕ) (s : ℤ) :
    0≤decode N m s ∧ decode N m s<(m:ℤ)*gain N m s := by
  have pos : 0<(m:ℤ)*gain N m s := mul_pos (by exact_mod_cast mp) (by exact_mod_cast gain_pos N mp s)
  exact ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩

/-- Replacing the observed signed representative by any congruent integer
preserves the selected modulus gain, even in the absence of a known true sum. -/
theorem gain_congr {m N : ℕ} {s t : ℤ} (same : s ≡ t [ZMOD (m:ℤ)]) :
    gain N m s = gain N m t := by
  have side {a b : ℤ} (h : a ≡ b [ZMOD (m:ℤ)]) : gain N m a ∣ gain N m b := by
    have gm := gain_dvd_modulus N m a
    refine Nat.dvd_gcd gm (Int.natCast_dvd.mp (Int.modEq_zero_iff_dvd.mp ?_))
    have dx : disc N a ≡ disc N b [ZMOD (gain N m a:ℤ)] :=
      ((h.pow 2).sub_right (4*(N:ℤ))).of_dvd (Int.natCast_dvd_natCast.mpr gm)
    exact dx.symm.trans (gain_dvd_disc ..).modEq_zero_int
  exact Nat.dvd_antisymm (side same) (side same.symm)

theorem decode_congr {m N : ℕ} {s t : ℤ} (mp : 0<m) (sf : Squarefree m) (odd : m.Coprime 2)
    (unit : m.Coprime N) (same : s ≡ t [ZMOD (m:ℤ)]) : decode N m s=decode N m t := by
  have old := (candidate_iff mp sf odd unit s (decode N m s)).mpr Int.ModEq.rfl
  have gg := gain_congr (N:=N) same
  have next := (candidate_iff mp sf odd unit t (decode N m s)).mp
    ⟨old.1.trans same,by rw [←gg]; exact old.2⟩
  have sl := decode_bounds mp N s
  have tl := decode_bounds mp N t
  rw [gg] at sl
  exact (Int.emod_eq_of_lt sl.1 sl.2).symm.trans
    (next.eq.trans (Int.emod_eq_of_lt tl.1 tl.2))

/-- No selected prime gives the ordinary observed residue back. -/
theorem gain_one {N m : ℕ} {s : ℤ} (one : gain N m s=1) :
    digit N m s=0 ∧ decode N m s=s%m := by simp [digit,decode,one]

/-- For N=137*167 use the signed representative -11 modulo 105. The selected
primes 3 and 5 force offset 3 modulo 15; 7 contributes no extra digit. -/
theorem example_mixed :
    137*167=(22879:ℕ) ∧ (137+167:ℤ) ≡ -11 [ZMOD 105] ∧
    gain 22879 105 (-11)=15 ∧ digit 22879 105 (-11)=3 ∧ decode 22879 105 (-11)=304 ∧
    decode 22879 105 94=304 := by
  have g₁ : gain 22879 105 (-11)=15 := by decide +kernel
  have g₂ : gain 22879 105 94=15 := by decide +kernel
  have e₁ : Int.gcdA (-154) 15 = -4 := by
    change -(Nat.gcdA 154 15) = -4
    norm_num [Nat.gcdA,Nat.xgcd,Nat.xgcdAux]
  have e₂ : Int.gcdA 1316 15 = -4 := by
    change Nat.gcdA 1316 15 = -4
    norm_num [Nat.gcdA,Nat.xgcd,Nat.xgcdAux]
  norm_num [Int.ModEq,decode,digit,slope,disc,g₁,g₂,e₁,e₂]

end PrimeFactors.RamifiedSumResidue
