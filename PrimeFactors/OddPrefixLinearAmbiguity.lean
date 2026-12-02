import PrimeFactors.OddPrefixFejerTailMass
import Mathlib.NumberTheory.Bertrand
import Mathlib.Combinatorics.Pigeonhole

/-! # A linear bound on ambiguity after an odd-grid fractional scan

The L¹ triangle inequality bounds a Fourier coefficient by the mean
plus a charge on just the negative sites. The mean is available from the
same frequency window and the entire negative charge comes from its tail. -/

namespace PrimeFactors.OddPrefixLinearAmbiguity

open Finset OddPrefixSineWave OddPrefixShiftKernel OddPrefixThirdSpectrum OddPrefixThirdResonance
open OddPrefixFejerWindow OddPrefixFejerResonance OddPrefixWindowCompetitors
open private PrimeFactors.OddPrefixFejerWindow.first PrimeFactors.OddPrefixFejerWindow.w
  from PrimeFactors.OddPrefixFejerWindow
open private PrimeFactors.OddPrefixSineDistance.wave from PrimeFactors.OddPrefixSineDistance
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery
open private PrimeFactors.OddPrefixFejerResonance.baseline PrimeFactors.OddPrefixFejerResonance.positive_score
  PrimeFactors.OddPrefixFejerResonance.cards from PrimeFactors.OddPrefixFejerResonance

/-- A single window gives both Fourier scores. The missing mass is charged
once. Both sides include the unnormalized count of d grid residues. -/
theorem obstruction {d J L : ℕ} [Fact d.Prime] (lo : Odd d) (jp : 0<J) (a b c e : (ZMod d)ˣ)
    (same : ∀j : ℕ, 0<j → j≤J →
      column a (j:ZMod d)+column b (j:ZMod d)=column c (j:ZMod d)+column e (j:ZMod d))
    (k : ZMod d) :
    let C:=coefficients a.val b.val c.val e.val
    (d:ℝ)*|(smooth L C k:ℝ)| ≤ (d:ℝ)*(smooth L C 0:ℝ)+16*(d:ℝ)^2*(J:ℝ)⁻¹ := by
  let C:=coefficients a.val b.val c.val e.val
  let f (t : ZMod d):=16*signal a.val b.val c.val e.val t
  let G (t : ZMod d):=weight L t*f t
  have point (t : ZMod d) : |G t|≤G t+32*OddPrefixFejerTailMass.major J t := by
    have V : 0≤weight L t:=by dsimp only [weight]; positivity
    by_cases sg : signal a.val b.val c.val e.val t<0
    · have off:=(OddPrefixSineSites.negative_iff lo a b c e t).mp sg
      let j:=2*t
      have nz : j≠0:=by intro zero; simp [show 2*t=0 from zero,column] at off
      have missed {x : ZMod d} (nonzero : x≠0)
          (different : column a x+column b x≠column c x+column e x) : J<x.val := by
        by_contra! h
        have xp:=Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr nonzero)
        exact different (by simpa only [ZMod.natCast_zmod_val] using same x.val xp h)
      have back : column a (-j)+column b (-j)≠column c (-j)+column e (-j) := by
        simp only [PrimeFactors.OddPrimePrefixRecovery.opposite lo _ nz]
        intro same'
        apply off
        linear_combination same'
      have charge:=OddPrefixFejerTailMass.outside (L:=L) jp t (missed nz off) (missed (neg_ne_zero.mpr nz) back)
      have norm:=abs_le.mp (signal_le_one a.val b.val c.val e.val t)
      have low : -16≤f t:=by dsimp only [f]; linarith only [norm.1]
      have ne : f t≤0:=by dsimp only [f]; linarith only [sg]
      have gl:=mul_le_mul_of_nonneg_left low V
      rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos V ne)]
      dsimp only [G]
      nlinarith only [gl,charge]
    · have nn : 0≤f t:=by dsimp only [f]; linarith only [sg]
      rw [abs_of_nonneg (mul_nonneg V nn)]
      dsimp only [G]
      linarith only [OddPrefixFejerTailMass.major_nonneg jp t]
  have mean : ∑t : ZMod d,G t=(d:ℝ)*(smooth L C 0:ℝ) := by
    apply Complex.ofReal_injective
    dsimp only [G,f,C]
    push_cast
    simpa only [PrimeFactors.OddPrefixFejerWindow.w,PrimeFactors.OddPrefixSineDistance.wave,neg_zero,mul_zero,
      AddChar.map_zero_eq_one,mul_one] using PrimeFactors.OddPrefixFejerWindow.first L a.val b.val c.val e.val 0
  have mag : (d:ℝ)*|(smooth L C k:ℝ)| ≤ ∑ t : ZMod d, |G t| := by
    calc
      _ = ‖(d:ℂ)*(smooth L C k:ℂ)‖ := by
        rw [norm_mul,show (smooth L C k:ℂ)=((smooth L C k:ℝ):ℂ) by norm_cast]
        simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
      _ = ‖∑ t : ZMod d, ((weight L t:ℂ)*(16*(signal a.val b.val c.val e.val t:ℂ)))*PrimeFactors.OddPrefixFejerWindow.w t (-k)‖ :=
        congrArg norm (PrimeFactors.OddPrefixFejerWindow.first L a.val b.val c.val e.val k).symm
      _ ≤ _ := (norm_sum_le ..).trans_eq (by
        apply sum_congr rfl
        intro t _
        have unit : ‖PrimeFactors.OddPrefixFejerWindow.w t (-k)‖=1:=by simp [PrimeFactors.OddPrefixFejerWindow.w,PrimeFactors.OddPrefixSineDistance.wave,ZMod.stdAddChar_apply]
        rw [norm_mul,unit,mul_one]
        change _=|weight L t*(16*signal a.val b.val c.val e.val t)|
        rw [←Complex.ofReal_ofNat (n:=16),←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs])
  have bound:=mag.trans (sum_le_sum (fun t _=>point t))
  rw [sum_add_distrib,mean,←mul_sum] at bound
  have total:=OddPrefixFejerTailMass.total_major (d:=d) lo jp
  linarith only [bound,total]

private noncomputable def doubled (d m : ℕ) := (offsets d m).image (fun x : ZMod d=>2*x)

private theorem nonpositive {d m : ℕ} (a b c e : ZMod d)
    (none : ¬∃ x∈evenValues a b c e, x∈doubled d m) :
    smooth (m+1) (coefficients a b c e) 0≤0 := by
  apply sum_nonpos; intro i hi; apply sum_nonpos; intro j hj
  have il:=mem_range.mp hi
  have jl:=mem_range.mp hj
  have small {a b : ℕ} (ha : a<m+1) (hb : b<m+1) : (a:ZMod d)-b∈offsets d m :=
    mem_image.mpr ⟨(a:ℤ)-b,mem_Icc.mpr ⟨by omega,by omega⟩,by push_cast; rfl⟩
  apply PrimeFactors.OddPrefixFejerResonance.baseline _ _ _ _ _ none
  · exact mem_image.mpr ⟨_,small jl il,by ring⟩
  · exact mem_image.mpr ⟨_,small il jl,by ring⟩

private theorem resonance {d J m : ℕ} [Fact d.Prime] (lo : Odd d) (jp : 0<J)
    (room : 16*d<(m+1)*J) : Resonates J (offsets d m) (doubled d m) := by
  intro a b c e same
  by_contra absent
  obtain ⟨sub,ev⟩:=not_or.mp absent
  let C:=coefficients a.val b.val c.val e.val
  let k:=a.val+b.val+c.val+e.val
  have base : (smooth (m+1) C 0:ℝ)≤0:=by exact_mod_cast nonpositive _ _ _ _ ev
  have peak : ((m:ℝ)+1)≤(smooth (m+1) C k:ℝ):=by
    exact_mod_cast PrimeFactors.OddPrefixFejerResonance.positive_score lo _ _ _ _ sub
  have bound:=obstruction (L:=m+1) lo jp a b c e same k
  change (d:ℝ)*|(smooth (m+1) C k:ℝ)|≤(d:ℝ)*(smooth (m+1) C 0:ℝ)+_ at bound
  have dp : 0<(d:ℝ):=by exact_mod_cast NeZero.pos d
  rw [abs_of_nonneg ((by positivity : 0≤(m:ℝ)+1).trans peak)] at bound
  have lim : (m:ℝ)+1≤16*(d:ℝ)*(J:ℝ)⁻¹ := by
    apply le_of_mul_le_mul_left (a:=(d:ℝ)) _ dp
    nlinarith only [mul_le_mul_of_nonneg_left peak dp.le,bound,mul_nonpos_of_nonneg_of_nonpos dp.le base]
  rw [←div_eq_mul_inv] at lim
  have upper := (le_div_iff₀ (show (0:ℝ)<J by exact_mod_cast jp)).mp lim
  have gap : 16*(d:ℝ)<((m:ℝ)+1)*J:=by exact_mod_cast room
  exact (not_lt_of_ge upper) gap

/-- Exact arithmetic window choice, also applicable away from the particular
division d/H. -/
theorem length_bound {d J m : ℕ} [Fact d.Prime] (lo : Odd d) (jp : 0<J)
    (room : 16*d<(m+1)*J) (a b : (ZMod d)ˣ) : (competitors J a b).card≤64*m+32 := by
  have bound:=all_rows _ _ (resonance (d:=d) lo jp room) a b
  have amax:=(PrimeFactors.OddPrefixFejerResonance.cards d m).1
  have bmax : (doubled d m).card≤(offsets d m).card := card_image_le
  omega

/-- The window length can be read directly from the actual integer cutoff. -/
theorem cutoff_bound {d J : ℕ} [Fact d.Prime] (lo : Odd d) (jp : 0<J) (a b : (ZMod d)ˣ) :
    (competitors J a b).card≤64*(16*d/J)+32 :=
  length_bound lo jp ((Nat.div_lt_iff_lt_mul jp).mp (Nat.lt_succ_self _)) a b

/-- A scan through floor(d/H) leaves at most 1025H+32 ordered first
endings for every reference row at every odd prime denominator. -/
theorem all_fractions {d H : ℕ} [Fact d.Prime] (lo : Odd d) (hp : 0<H) (a b : (ZMod d)ˣ) :
    (competitors (d/H) a b).card≤1025*H+32 := by
  by_cases small : d<1024*H
  · have full : (competitors (d/H) a b).card≤d := by simpa only [card_univ,ZMod.card] using
          (card_le_univ (competitors (d/H) a b))
    omega
  · have large : 1024≤d/H:=(Nat.le_div_iff_mul_le hp).mpr (by omega)
    have cut := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (d/H))
    have mult:=Nat.mul_le_mul_right (H/64+1) large
    have e : H<(H/64+1)*64 := (Nat.div_lt_iff_lt_mul (by decide : 0<64)).mp (Nat.lt_succ_self _)
    have room : 16*d<(16*H+H/64+1)*(d/H) := by
      nlinarith only [cut,mult,e]
    have bound:=length_bound lo (show 0<d/H by omega) room a b
    omega

/-- For every product residue at an odd prime, some one-bit reading
retains at least half the ordered first coordinates. -/
theorem one_site {d : ℕ} [Fact d.Prime] (odd : Odd d) (r : (ZMod d)ˣ) :
    ∃a : (ZMod d)ˣ, (d-1)/2≤(competitors 1 a (r/a)).card := by
  classical
  let f (a : (ZMod d)ˣ) := column a 1+column (r/a) 1
  have cap : Fintype.card (ZMod 2)*((d-1)/2)≤Fintype.card (ZMod d)ˣ := by
    rw [ZMod.card,ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : d.Prime)]
    omega
  obtain ⟨v,hv⟩:=Fintype.exists_le_card_fiber_of_mul_le_card f cap
  let S:Finset (ZMod d)ˣ:=univ.filter (fun a=>f a=v)
  have dp:=(Fact.out : d.Prime).two_le
  have ep:=Nat.odd_iff.mp odd
  have ne : S.Nonempty:=card_pos.mp (by change (d-1)/2≤S.card at hv; omega)
  obtain ⟨a,ha⟩:=ne
  refine ⟨a,hv.trans ?_⟩
  have member : S.image Units.val⊆competitors 1 a (r/a) := by
    intro x hx
    obtain ⟨c,hc,rfl⟩:=mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,c,r/c,rfl,?_,?_⟩
    · simp [mul_comm,div_mul_cancel]
    · intro j jp cut
      have j1 : j=1:=by omega
      simpa only [j1,Nat.cast_one] using (mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm
  have size : (S.image Units.val).card=S.card := card_image_of_injective S (fun _ _ h=>Units.ext h)
  exact size.symm.trans_le (card_le_card member)

/-- For each H≥2, Bertrand supplies a denominator where the scan is
nonempty and consists of one site. Every public unit product then has
an attainable observation retaining at least H/2 ordered first coordinates. -/
theorem some_width {H : ℕ} (h : 2≤H) :
    ∃ d : ℕ, Odd d ∧ d.Prime ∧ H<d ∧ d<2*H ∧ d/H=1 ∧
      ∀ [NeZero d], ∀r : (ZMod d)ˣ, ∃a : (ZMod d)ˣ, H≤2*(competitors (d/H) a (r/a)).card := by
  obtain ⟨d,p,left,right⟩:=Nat.exists_prime_lt_and_le_two_mul H (by omega)
  have od:=p.odd_of_ne_two (by omega)
  have eq:=Nat.odd_iff.mp od
  have upper : d<2*H:=by omega
  have hp : 0<H:=by omega
  have exact1 : d/H=1:=by
    have low:=(Nat.le_div_iff_mul_le hp).mpr (by omega : 1*H≤d)
    have high:=(Nat.div_lt_iff_lt_mul hp).mpr upper
    omega
  letI : Fact d.Prime:=⟨p⟩
  refine ⟨d,od,p,left,upper,exact1,?_⟩
  intro _ r
  obtain ⟨a,cap⟩:=one_site od r
  refine ⟨a,?_⟩
  rw [exact1]
  omega

/-- Independent finite control at H=100, d=193 and public product one.
Enumerating the 192 nonzero endings gives 94 zero readings and 98 ones. -/
theorem control :
    let inv := fun x : ℕ => x^191%193
    let readings := fun b : ℕ => ((range 193).filter (fun x : ℕ => 0<x ∧
      (x+inv x)%2=b)).card
    (∀ x : Fin 193, 0<x.val → x.val*inv x.val%193=1) ∧
      readings 0=94 ∧ readings 1=98 := by decide +kernel

end PrimeFactors.OddPrefixLinearAmbiguity
