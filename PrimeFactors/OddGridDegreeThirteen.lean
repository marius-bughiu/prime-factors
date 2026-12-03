import PrimeFactors.OddGridThirteenCertificate

/-! Absence of odd four-term relations through 13 forces disagreement in the
initial third. The four-factor inequality uses only a sign-preserving bounded
polynomial, its absolute mean and its vanishing four-wave sum. -/
namespace PrimeFactors.OddGridDegreeThirteen

open Finset OddGridHarmonics OddPrefixSineWave OddGridThirteenCertificate OddPrefixShiftKernel
open private Band harmonic mono peel from PrimeFactors.OddGridCubicSmooth
open private window powers from PrimeFactors.OddGridDegreeTwentyFive
open scoped Classical

private theorem polynomial_band {d : ℕ} [NeZero d] :
    Band (fun i=>i∈harmonics 13) (fun x : ZMod d => (poly (sine x):ℂ)) := by
  let P (k : ℤ) := k∈harmonics 13
  let f (x : ZMod d) : ℂ := sine x
  let z (i : Fin 7) : ℂ := (coeff i : ℂ)/denominator
  let g (i : Fin 7) := z i • f^(2*i.val+1)
  have terms (i : Fin 7) : Band P (g i) := by
    apply Band.scale
    refine mono (fun k h=>?_) (powers (2*i.val+1))
    simp only [window,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    exact mem_harmonics.mpr ⟨by omega,⟨k/2,by omega⟩⟩
  have total (S : Finset (Fin 7)) : Band P (∑ i∈S,g i) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      simpa only [zero_smul] using (Band.scale (0:ℂ) (Band.atom 1 (by decide : P 1)) :
        Band P ((0:ℂ) • (harmonic (l:=d) 1)))
    | insert i S hi ih => rw [sum_insert hi]; exact .add (terms i) ih
  have eq : (fun x : ZMod d => (poly (sine x):ℂ))=(∑ i : Fin 7,g i) := by
    funext x
    simp only [poly,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
      Complex.ofReal_pow,Complex.ofReal_natCast,Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,
      z,f,sum_div,div_mul_eq_mul_div]
  exact eq ▸ total univ

private theorem zero_mean {d : ℕ} [NeZero d] {a b c e : ZMod d} (free : NoRelation 13 a b c e) :
    ∑ t : ZMod d,poly (sine (t*a))*poly (sine (t*b))*poly (sine (t*c))*poly (sine (t*e))=0 := by
  apply Complex.ofReal_injective
  push_cast
  let f (x : ZMod d) : ℂ := poly (sine x)
  have band : Band (fun i=>i∈harmonics 13) f := polynomial_band
  have eq : ∑ t : ZMod d, ZMod.stdAddChar (t*0)*(f (t*a)*(f (t*b)*(f (t*c)*(f (t*e)*1))))=0 := by
    apply peel band; intro i hi
    apply peel band; intro j hj
    apply peel band; intro k hk
    apply peel band; intro m hm
    simp only [zero_add,mul_one,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),
      if_neg (free i j k m hi hj hk hm),Nat.cast_zero]
  simpa only [f,mul_zero,AddChar.map_zero_eq_one,one_mul,mul_one,mul_assoc] using eq

private theorem product_lower {a b c e : ℝ} (a1 : a≤1) (b0 : 0≤b) (b1 : b≤1)
    (c0 : 0≤c) (c1 : c≤1) (e1 : e≤1) : a+b+c+e≤3+a*b*c*e := by
  have ab := mul_le_one₀ a1 b0 b1
  have abc := mul_le_one₀ ab c0 c1
  nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1),
    mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr c1),mul_nonneg (sub_nonneg.mpr abc) (sub_nonneg.mpr e1)]

private theorem point {a b c e : ℝ} (ha : |a|≤1) (hb : |b|≤1) (hc : |c|≤1) (he : |e|≤1) :
    |poly a|+|poly b|+|poly c|+|poly e| ≤ 3+poly a*poly b*poly c*poly e+
      2*(if a*b*c*e<0 then (1:ℝ) else 0) := by
  let z := poly a*poly b*poly c*poly e
  have p := product_lower (bounded ha) (abs_nonneg _) (bounded hb)
    (abs_nonneg _) (bounded hc) (bounded he)
  rw [←abs_mul,←abs_mul,←abs_mul] at p
  by_cases hn : a*b*c*e<0
  · have zz : |z|≤1 := by
      dsimp [z]; simp only [abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (bounded ha) (abs_nonneg _) (bounded hb))
        (abs_nonneg _) (bounded hc)) (abs_nonneg _) (bounded he)
    change _≤3+z+_; rw [if_pos hn]
    linarith only [(abs_le.mp zz).1,bounded ha,bounded hb,bounded hc,bounded he]
  · obtain ⟨sa,sa0,sae⟩ := scaled ha
    obtain ⟨sb,sb0,sbe⟩ := scaled hb
    obtain ⟨sc,sc0,sce⟩ := scaled hc
    obtain ⟨se,se0,see⟩ := scaled he
    have zp : 0≤z := by
      dsimp [z]; rw [sae,sbe,sce,see]
      have prod := mul_nonneg (le_of_not_gt hn) (mul_nonneg (mul_nonneg (mul_nonneg sa0 sb0) sc0) se0)
      convert prod using 1; ring
    change _ ≤ 3+z+_; rw [if_neg hn,mul_zero,add_zero]
    change _≤3+|z| at p
    rwa [abs_of_nonneg zp] at p

/-- At least 17.3 percent of the entire grid's width consists of different
sites in the positive half-grid under the odd-mode test through thirteen. -/
theorem distance {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 13 a.val b.val c.val e.val) :
    173*d ≤ 1000*OddGridNearHalf.distance a b c e := by
  let x (u : (ZMod d)ˣ) (t : ZMod d) := sine (t*u.val)
  have h := sum_le_sum (s:=(univ : Finset (ZMod d))) (fun t _=>point (sine_le_one (t*a.val))
    (sine_le_one (t*b.val)) (sine_le_one (t*c.val)) (sine_le_one (t*e.val)))
  simp only [sum_add_distrib,←mul_sum,sum_boole,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    zero_mean free,add_zero] at h
  have neg := OddPrefixSineSites.negative_sites od a b c e
  change (univ.filter (fun t=>x a t*x b t*x c t*x e t<0)).card=2*OddGridNearHalf.distance a b c e at neg
  simp only [x] at neg
  rw [neg,Nat.cast_mul,Nat.cast_ofNat] at h
  have bound : 173*(d:ℝ)≤1000*(OddGridNearHalf.distance a b c e:ℝ) := by
    linarith only [h,absolute_mean od wide a,absolute_mean od wide b,absolute_mean od wide c,absolute_mean od wide e]
  exact_mod_cast bound

/-- For J≤⌊d/2⌋, the first J sites contain at least J−327d/1000 differences. -/
theorem prefix_count {d J : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 13 a.val b.val c.val e.val) (half : J≤d/2) :
    1000*J ≤ 327*d+1000*(OddGridDegreeTwentyFive.sites a b c e J).card := by
  have bound := distance od wide a b c e free
  have cap := OddGridDegreeTwentyFive.suffix_cap (J:=J) a b c e
  omega

theorem first_third {d : ℕ} [Fact d.Prime] (od : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 13 a.val b.val c.val e.val) :
    19*d≤3000*(OddGridDegreeTwentyFive.sites a b c e ((d+2)/3)).card := by
  have bound := prefix_count (J:=(d+2)/3) od wide a b c e free (by omega)
  omega

/-- The first omitted odd magnitude permits 5+15·8+13·2+15·4=211. -/
theorem control_211 : NoRelation 13 (1:ZMod 211) 8 2 4 ∧ ¬NoRelation 15 (1:ZMod 211) 8 2 4 := by
  refine ⟨OddGridNearHalf.powers_of_two (by decide),?_⟩
  intro free
  exact free 5 15 13 15 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end PrimeFactors.OddGridDegreeThirteen
