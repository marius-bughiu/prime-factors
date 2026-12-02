import PrimeFactors.OddGridPolynomialCertificate
import PrimeFactors.OddGridNearHalf

/-! No relation using four odd multipliers of magnitude at most 25 implies
that more than a third of the half-grid disagrees, hence that the initial
third contains a differing prediction. -/
namespace PrimeFactors.OddGridDegreeTwentyFive

open Finset OddGridHarmonics OddGridPolynomialCertificate OddPrefixSineWave OddPrefixShiftKernel
open private Band harmonic mono product smooth_band peel from PrimeFactors.OddGridCubicSmooth
open private mark abs_mark mark_mul product_error from PrimeFactors.OddGridNearHalf
open scoped Classical

private def window (n : ℕ) (i : ℤ) := -(n:ℤ) ≤ i ∧ i ≤ n ∧ i%2=(n:ℤ)%2

private theorem powers {d : ℕ} [NeZero d] (n : ℕ) :
    Band (window n) ((fun x : ZMod d => (sine x:ℂ))^n) := by
  let f (x : ZMod d) : ℂ := sine x
  have simple : Band (window 1) f := by
    have old := smooth_band (l:=d) 0
    simp only [pow_zero,OddGridCubicSmooth.smooth] at old
    refine mono (fun i h=>?_) old
    obtain ⟨⟨lo,hi⟩,k,eq⟩ := mem_harmonics.mp h
    change -(1:ℤ) ≤ i ∧ i ≤ 1 ∧ i%2=(1:ℤ)%2
    exact ⟨lo,hi,by omega⟩
  induction n with
  | zero =>
    have unit : (1 : ZMod d→ℂ)=harmonic (l:=d) 0 := by
      funext x
      change (1:ℂ)=ZMod.stdAddChar (((0:ℤ):ZMod d)*x)
      rw [Int.cast_zero,zero_mul,AddChar.map_zero_eq_one]
    rw [pow_zero,unit]
    exact .atom _ (by norm_num [window])
  | succ n ih =>
    rw [pow_succ]
    refine product (fun i j hi hj=>?_) ih simple
    simp only [window,Nat.cast_succ,Nat.cast_one] at *
    omega

private theorem polynomial_band {d : ℕ} [NeZero d] :
    Band (fun i=>i∈harmonics 25) (fun x : ZMod d => (poly (sine x):ℂ)) := by
  let P (k : ℤ) := k∈harmonics 25
  let f (x : ZMod d) : ℂ := sine x
  let z (i : Fin 13) : ℂ := (coeff i : ℂ)/denominator
  let g (i : Fin 13) := z i • f^(2*i.val+1)
  have terms (i : Fin 13) : Band P (g i) := by
    apply Band.scale
    refine mono (fun k h=>?_) (powers (2*i.val+1))
    simp only [window,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
    exact mem_harmonics.mpr ⟨by omega,⟨k/2,by omega⟩⟩
  have total (S : Finset (Fin 13)) : Band P (∑ i∈S,g i) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [sum_empty]
      simpa only [zero_smul] using (Band.scale (0:ℂ) (Band.atom 1 (by decide : P 1)) :
        Band P ((0:ℂ) • (harmonic (l:=d) 1)))
    | insert i S hi ih => rw [sum_insert hi]; exact .add (terms i) ih
  have eq : (fun x : ZMod d => (poly (sine x):ℂ))=(∑ i : Fin 13,g i) := by
    funext x
    simp only [poly,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast,
      Complex.ofReal_pow,Complex.ofReal_natCast,Finset.sum_apply,g,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,
      z,f,sum_div,div_mul_eq_mul_div]
  exact eq ▸ total univ

theorem zero_mean {d : ℕ} [NeZero d] {a b c e : ZMod d} (free : NoRelation 25 a b c e) :
    ∑ t : ZMod d,poly (sine (t*a))*poly (sine (t*b))*poly (sine (t*c))*poly (sine (t*e))=0 := by
  apply Complex.ofReal_injective
  push_cast
  let f (x : ZMod d) : ℂ := poly (sine x)
  have band : Band (fun i=>i∈harmonics 25) f := polynomial_band
  have eq : ∑ t : ZMod d, ZMod.stdAddChar (t*0)*(f (t*a)*(f (t*b)*(f (t*c)*(f (t*e)*1))))=0 := by
    apply peel band; intro i hi
    apply peel band; intro j hj
    apply peel band; intro k hk
    apply peel band; intro m hm
    simp only [zero_add,mul_one,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d),
      if_neg (free i j k m hi hj hk hm),Nat.cast_zero]
  simpa only [f,mul_zero,AddChar.map_zero_eq_one,one_mul,mul_one,mul_assoc] using eq

private theorem single_abs {x : ℝ} (hx : |x|≤1) : |mark x-poly x|≤1-|poly x| := by
  obtain ⟨lo,hi⟩ := abs_le.mp (bounded hx)
  by_cases neg : x<0
  · have s := monotone neg.le
    rw [zero] at s
    rw [mark,if_pos neg,abs_of_nonpos (by linarith : -1-poly x≤0),abs_of_nonpos s]
    linarith
  · have s := monotone (le_of_not_gt neg)
    rw [zero] at s
    rw [mark,if_neg neg,abs_of_nonneg (by linarith : 0≤1-poly x),abs_of_nonneg s]

/-- The measured four-sign correlation differs from the polynomial correlation
by at most this amount, with no frequency-independence assumption. -/
theorem of_absolute_mean {d : ℕ} [Fact d.Prime] (odd : Odd d) (a b c e : (ZMod d)ˣ) (A : ℝ)
    (mean : ∀u : (ZMod d)ˣ, (d:ℝ)*A ≤ ∑ t : ZMod d, |poly (sine (t*u.val))|) :
    |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)-
        ∑t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
          poly (sine (t*c.val))*poly (sine (t*e.val))| ≤ 4*((d:ℝ)-1-d*A) := by
  let S := (univ : Finset (ZMod d)).erase 0
  let F (t : ZMod d) := signal a.val b.val c.val e.val t
  let G (t : ZMod d) := poly (sine (t*a.val))*poly (sine (t*b.val))*
    poly (sine (t*c.val))*poly (sine (t*e.val))
  let C (u : (ZMod d)ˣ) (t : ZMod d) := 1-|poly (sine (t*u.val))|
  have card : (S.card:ℝ)=(d:ℝ)-1 := by simp [S,card_erase_of_mem,ZMod.card,Nat.cast_sub (NeZero.pos d)]
  have sumG : ∑t∈S,G t=∑t,G t := by
    have eq := sum_erase_add univ G (mem_univ (0 : ZMod d))
    have z : G 0=0 := by simp [G,sine,zero]
    rw [z,add_zero] at eq
    exact eq
  have per (u : (ZMod d)ˣ) : ∑t∈S,C u t≤(d:ℝ)-1-d*A := by
    have eq := sum_erase_add univ (C u) (mem_univ (0 : ZMod d))
    have z : C u 0=1 := by simp [C,sine,zero]
    rw [z] at eq
    have full : ∑t,C u t≤(d:ℝ)-d*A := by
      simp only [C,sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
      linarith only [mean u]
    change (∑t∈S,C u t)+1=_ at eq
    linarith only [eq,full]
  have count : (S.filter fun t=>F t<0).card=2*OddGridNearHalf.distance a b c e := by
    have eq : S.filter (fun t=>F t<0)=univ.filter (fun t=>F t<0) := by
      ext t; by_cases h : t=0
      · simp [S,h,F,signal,sine]
      · simp [S,h]
    rw [eq]; exact OddPrefixSineSites.negative_sites odd a b c e
  have sumF : ∑t∈S,mark (F t)=(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ) := by
    calc
      _ = ∑t∈S,(1-2*(if F t<0 then (1:ℝ) else 0)) := by
        apply sum_congr rfl; intro t _; unfold mark; split <;> norm_num
      _ = _ := by
        rw [sum_sub_distrib,←mul_sum,sum_boole,sum_const,nsmul_eq_mul,mul_one,card,count]
        push_cast; ring
  have point (t : ZMod d) (ht : t∈S) : |mark (F t)-G t|≤C a t+C b t+C c t+C e t := by
    have non (u : (ZMod d)ˣ) := sine_ne_zero odd (mul_ne_zero (ne_of_mem_erase ht) u.ne_zero)
    have bd (u : (ZMod d)ˣ) := bounded (sine_le_one (t*u.val))
    have ep (u : (ZMod d)ˣ) := single_abs (sine_le_one (t*u.val))
    dsimp only [F,G,signal,C]
    rw [mark_mul (mul_ne_zero (mul_ne_zero (non a) (non b)) (non c)) (non e),
      mark_mul (mul_ne_zero (non a) (non b)) (non c),mark_mul (non a) (non b)]
    let x := sine (t*a.val)
    let y := sine (t*b.val)
    let z := sine (t*c.val)
    let w := sine (t*e.val)
    have h1 := product_error (x:=mark x) (y:=mark y) (u:=poly x) (v:=poly y) (abs_mark _).le (bd b)
    have h2 := product_error (x:=mark x*mark y) (y:=mark z) (u:=poly x*poly y) (v:=poly z)
      (by simp [abs_mul,abs_mark]) (bd c)
    have h3 := product_error (x:=mark x*mark y*mark z) (y:=mark w) (u:=poly x*poly y*poly z) (v:=poly w)
      (by simp [abs_mul,abs_mark]) (bd e)
    exact h3.trans (add_le_add (h2.trans (add_le_add (h1.trans (add_le_add (ep a) (ep b))) (ep c))) (ep e))
  have diff : |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)-∑ t,G t| ≤
      ∑t∈S,(C a t+C b t+C c t+C e t) := by
    rw [←sumF,←sumG,←sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum point)
  simp only [sum_add_distrib] at diff
  change |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)-∑ t,G t|≤_
  linarith only [diff,per a,per b,per c,per e]

theorem finite_error {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ) :
    |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)-
        ∑t : ZMod d,poly (sine (t*a.val))*poly (sine (t*b.val))*
          poly (sine (t*c.val))*poly (sine (t*e.val))| ≤ 4*((d:ℝ)-1-d*(energy:ℝ)) := by
  apply of_absolute_mean odd
  intro u
  rw [←square_mean wide u]
  apply sum_le_sum; intro t _
  have cap := bounded (sine_le_one (t*u.val))
  nlinarith only [sq_abs (poly (sine (t*u.val))),mul_nonneg (abs_nonneg (poly (sine (t*u.val)))) (sub_nonneg.mpr cap)]

/-- A missing short signed relation makes the comparison polynomial's complete
mean zero. The distance counts positive sites in the half-grid. -/
theorem finite_bound {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 25 a.val b.val c.val e.val) :
    |(d:ℝ)-1-4*(OddGridNearHalf.distance a b c e:ℝ)| ≤ 4*((d:ℝ)-1-d*(energy:ℝ)) := by
  simpa only [zero_mean free,sub_zero] using finite_error odd wide a b c e

/-- More than one third of the entire half-grid differs. -/
theorem more_than_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (free : NoRelation 25 a.val b.val c.val e.val) :
    d-1 < 6*OddGridNearHalf.distance a b c e := by
  have h := (le_abs_self _).trans (finite_bound odd wide a b c e free)
  have en : (11:ℝ)/12<(energy:ℝ) := by norm_num [energy]
  have helper {n E x : ℝ} (pos : 0<n) (E0 : 11/12<E) (bound : n-1-4*x≤4*(n-1-n*E)) :
      n-1<6*x := by nlinarith only [bound,mul_pos pos (sub_pos.mpr E0)]
  have lt := helper (by positivity : 0<(d:ℝ)) en h
  have cast : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
  rw [←cast] at lt
  exact_mod_cast lt

/-- The positive sites in an arbitrary initial segment that differ. -/
noncomputable def sites {d : ℕ} (a b c e : (ZMod d)ˣ) (J : ℕ) :=
  (Icc 1 J).filter fun j : ℕ => column a (j:ZMod d)+column b j≠column c j+column e j

/-- The suffix can hide at most one distinguishing answer at each unobserved site. -/
theorem suffix_cap {d J : ℕ} [Fact d.Prime] (a b c e : (ZMod d)ˣ) :
    OddGridNearHalf.distance a b c e ≤ (sites a b c e J).card+(d/2-J) := by
  have sub : sites a b c e (d/2) ⊆ sites a b c e J ∪ Ioc J (d/2) := by
    intro j hj
    obtain ⟨inc,ne⟩ := mem_filter.mp hj
    obtain ⟨lo,hi⟩ := mem_Icc.mp inc
    by_cases early : j≤J
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨lo,early⟩,ne⟩)
    · exact mem_union_right _ (mem_Ioc.mpr ⟨by omega,hi⟩)
  have cap := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Ioc] at cap
  exact cap

/-- At every horizon J at least J−157d/480 (strict) differences remain. -/
theorem prefix_count {d J : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 25 a.val b.val c.val e.val) (half : J≤d/2) :
    480*J < 157*d+480*(sites a b c e J).card := by
  let D := OddGridNearHalf.distance a b c e
  have h := (le_abs_self _).trans (finite_bound odd wide a b c e free)
  have en : (443:ℝ)/480<(energy:ℝ) := by norm_num [energy]
  have helper {n E x : ℝ} (pos : 0<n) (E0 : 443/480<E) (bound : n-1-4*x≤4*(n-1-n*E)) :
      83*n<480*x := by nlinarith only [bound,mul_pos pos (sub_pos.mpr E0)]
  have lt : 83*d<480*D := by exact_mod_cast helper (by positivity : 0<(d:ℝ)) en h
  have cap := suffix_cap (J:=J) a b c e
  change D ≤ _ at cap
  omega

theorem many_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d) (a b c e : (ZMod d)ˣ)
    (free : NoRelation 25 a.val b.val c.val e.val) :
    d<160*(sites a b c e ((d+2)/3)).card := by
  have cap := prefix_count (J:=(d+2)/3) odd wide a b c e free (by omega)
  omega

theorem earlier {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (free : NoRelation 25 a.val b.val c.val e.val) :
    ∃ j : ℕ, 0<j ∧ j≤(157*d+479)/480 ∧
      column a (j:ZMod d)+column b j≠column c j+column e j := by
  let J := (157*d+479)/480
  have cap := prefix_count (J:=J) odd wide a b c e free (by dsimp [J]; omega)
  have pos : 0<(sites a b c e J).card := by dsimp [J] at *; omega
  obtain ⟨j,hj⟩ := card_pos.mp pos
  obtain ⟨inc,ne⟩ := mem_filter.mp hj
  exact ⟨j,(mem_Icc.mp inc).1,(mem_Icc.mp inc).2,ne⟩

theorem first_third {d : ℕ} [Fact d.Prime] (odd : Odd d) (wide : 50<d)
    (a b c e : (ZMod d)ˣ) (free : NoRelation 25 a.val b.val c.val e.val) :
    ∃ j : ℕ, 0<j ∧ j≤(d+2)/3 ∧ column a (j:ZMod d)+column b j≠column c j+column e j := by
  obtain ⟨j,lo,hi,ne⟩ := earlier odd wide a b c e free
  exact ⟨j,lo,by omega,ne⟩

/-- The first omitted odd magnitude already cancels for this equal-product
comparison at 401: 23 + 27·8 + 27·2 + 27·4 = 401. -/
theorem control_401 : NoRelation 25 (1:ZMod 401) 8 2 4 ∧ ¬NoRelation 27 (1:ZMod 401) 8 2 4 := by
  refine ⟨OddGridNearHalf.powers_of_two (by decide),?_⟩
  intro free
  exact free 23 27 27 27 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

end PrimeFactors.OddGridDegreeTwentyFive
