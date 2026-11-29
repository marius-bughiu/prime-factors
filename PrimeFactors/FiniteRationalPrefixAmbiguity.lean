import PrimeFactors.FractionalTotientSlices
import PrimeFactors.JacobiEighthParity
import PrimeFactors.FixedWidthSquareDecisionWheel

/-! A finite set of rational denominators leaves opposite prime-sum residues
indistinguishable by inclusive Jacobi prefix parities. -/

namespace PrimeFactors.FiniteRationalPrefixAmbiguity

open Finset JacobiEighthParity FractionalNonunitPrefix
open private PrimeFactors.FractionalNonunitPrefix.times from PrimeFactors.FractionalNonunitPrefix
open private PrimeFactors.FractionalTotientSlices.sum_quotients from PrimeFactors.FractionalTotientSlices
open private PrimeFactors.FixedWidthSquareDecisionWheel.window_prime from PrimeFactors.FixedWidthSquareDecisionWheel

/-- Inclusion-exclusion at an unrestricted endpoint, including complete periods. -/
theorem count_all {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (L : ℕ) :
    (nonunits (p*q) L).card + L/(p*q) = L/p + L/q := by
  let multiples (d : ℕ) := (Ioc 0 L).filter fun t => d ∣ t
  have union : multiples p ∪ multiples q = nonunits (p*q) L := by
    ext t
    simp only [multiples, FractionalNonunitPrefix.nonunits, mem_union, mem_filter, Nat.coprime_mul_iff_right,
      not_and_or, PrimeFactors.FractionalNonunitPrefix.times _ _ pp,
      PrimeFactors.FractionalNonunitPrefix.times _ _ qp]
    tauto
  have inter : multiples p ∩ multiples q = multiples (p*q) := by
    ext t
    have cop := (Nat.coprime_primes pp qp).mpr ne
    have iff : p*q ∣ t ↔ p ∣ t ∧ q ∣ t :=
      ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
        fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [multiples, mem_inter, mem_filter, iff]
    tauto
  have eq := card_union_add_card_inter (multiples p) (multiples q)
  simpa only [union, inter, multiples, Nat.Ioc_filter_dvd_card_eq_div] using eq

/-- The four floor terms include the overlap of prime multiples when the
numerator is at least the denominator. -/
theorem raw_four_floors {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q) (j d : ℕ) :
    (characterSum (p*q) (j*(p*q)/d) : ZMod 2) =
      (j*(p*q)/d : ℕ) - (j*p/d : ℕ) - (j*q/d : ℕ) + (j/d : ℕ) := by
  have quotient (a b : ℕ) (pos : 0 < a) : j*(a*b)/d/a = j*b/d := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d a, ← Nat.div_div_eq_div_mul,
      show j*(a*b)=j*b*a by ring, Nat.mul_div_cancel _ pos]
  have main := parity (Nat.mul_ne_zero pp.ne_zero qp.ne_zero) (j*(p*q)/d)
  have eq := count_all pp qp ne (j*(p*q)/d)
  rw [quotient p q pp.pos, show j*(p*q)/d/q = j*p/d by rw [Nat.mul_comm p q]; exact quotient q p qp.pos,
    show j*(p*q)/d/(p*q) = j/d by simpa using quotient (p*q) 1 (Nat.mul_pos pp.pos qp.pos)] at eq
  have cast := congrArg (Nat.cast : ℕ → ZMod 2) eq
  push_cast at cast
  linear_combination main - cast

private theorem floor_bit {a b d : ℕ} (eq : a ≡ b [MOD d*2]) (j : ℕ) :
    ((j*a/d : ℕ) : ZMod 2) = (j*b/d : ℕ) := by
  apply (ZMod.natCast_eq_natCast_iff ..).mpr
  have h := congrArg (· / d) (eq.mul_left j : (j*a)%(d*2)=(j*b)%(d*2))
  simpa only [Nat.mod_mul_right_div_self] using h

private theorem twice_zero (a : ZMod 2) : a+a=0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem mirrored_floor {a b d : ℕ} (pos : 0 < d) (unit : d.Coprime a)
    (reflect : d*2 ∣ a+b) (j : ℕ) :
    ((j*a/d : ℕ) : ZMod 2) + (j*b/d : ℕ) + (if d ∣ j then 0 else 1) = 0 := by
  have div : d*2 ∣ j*a+j*b := by rw [← Nat.mul_add]; exact dvd_mul_of_dvd_right reflect j
  have all := floor_bit (Nat.modEq_zero_iff_dvd.mpr div) 1
  simp only [one_mul,Nat.zero_div,Nat.cast_zero] at all
  by_cases dj : d ∣ j
  · have eq := Nat.add_div_of_dvd_right (b:=j*b) (dvd_mul_of_dvd_left dj a)
    rw [if_pos dj,add_zero,← Nat.cast_add,← eq,all]
  · have eq := PrimeFactors.FractionalTotientSlices.sum_quotients pos
        ((dvd_mul_right d 2).trans div) (fun h => dj (unit.dvd_mul_right.mp h))
    rw [if_neg dj,← Nat.cast_one (R:=ZMod 2),← Nat.cast_add,← Nat.cast_add,eq,all]

/-- Simultaneous negation of both factor classes preserves every raw prefix
parity at this denominator, including nonzero profiles and repeated periods. -/
theorem reflected_profile {p q a b d : ℕ} (pp : p.Prime) (qp : q.Prime) (pq : p ≠ q)
    (ap : a.Prime) (bp : b.Prime) (ab : a ≠ b) (pos : 0 < d)
    (pu : d.Coprime p) (qu : d.Coprime q) (pa : d*2 ∣ p+a) (qb : d*2 ∣ q+b)
    (j : ℕ) : (characterSum (p*q) (j*(p*q)/d) : ZMod 2) =
      (characterSum (a*b) (j*(a*b)/d) : ZMod 2) := by
  have negs {x y : ℕ} (div : d*2 ∣ x+y) : (x : ZMod (d*2)) = -(y : ZMod (d*2)) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,← Nat.cast_zero (R:=ZMod (d*2))]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.modEq_zero_iff_dvd.mpr div)
  have prod : p*q ≡ a*b [MOD d*2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul, Nat.cast_mul, negs pa, negs qb, neg_mul_neg]
  rw [raw_four_floors pp qp pq, raw_four_floors ap bp ab, floor_bit prod]
  linear_combination -mirrored_floor pos pu pa j + mirrored_floor pos qu qb j +
    twice_zero ((j*a/d : ℕ) : ZMod 2) - twice_zero ((j*q/d : ℕ) : ZMod 2)

/-- Every profile of an actual product coprime to the common modulus has
arbitrarily large prime realizations with the opposite sum modulo that modulus. -/
theorem matching_product {T p q : ℕ} [NeZero T] (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (pu : p.Coprime T) (qu : q.Coprime T) (B : ℕ) :
    ∃ a b : ℕ, B < a ∧ a < b ∧ a.Prime ∧ b.Prime ∧ a*b ≡ p*q [MOD T] ∧
      T ∣ (p+q)+(a+b) ∧ ∀ d : ℕ, 0 < d → d*2 ∣ T → ∀ j : ℕ,
        (characterSum (p*q) (j*(p*q)/d) : ZMod 2) =
          (characterSum (a*b) (j*(a*b)/d) : ZMod 2) := by
  let u := -(ZMod.unitOfCoprime p pu)
  let v := -(ZMod.unitOfCoprime q qu)
  obtain ⟨a,big,ap,ac⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
  obtain ⟨b,lt,bp,bc⟩ := Nat.forall_exists_prime_gt_and_eq_mod v.isUnit a
  have pa : (a : ZMod T) = -(p : ZMod T) := by simpa [u] using ac
  have qb : (b : ZMod T) = -(q : ZMod T) := by simpa [v] using bc
  have pair {x y : ℕ} (eq : (y : ZMod T) = -(x : ZMod T)) : T ∣ x+y := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [eq]
  have first := pair pa
  have second := pair qb
  refine ⟨a,b,big,lt,ap,bp,?_,?_,?_⟩
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [pa,qb]
  · simpa only [Nat.add_add_add_comm p a q b] using dvd_add first second
  · intro d pos div j
    have sub := (dvd_mul_right d 2).trans div
    exact reflected_profile pp qp ne ap bp lt.ne pos (pu.symm.of_dvd_left sub)
      (qu.symm.of_dvd_left sub) (div.trans first) (div.trans second) j

/-- Equal factor classes and product class one modulo twice a denominator
make every numerator return zero. -/
theorem zero_profile {p q d : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (same : p ≡ q [MOD d*2]) (one : p*q ≡ 1 [MOD d*2]) (j : ℕ) :
    (characterSum (p*q) (j*(p*q)/d) : ZMod 2) = 0 := by
  rw [raw_four_floors pp qp ne, floor_bit one, mul_one, floor_bit same]
  linear_combination twice_zero ((j/d:ℕ):ZMod 2) - twice_zero ((j*q/d:ℕ):ZMod 2)

/-- For any fixed positive finite wheel and finite set of denominators, there
are balanced prime pairs above any bound on each side of the sign ambiguity.
`negative = false` gives sum 2 and `true` gives 510. Every possible numerator
at each listed denominator yields zero. The width is shared within each pair. -/
theorem signed_products (D : Finset ℕ) (valid : ∀ d ∈ D, 0 < d) (M B : ℕ) (mp : 0 < M)
    (negative : Bool) : ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      Nat.log 2 p = Nat.log 2 q ∧ p*q ≡ 1 [MOD M] ∧ p*q ≡ 1 [MOD 512] ∧
      (p+q)%512 = (if negative then 510 else 2) ∧
      ∀ d ∈ D, ∀ j : ℕ, (characterSum (p*q) (j*(p*q)/d) : ZMod 2) = 0 := by
  let K := M * ∏ d ∈ D, d
  let T := 512*K
  have kp : 0 < K := Nat.mul_pos mp (Finset.prod_pos valid)
  letI : NeZero T := ⟨(Nat.mul_pos (by decide : 0<512) kp).ne'⟩
  let u : (ZMod T)ˣ := if negative then -1 else 1
  obtain ⟨p,q,big,lt,pp,qp,width,pclass,qclass⟩ :=
    SquareDecisionWheelObstruction.same_width_primes u B
  have same := (ZMod.natCast_eq_natCast_iff p q T).mp (pclass.trans qclass.symm)
  have prod : p*q ≡ 1 [MOD T] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_mul,pclass,qclass]
    cases negative <;> simp [u]
  have target : 512 ∣ T := dvd_mul_right ..
  have visible : M ∣ T := (dvd_mul_right M _).trans (dvd_mul_left K 512)
  refine ⟨p,q,big,lt,pp,qp,width,prod.of_dvd visible,prod.of_dvd target,?_,?_⟩
  · have projected := congrArg (ZMod.castHom target (ZMod 512)) pclass
    have first : (p : ZMod 512) = (if negative then -1 else 1) := by
      cases negative with
      | false =>
        change ZMod.castHom target (ZMod 512) (p : ZMod T) =
          ZMod.castHom target (ZMod 512) 1 at projected
        rwa [map_natCast, map_one] at projected
      | true =>
        change ZMod.castHom target (ZMod 512) (p : ZMod T) =
          ZMod.castHom target (ZMod 512) (-1) at projected
        rwa [map_natCast, map_neg, map_one] at projected
    have second := (ZMod.natCast_eq_natCast_iff p q 512).mpr (same.of_dvd target)
    have s : ((p+q : ℕ) : ZMod 512) = ((if negative then 510 else 2 : ℕ) : ZMod 512) := by
      rw [Nat.cast_add, ← second, first]
      cases negative <;> decide
    have sum := (ZMod.natCast_eq_natCast_iff ..).mp s
    cases negative <;> exact sum
  · intro d hd j
    have factor : d ∣ K := (Finset.dvd_prod_of_mem id hd).trans (dvd_mul_left _ M)
    obtain ⟨k,hk⟩ := factor
    have div : d*2 ∣ T := ⟨256*k, by dsimp [T]; rw [hk]; ring⟩
    exact zero_profile pp qp lt.ne (same.of_dvd div) (prod.of_dvd div) j

/-- Even an arbitrary function of the full numerator-indexed profile and the
visible product remainder errs on some balanced prime pair above the bound. -/
theorem finite_reader_fails (D : Finset ℕ) (valid : ∀ d ∈ D, 0 < d) (M B : ℕ) (mp : 0 < M)
    (read : ℕ → (D → ℕ → ZMod 2) → ℕ) :
    ∃ p q : ℕ, B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ Nat.log 2 p = Nat.log 2 q ∧
      p*q ≡ 1 [MOD M] ∧ p*q ≡ 1 [MOD 512] ∧
      read ((p*q)%M) (fun d j => (characterSum (p*q) (j*(p*q)/d.val) : ZMod 2)) ≠ (p+q)%512 := by
  let guess := read (1%M) (fun _ _ => 0)
  obtain ⟨p,q,big,lt,pp,qp,width,visible,one,sum,zeros⟩ :=
    signed_products D valid M B mp (decide (guess=2))
  refine ⟨p,q,big,lt,pp,qp,width,visible,one,?_⟩
  have profile : (fun (d : D) (j : ℕ) => (characterSum (p*q) (j*(p*q)/d.val) : ZMod 2)) =
      fun _ _ => 0 := funext fun d => funext fun j => zeros d.val d.property j
  rw [show (p*q)%M=1%M from visible,profile,sum]
  change guess ≠ if decide (guess=2) then 510 else 2
  by_cases h : guess=2 <;> simp [h]

/-- A matched pair with a nonzero reading. Both complete profiles agree
whenever twice the denominator divides 240. -/
theorem nonzero_control : (characterSum 161 (161/5) : ZMod 2) = 1 ∧
    ∀ d : ℕ, 0 < d → d*2 ∣ 240 → ∀ j : ℕ,
      (characterSum 161 (j*161/d) : ZMod 2) = (characterSum 106481 (j*106481/d) : ZMod 2) := by
  constructor
  · have h := raw_four_floors (p:=7) (q:=23) (by decide) (by decide) (by decide) 1 5
    exact h.trans (by decide)
  · intro d pos div j
    have sub := (dvd_mul_right d 2).trans div
    exact reflected_profile (p:=7) (q:=23) (a:=233) (b:=457)
      (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num) (by decide) pos
      ((by decide : Nat.Coprime 240 7).of_dvd_left sub)
      ((by decide : Nat.Coprime 240 23).of_dvd_left sub)
      (div.trans (by decide)) (div.trans (by decide)) j

set_option exponentiation.threshold 4096

/-- Both signed sums at one prescribed full product width, using the published
Bennett–Martin–O'Bryant–Rechnitzer theta inequality as an explicit premise.
At d = 3840 alone this includes all 3839 proper numerator positions. -/
theorem full_width (analytic : FixedWidthSquareDecisionWheel.ThetaInput 7680 8000000000)
    (negative : Bool) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
      FixedWidthSquareDecisionWheel.Windows (2^1020) p q ∧
      2^2047 ≤ p*q ∧ p*q < 2^2048 ∧ p*q ≡ 1 [MOD 7680] ∧
      (p+q)%512 = (if negative then 510 else 2) ∧
      ∀ d : ℕ, d ∣ 3840 → ∀ j : ℕ, (characterSum (p*q) (j*(p*q)/d) : ZMod 2) = 0 := by
  let X := (2:ℕ)^1020
  let a : ℕ := if negative then 7679 else 1
  have small : a < 7680 := by cases negative <;> decide
  have unit : a.Coprime 7680 := by cases negative <;> decide
  have phi : (7680:ℕ).totient = 2048 := by
    rw [show (7680:ℕ)=(2:ℕ)^(8+1)*15 by decide +kernel,
      Nat.totient_mul (by decide : ((2:ℕ)^(8+1)).Coprime 15),
      Nat.totient_prime_pow_succ Nat.prime_two 8]
    decide
  have scale : ((7680:ℕ).totient : ℝ) ≤ 5*Real.log X := by
    rw [phi]; simp only [X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    linarith only [Real.log_two_gt_d9]
  have start : 8000000000 ≤ X := by decide +kernel
  have pos : 0 < X := pow_pos (by decide) _
  obtain ⟨p,pp,pc,p0,p1⟩ := PrimeFactors.FixedWidthSquareDecisionWheel.window_prime
    (A:=12*X) analytic small unit start pos scale (by omega) (by omega)
  obtain ⟨q,qp,qc,q0,q1⟩ := PrimeFactors.FixedWidthSquareDecisionWheel.window_prime
    (A:=14*X) analytic small unit start pos scale (by omega) (by omega)
  have win : FixedWidthSquareDecisionWheel.Windows X p q := ⟨p0,by omega,q0,by omega⟩
  have size := FixedWidthSquareDecisionWheel.sizes win
  have pm : p ≡ a [MOD 7680] := pc.trans (Nat.mod_eq_of_lt small).symm
  have qm : q ≡ a [MOD 7680] := qc.trans (Nat.mod_eq_of_lt small).symm
  have prod : p*q ≡ 1 [MOD 7680] := (pm.mul qm).trans (by cases negative <;> decide)
  refine ⟨p,q,pp,qp,win,size.2.2.2.1,size.2.2.2.2.1,prod,?_,?_⟩
  · have sum := (pm.add qm).of_dvd (by decide : 512 ∣ 7680)
    have tab : (a+a)%512 = (if negative then 510 else 2) := by cases negative <;> decide +kernel
    exact (show (p+q)%512=(a+a)%512 from sum).trans tab
  · intro d hd j
    have dv : d*2 ∣ 7680 := mul_dvd_mul hd (dvd_refl 2)
    exact zero_profile pp qp size.2.1.ne ((pm.trans qm.symm).of_dvd dv) (prod.of_dvd dv) j

end PrimeFactors.FiniteRationalPrefixAmbiguity
