import PrimeFactors.SquareDecisionWheelObstruction
import PrimeFactors.WideResiduePrimeSupply
import PrimeFactors.PrimeResidueRealization

/-! # Both composite square answers at the same prescribed factor width

The analytic input is the unconditional, published theta inequality of
Bennett, Martin, O'Bryant and Rechnitzer, Theorem 1.2. It is an explicit
premise here. The threshold depends on the fixed wheel. Every sufficiently
large common width supports each admissible answer in each unit product class.

Source: https://personal.math.ubc.ca/~bennett/BeMaObRe-IJM-2018.pdf#page=5
-/

namespace PrimeFactors.FixedWidthSquareDecisionWheel

open Finset Real WideResiduePrimeSupply DyadicSquareDecisionReadout
open private PrimeFactors.SingleSquareSumModSixteen.square_local
  PrimeFactors.SingleSquareSumModSixteen.localBit from PrimeFactors.SingleSquareSumModSixteen
open private PrimeFactors.DyadicSquareDecisionReadout.two_product from PrimeFactors.DyadicSquareDecisionReadout

open private PrimeFactors.PrimeResidueRealization.endpoint PrimeFactors.PrimeResidueRealization.log_bounds
  PrimeFactors.PrimeResidueRealization.unique_products from PrimeFactors.PrimeResidueRealization

noncomputable def theta (T a x : ℕ) : ℝ := ∑ p ∈ through T a x, Real.log p

/-- Common weakened constant 1/160 in Theorem 1.2, at natural endpoints.
L is any valid starting point for this modulus. -/
def ThetaInput (T L : ℕ) : Prop := ∀ a<T, a.Coprime T → ∀ x : ℕ, L≤x →
  |theta T a x-(x:ℝ)/T.totient| ≤ x/(160*Real.log x)

private theorem endpoint {T L X a x : ℕ} [NeZero T] (analytic : ThetaInput T L)
    (ha : a<T) (unit : a.Coprime T) (start : L≤X) (pos : 0<X)
    (scale : (T.totient:ℝ)≤5*Real.log X) (lo : X≤x) (hi : x≤15*X) :
    |theta T a x-(x:ℝ)/T.totient|≤15*(X:ℝ)/(32*T.totient) := by
  have phi : (0:ℝ)<T.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos T)
  have xp : (0:ℝ)<X := by exact_mod_cast pos
  have logOrd := Real.log_le_log xp (by exact_mod_cast lo : (X:ℝ)≤x)
  refine (analytic a ha unit x (start.trans lo)).trans ?_
  apply div_le_div₀ (by positivity) (by exact_mod_cast hi) (by positivity)
  linarith only [scale,logOrd]

/-- Each of the width-X windows inside [X,15X] has at least this prime-log
mass in every unit residue class. -/
theorem window_mass {T L X a A : ℕ} [NeZero T] (analytic : ThetaInput T L)
    (ha : a<T) (unit : a.Coprime T) (start : L≤X) (pos : 0<X)
    (scale : (T.totient:ℝ)≤5*Real.log X) (lo : X≤A) (hi : A+X≤15*X) :
    (X:ℝ) ≤ 16*(T.totient:ℝ)* ∑ p ∈ inBand T a A X, Real.log p := by
  have low := (abs_le.mp (endpoint analytic ha unit start pos scale lo (by omega))).2
  have high := (abs_le.mp (endpoint analytic ha unit start pos scale (by omega) hi)).1
  have inc : through T a A⊆through T a (A+X) :=
    filter_subset_filter _ (range_mono (by omega))
  have mass := sum_sdiff inc (f:=fun p : ℕ => Real.log p)
  change (∑ p ∈ inBand T a A X, Real.log p) + theta T a A = theta T a (A+X) at mass
  have phi : (0:ℝ)<T.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos T)
  rw [Nat.cast_add] at high
  have delta : (X:ℝ)/(16*T.totient) =
      ((A+X:ℝ)/T.totient-15*X/(32*T.totient))-(A/T.totient+15*X/(32*T.totient)) := by
    field_simp
    ring
  have bound : (X:ℝ)/(16*T.totient)≤∑ p ∈ inBand T a A X, Real.log p := by
    linarith only [low,high,mass,delta]
  simpa only [mul_comm] using (div_le_iff₀ (by positivity : (0:ℝ)<16*T.totient)).mp bound

private theorem window_prime {T L X a A : ℕ} [NeZero T] (analytic : ThetaInput T L)
    (ha : a<T) (unit : a.Coprime T) (start : L≤X) (pos : 0<X)
    (scale : (T.totient:ℝ)≤5*Real.log X) (lo : X≤A) (hi : A+X≤15*X) :
    ∃ p : ℕ, p.Prime ∧ p%T=a ∧ A<p ∧ p≤A+X := by
  have mass := window_mass analytic ha unit start pos scale lo hi
  have nonempty : (inBand T a A X).Nonempty := by
    by_contra no
    rw [Finset.not_nonempty_iff_eq_empty.mp no,sum_empty,mul_zero] at mass
    exact (not_le_of_gt (by exact_mod_cast pos : (0:ℝ)<X)) mass
  obtain ⟨p,hp⟩ := nonempty
  exact ⟨p,mem_band.mp hp⟩

/-- Individual prime classes modulo eight determine both square answers
when transferred between distinct odd prime pairs. -/
theorem transfer {p q r t : ℕ} (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (tp : t.Prime)
    (pq : p<q) (rt : r<t) (pl : 2<p) (rl : 2<r)
    (pr : p≡r [MOD 8]) (qt : q≡t [MOD 8]) (f s : Bool) :
    Answers (p*q) f s ↔ Answers (r*t) f s := by
  have prod := pr.mul qt
  have p4 : p%4=r%4 := pr.of_dvd (by decide)
  have n4 : (p*q)%4=(r*t)%4 := prod.of_dvd (by decide)
  have p8 : p%8=r%8 := pr
  have q8 : q%8=t%8 := qt
  have n8 : (p*q)%8=(r*t)%8 := prod
  simp only [Answers,PrimeFactors.SingleSquareSumModSixteen.square_local pp qp pq.ne pl.ne'
    (pl.trans pq).ne',PrimeFactors.SingleSquareSumModSixteen.square_local rp tp rt.ne rl.ne'
    (rl.trans rt).ne',PrimeFactors.DyadicSquareDecisionReadout.two_product pp qp pq.ne pl.ne'
    (pl.trans pq).ne',PrimeFactors.DyadicSquareDecisionReadout.two_product rp tp rt.ne rl.ne'
    (rl.trans rt).ne',PrimeFactors.SingleSquareSumModSixteen.localBit,p4,n4,p8,q8,n8]

/-- Separated factor windows with a fixed bound on both sides of their ratio. -/
def Windows (X p q : ℕ) : Prop := 12*X<p ∧ p≤13*X ∧ 14*X<q ∧ q≤15*X

theorem all_answers {T L w n : ℕ} [NeZero T] (analytic : ThetaInput T L)
    (eight : 8∣T) (unit : n.Coprime T) (start : L≤2^w) (room : T.totient≤3*w)
    (f s : Bool) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Windows (2^w) p q ∧
      p*q≡n [MOD T] ∧ Answers (p*q) f s := by
  let X := (2:ℕ)^w
  have pos : 0<X := pow_pos (by decide) _
  have phi : (T.totient:ℝ)≤3*w := by exact_mod_cast room
  have scale : (T.totient:ℝ)≤5*Real.log X := by
    simp only [X,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have l : (3:ℝ)≤5*Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have step := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg w)
    linarith only [step,phi]
  obtain ⟨r,t,large,rt,rp,tp,prod,ans⟩ :=
    SquareDecisionWheelObstruction.all_answers eight unit (max 2 T) f s
  have cop {v : ℕ} (vp : v.Prime) (big : T<v) : (v%T).Coprime T := by
    change (v%T).gcd T=1
    rw [(Nat.mod_modEq v T).gcd_eq]
    exact vp.coprime_iff_not_dvd.mpr (fun bad => (not_le_of_gt big) (Nat.le_of_dvd (NeZero.pos T) bad))
  have small := (le_max_right 2 T).trans_lt large
  obtain ⟨p,pp,pclass,p0,p1⟩ := window_prime analytic (Nat.mod_lt r (NeZero.pos T))
    (cop rp small) start pos scale (A:=12*X) (by omega) (by omega)
  obtain ⟨q,qp,qclass,q0,q1⟩ := window_prime analytic (Nat.mod_lt t (NeZero.pos T))
    (cop tp (small.trans rt)) start pos scale (A:=14*X) (by omega) (by omega)
  have pc : p≡r [MOD T] := pclass
  have qc : q≡t [MOD T] := qclass
  have pq : p<q := by omega
  refine ⟨p,q,pp,qp,⟨p0,by omega,q0,by omega⟩,(pc.mul qc).trans prod,?_⟩
  exact (transfer pp qp rp tp pq rt (by omega) ((le_max_left 2 T).trans_lt large)
    (pc.of_dvd eight) (qc.of_dvd eight) f s).mpr ans

/-- The realized factors have w+4 bits, the product has 2(w+4) bits,
and their ratio lies strictly between 14/13 and 5/4. -/
theorem sizes {w p q : ℕ} (win : Windows (2^w) p q) :
    2^(w+3)≤p ∧ p<q ∧ q<2^(w+4) ∧ 2^(2*w+7)≤p*q ∧ p*q<2^(2*w+8) ∧
    14*p<13*q ∧ 4*q<5*p := by
  let X := (2:ℕ)^w
  have xp : 0<X := pow_pos (by decide) _
  obtain ⟨p0,p1,q0,q1⟩ := win
  change 12*X<p at p0
  change p≤13*X at p1
  change 14*X<q at q0
  change q≤15*X at q1
  have low := Nat.mul_le_mul p0.le q0.le
  have high := Nat.mul_le_mul p1 q1
  simp only [pow_add,show 2*w=w+w from Nat.two_mul w]
  change X*8≤p ∧ p<q ∧ q<X*16 ∧ X*X*128≤p*q ∧ p*q<X*X*256 ∧ _
  have xx : 0<X*X := Nat.mul_pos xp xp
  exact ⟨by omega,by omega,by omega,by nlinarith only [low,xx],by nlinarith only [high,xx],
    by omega,by omega⟩

/-- For each fixed wheel and analytic threshold, every sufficiently large
prescribed width works simultaneously for all product classes and answers. -/
theorem every_large_width {T L : ℕ} [NeZero T] (analytic : ThetaInput T L) (eight : 8∣T) :
    ∃ w₀ : ℕ, ∀ w≥w₀, ∀ n : ℕ, n.Coprime T → ∀ f s : Bool, ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ Windows (2^w) p q ∧ p*q≡n [MOD T] ∧ Answers (p*q) f s := by
  refine ⟨max L T.totient,?_⟩
  intro w hw n unit f s
  exact all_answers analytic eight unit ((le_max_left ..).trans (hw.trans Nat.lt_two_pow_self.le))
    (by have := (le_max_right L T.totient).trans hw; omega) f s

/-- The existing 9240-wheel BMOR premise is stronger than the common
constant used for arbitrary moduli. -/
theorem wheel_input (bm : PrimeResidueRealization.BMOR) : ThetaInput 9240 8000000000 := by
  intro a ha unit x lo
  rw [show (9240:ℕ).totient=1920 from PrimeResidueRealization.wheel_totient]
  change |PrimeResidueRealization.theta a x-(x:ℝ)/(1920:ℕ)|≤_
  have xp : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have lg := Real.log_pos xp
  refine (bm a ha unit x lo).trans ?_
  apply div_le_div₀ (by positivity) le_rfl (by positivity)
  linarith only [lg]

set_option exponentiation.threshold 4096

private abbrev X₀ : ℕ := 2^1020

private theorem wheel_window {A a : ℕ} (bm : PrimeResidueRealization.BMOR) (ha : a<9240)
    (unit : a.Coprime 9240) (lo : 2^1023≤A) (hi : A+X₀≤2^1024) :
    2^999 < (inBand 9240 a A X₀).card := by
  have low := (abs_le.mp (PrimeFactors.PrimeResidueRealization.endpoint bm ha unit lo
    (by simpa only [show 8*PrimeResidueRealization.B=2^1024 by decide +kernel] using
      (Nat.le_add_right A X₀).trans hi))).2
  have high := (abs_le.mp (PrimeFactors.PrimeResidueRealization.endpoint bm ha unit
    (lo.trans (Nat.le_add_right A X₀)) (by simpa only
      [show 8*PrimeResidueRealization.B=2^1024 by decide +kernel] using hi))).1
  have inc : through 9240 a A⊆through 9240 a (A+X₀) := filter_subset_filter _ (range_mono (by omega))
  have mass := sum_sdiff inc (f:=fun p : ℕ => Real.log p)
  change (∑ p ∈ inBand 9240 a A X₀, Real.log p) + PrimeResidueRealization.theta a A =
    PrimeResidueRealization.theta a (A+X₀) at mass
  have cap : (∑ p ∈ inBand 9240 a A X₀, Real.log p)≤(inBand 9240 a A X₀).card*(710:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ inBand 9240 a A X₀, (710:ℝ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,_,left,right⟩ := mem_band.mp hp
        exact (PrimeFactors.PrimeResidueRealization.log_bounds (lo.trans left.le) (right.trans hi)).2
      _ = _ := by simp
  have margin : (2:ℝ)^999*710<(X₀:ℝ)/1920-2*(8*(PrimeResidueRealization.B:ℝ))/588000 := by
    norm_num [X₀,PrimeResidueRealization.B]
  rw [Nat.cast_add] at high
  have bound : (2:ℝ)^999*710<(inBand 9240 a A X₀).card*710 := by
    apply margin.trans_le
    linear_combination cap + low + high + mass.symm
  exact_mod_cast (lt_of_mul_lt_mul_right bound (by norm_num : (0:ℝ)≤710))

/-- Distinct products at the fixed 2048-bit width in the given class and
the indicated pair of square answers, with the separated factor windows. -/
noncomputable def fullProducts (n : ℕ) (f s : Bool) : Finset ℕ := by
  classical
  exact (range (2^2048)).filter fun N => N≡n [MOD 9240] ∧ Answers N f s ∧
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Windows X₀ p q ∧ N=p*q

attribute [local irreducible] fullProducts inBand through

/-- In every unit class modulo 9240, every admissible square-answer pattern
occurs on more than 2^1998 distinct 2048-bit products, each with the
specified 1024-bit factor windows and ratio constraints. -/
theorem full_population (bm : PrimeResidueRealization.BMOR) {n : ℕ}
    (unit : n.Coprime 9240) (f s : Bool) : 2^1998<(fullProducts n f s).card := by
  classical
  obtain ⟨p,q,pp,qp,win,cl,ans⟩ := all_answers (w:=1020) (wheel_input bm) (by decide)
    unit (by decide +kernel) (by rw [show (9240:ℕ).totient=1920 from PrimeResidueRealization.wheel_totient]; decide) f s
  have info := sizes win
  let A := inBand 9240 (p%9240) (12*X₀) X₀
  let B := inBand 9240 (q%9240) (14*X₀) X₀
  have cop {v : ℕ} (vp : v.Prime) (big : 9240<v) : (v%9240).Coprime 9240 := by
    change (v%9240).gcd 9240=1
    rw [(Nat.mod_modEq v 9240).gcd_eq]
    exact vp.coprime_iff_not_dvd.mpr (fun bad => (not_le_of_gt big) (Nat.le_of_dvd (by decide) bad))
  have pl : 9240<p := (by decide +kernel : 9240<12*X₀).trans win.1
  have manyA : 2^999<A.card := wheel_window bm (Nat.mod_lt _ (by decide)) (cop pp pl)
    (by decide +kernel) (by decide +kernel)
  have manyB : 2^999<B.card := wheel_window bm (Nat.mod_lt _ (by decide)) (cop qp (pl.trans info.2.1))
    (by decide +kernel) (by decide +kernel)
  let prod (v : ℕ×ℕ) := v.1*v.2
  have left {r : ℕ} (hr : r∈A) : r.Prime ∧ r%9240=p%9240 ∧ 12*X₀<r ∧ r≤13*X₀ := by
    simpa only [show 12*X₀+X₀=13*X₀ by decide +kernel] using mem_band.mp hr
  have right {t : ℕ} (ht : t∈B) : t.Prime ∧ t%9240=q%9240 ∧ 14*X₀<t ∧ t≤15*X₀ := by
    simpa only [show 14*X₀+X₀=15*X₀ by decide +kernel] using mem_band.mp ht
  have inj : Set.InjOn prod (↑(A×ˢB) : Set (ℕ×ℕ)) := PrimeFactors.PrimeResidueRealization.unique_products
    (m:=13*X₀) (fun _ h => ⟨(left h).1,(left h).2.2.2⟩)
    (fun _ h => ⟨(right h).1,(by decide +kernel : 13*X₀≤14*X₀).trans_lt (right h).2.2.1⟩)
  have sub : (A×ˢB).image prod⊆fullProducts n f s := by
    intro N hN
    obtain ⟨⟨r,t⟩,h,rfl⟩ := mem_image.mp hN
    obtain ⟨rp,rc,r0,r1⟩ := left (mem_product.mp h).1
    obtain ⟨tp,tc,t0,t1⟩ := right (mem_product.mp h).2
    have windows : Windows X₀ r t := ⟨r0,r1,t0,t1⟩
    have rr := sizes windows
    have rc' : r≡p [MOD 9240] := rc
    have tc' : t≡q [MOD 9240] := tc
    rw [fullProducts,mem_filter,mem_range]
    exact ⟨rr.2.2.2.2.1,(rc'.mul tc').trans cl,
      (transfer rp tp pp qp rr.2.1 info.2.1 ((by decide +kernel : 2<12*X₀).trans r0)
        ((by decide : 2<9240).trans pl) (rc'.of_dvd (by decide)) (tc'.of_dvd (by decide)) f s).mpr ans,
      r,t,rp,tp,windows,rfl⟩
  have comparison := card_le_card sub
  rw [card_image_of_injOn inj,card_product] at comparison
  exact (show (2:ℕ)^1998=2^999*2^999 by decide +kernel) ▸
    (Nat.mul_lt_mul_of_lt_of_lt manyA manyB).trans_le comparison

/-- The 3528-wheel progression used to isolate a circle shell admits
every center answer at one common 2048-bit product width. -/
theorem isolated_class (analytic : ThetaInput 3528 8000000000) (f s : Bool) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Windows (2^1020) p q ∧
      p*q≡3289 [MOD 3528] ∧ Answers (p*q) f s := by
  apply all_answers analytic (by decide) (by decide +kernel) (by decide +kernel) _ f s
  decide +kernel

end PrimeFactors.FixedWidthSquareDecisionWheel
