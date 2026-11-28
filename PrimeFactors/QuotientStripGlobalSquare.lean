import PrimeFactors.MixedUnityRectangle
import PrimeFactors.FactorSum
import PrimeFactors.QuotientStripSlopeRestart
import PrimeFactors.QuotientStripWideSlopeLabels
import PrimeFactors.QuotientStripLevelMod24
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Safe local tests for all square discriminants of a weighted line

A square at level z supplies a factor pair of kN, where k is the product
of the selected weights. The pair need not split those weights as originally
selected. Its ordinary sum, its common factor and both gcds with N can be
checked without assuming a particular assignment of weights to factors.
-/

namespace PrimeFactors.QuotientStripGlobalSquare

/-- The positive-multiple equation avoids natural subtraction below zero. -/
def Row (N k z d : ℕ) : Prop := z^2=d^2+4*k*N

/-- When both linear factors lie below N, each gives a proper factor of N.
No primality or coprimality assumption is needed on the weights. -/
theorem proper_gcds {N k z d : ℕ} (kp : 0<k) (upper : z+d<N) (row : Row N k z d) :
    1<(z-d).gcd N ∧ (z-d).gcd N<N ∧ (z-d).gcd N∣N ∧
    1<(z+d).gcd N ∧ (z+d).gcd N<N ∧ (z+d).gcd N∣N :=
  MixedUnityRectangle.row_split (k:=4*k) (by omega) upper row

/-- Both half-linear factors are integers, with the exact sum and product. -/
theorem halves {N k z d : ℕ} (row : Row N k z d) :
    let A := (z-d)/2
    let B := (z+d)/2
    A+B=z ∧ A*B=k*N ∧ B=A+d := by
  change z^2=d^2+4*k*N at row
  have le : d≤z := Nat.mul_self_le_mul_self_iff.mp (by simpa only [←pow_two] using (show d^2≤z^2 by omega))
  have parity : Even z ↔ Even d := calc
    Even z ↔ Even (z^2) := (Nat.even_pow' (by decide)).symm
    _ ↔ Even d := by rw [row]; simp [Nat.even_add,Nat.even_mul,Nat.even_pow,show Even (4:ℕ) from ⟨2,rfl⟩]
  obtain ⟨A,hA⟩ := (Nat.even_sub le).mpr parity
  have sum : z=A+(A+d) := by omega
  have prod : A*(A+d)=k*N := by rw [sum] at row; nlinarith only [row]
  dsimp only
  rw [show (z-d)/2=A by omega,show (z+d)/2=A+d by omega]
  exact ⟨sum.symm,prod,rfl⟩

theorem positive_pair {N k z d : ℕ} (np : 0<N) (kp : 0<k) (row : Row N k z d) :
    ∃ A B : ℕ, 0<A ∧ 0<B ∧ A+B=z ∧ A*B=k*N := by
  obtain ⟨sum,prod,_⟩ := halves row
  have pos := prod ▸ Nat.mul_pos kp np
  exact ⟨_,_,Nat.pos_of_mul_pos_right pos,Nat.pos_of_mul_pos_left pos,sum,prod⟩

/-- The ordinary sum gate for the product kN passes every integral square. -/
theorem ordinary_local (m : ℕ) {N k z d : ℕ} (row : Row N k z d) :
    AdmissibleSum ((k*N:ℕ):ZMod m) (z:ZMod m) := by
  obtain ⟨sum,prod,_⟩ := halves row
  exact sum ▸ admissibleSum_of_factor_pair m prod

/-- For every positive modulus, including even composite ones, the ordinary
sum test equals the discriminant-square test at four times the modulus.
The same equivalence at modulus zero expresses equality over the integers. -/
theorem ordinary_iff_four (m : ℕ) (n z : ℤ) :
    AdmissibleSum (n:ZMod m) (z:ZMod m) ↔ ∃ d : ℤ, d^2 ≡ z^2-4*n [ZMOD 4*(m:ℤ)] := by
  have lift : AdmissibleSum (n:ZMod m) (z:ZMod m) ↔ ∃ x : ℤ, x*(z-x) ≡ n [ZMOD m] := by
    constructor
    · rintro ⟨a,b,ab,sum⟩
      obtain ⟨x,hx⟩ := ZMod.intCast_surjective a
      refine ⟨x,(ZMod.intCast_eq_intCast_iff _ _ m).mp ?_⟩
      push_cast
      rw [hx,←sum,add_sub_cancel_left,ab]
    · rintro ⟨x,cls⟩
      refine ⟨x,(z:ZMod m)-x,?_,by abel⟩
      have eqn := (ZMod.intCast_eq_intCast_iff _ _ m).mpr cls
      push_cast at eqn
      exact eqn
  rw [lift]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hx
    exact ⟨2*x-z,Int.modEq_iff_dvd.mpr ⟨-t,by nlinarith only [ht]⟩⟩
  · rintro ⟨d,hd⟩
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hd
    have sqMod (a : ℤ) : a^2%2=a%2 := by
      rw [pow_two,Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one a with h|h <;> rw [h] <;> decide
    have four : z^2=d^2+4*(n+m*t) := by nlinarith only [ht]
    have par : z%2=d%2 := by rw [←sqMod z,←sqMod d]; omega
    let x := (z-d)/2
    have coord : z=2*x+d := by dsimp only [x]; omega
    refine ⟨x,Int.modEq_iff_dvd.mpr ⟨-t,?_⟩⟩
    rw [coord] at ht ⊢
    nlinarith only [ht]

private theorem scaled_gcd (g x y : ℕ) (primitive : x.Coprime y) :
    ((g*x+g*y)^2).gcd ((g*x)*(g*y))=g^2 := by
  have cop : ((x+y)^2).Coprime (x*y) :=
    ((Nat.coprime_self_add_left.mpr primitive.symm).mul_right (Nat.coprime_add_self_left.mpr primitive)).pow_left 2
  rw [← Nat.mul_add, mul_pow, show (g*x)*(g*y)=g^2*(x*y) by ring,
    Nat.gcd_mul_left,cop.gcd_eq_one,Nat.mul_one]

/-- The gcd of the squared sum and the full product is exactly the square
of the gcd of the two factors. The identity includes zero inputs. -/
theorem sum_square_gcd (A B : ℕ) : ((A+B)^2).gcd (A*B)=(A.gcd B)^2 := by
  let g := A.gcd B
  by_cases zero : A.gcd B=0
  · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp zero
    decide
  · have pos : 0<g := Nat.pos_of_ne_zero zero
    have cop := Nat.coprime_div_gcd_div_gcd pos
    have result := scaled_gcd g (A/g) (B/g) cop
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left A B), Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)] at result

theorem full_content {N k z d : ℕ} (row : Row N k z d) :
    (z^2).gcd (k*N) = (((z-d)/2).gcd ((z+d)/2))^2 := by
  obtain ⟨sum,prod,_⟩ := halves row
  have h := sum_square_gcd ((z-d)/2) ((z+d)/2)
  rwa [sum,prod] at h

/-- If the weight product and N are coprime, the part of the common square
supported on k is still a square. Thus a nonsquare weight gcd rejects a row. -/
theorem weight_content {N k z d : ℕ} (cop : k.Coprime N) (row : Row N k z d) :
    ∃ c : ℕ, (z^2).gcd k=c^2 := by
  have full := full_content row
  rw [cop.gcd_mul] at full
  have split := cop.gcd_both (z^2) (z^2)
  apply exists_eq_pow_of_mul_eq_pow _ full
  change IsUnit (Nat.gcd _ _)
  rw [split.gcd_eq_one]
  exact isUnit_one

/-- Dividing a known square factor out of both the squared label and the
weight product preserves exactly the roots, including a zero gap. -/
theorem scaled_row_iff {N c k z d : ℕ} (cp : 0<c) :
    Row N (c^2*k) (c*z) d ↔ ∃ e : ℕ, d=c*e ∧ Row N k z e := by
  constructor
  · intro row
    change (c*z)^2=d^2+4*(c^2*k)*N at row
    have all : c^2∣d^2+4*(c^2*k)*N := row ▸ (by rw [mul_pow]; exact dvd_mul_right ..)
    have term : c^2∣4*(c^2*k)*N := ⟨4*k*N,by ring⟩
    obtain ⟨e,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ((Nat.dvd_add_iff_left term).mpr all)
    refine ⟨e,rfl,Nat.eq_of_mul_eq_mul_left (pow_pos cp 2) ?_⟩
    change c^2*z^2=c^2*(e^2+4*k*N)
    nlinarith only [row]
  · rintro ⟨e,rfl,row⟩
    change z^2=e^2+4*k*N at row
    change (c*z)^2=(c*e)^2+4*(c^2*k)*N
    rw [mul_pow,mul_pow,row]; ring

/-- A computable square-content candidate. For a row with coprime k,N its
square equals the entire weight gcd. -/
def content (z k : ℕ) : ℕ := ((z^2).gcd k).sqrt

theorem content_square {N k z d : ℕ} (cop : k.Coprime N) (row : Row N k z d) :
    (z^2).gcd k=(content z k)^2 := by
  obtain ⟨c,h⟩ := weight_content cop row
  simp only [content,h,Nat.sqrt_eq']

/-- The equivalence uses only quantities available before testing a gap.
When c² is the gcd, the reduced squared label and reduced k are coprime. -/
theorem normalize {N k z c : ℕ} (cp : 0<c) (square : (z^2).gcd k=c^2) :
    c∣z ∧ c^2∣k ∧ ((z/c)^2).Coprime (k/c^2) ∧
    ∀ d, Row N k z d ↔ ∃ e : ℕ, d=c*e ∧ Row N (k/c^2) (z/c) e := by
  have cz : c∣z := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp (square ▸ Nat.gcd_dvd_left ..)
  have ck : c^2∣k := square ▸ Nat.gcd_dvd_right ..
  have Z : c*(z/c)=z := Nat.mul_div_cancel' cz
  have K : c^2*(k/c^2)=k := Nat.mul_div_cancel' ck
  have G : ((z/c)^2).Coprime (k/c^2) := by
    have h := Nat.gcd_mul_left (c^2) ((z/c)^2) (k/c^2)
    rw [←mul_pow,Z,K,square] at h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos cp 2) (by simpa only [Nat.mul_one] using h.symm)
  refine ⟨cz,ck,G,fun d => ?_⟩
  convert (scaled_row_iff (N:=N) (k:=k/c^2) (z:=z/c) (d:=d) cp) using 1
  rw [K,Z]

/-- Every normalized row passes the ordinary sum gate at every modulus. -/
theorem normalized_local (m : ℕ) {N k z d : ℕ} (kp : 0<k) (cop : k.Coprime N) (row : Row N k z d) :
    let c := content z k
    c∣d ∧ Row N (k/c^2) (z/c) (d/c) ∧ AdmissibleSum (((k/c^2)*N:ℕ):ZMod m) ((z/c:ℕ):ZMod m) := by
  have sq := content_square cop row
  have gp := Nat.gcd_pos_of_pos_right (z^2) kp
  have cp : 0<content z k := by rw [sq] at gp; exact Nat.pos_of_ne_zero (by intro zero; simp [zero] at gp)
  obtain ⟨e,de,valid⟩ := (((normalize (N:=N) cp sq).2.2.2 d).mp row)
  dsimp only
  rw [de,Nat.mul_div_cancel_left _ cp]
  exact ⟨dvd_mul_right ..,valid,ordinary_local m valid⟩

/-- Taking the gcd against the whole product kN gives an unconditional version
of the normalization used by the full-product content filter. -/
theorem full_normalized_local (m : ℕ) {N k z d : ℕ} (kp : 0<k) (np : 0<N) (row : Row N k z d) :
    let c := content z (k*N)
    (z^2).gcd (k*N)=c^2 ∧ c∣d ∧ Row 1 ((k*N)/c^2) (z/c) (d/c) ∧
      AdmissibleSum (((k*N)/c^2:ℕ):ZMod m) ((z/c:ℕ):ZMod m) := by
  have one : Row 1 (k*N) z d := by
    change z^2=d^2+4*(k*N)*1
    change z^2=d^2+4*k*N at row
    simpa only [Nat.mul_one,Nat.mul_assoc] using row
  have square := content_square (Nat.coprime_one_right _) one
  have reduced := normalized_local m (Nat.mul_pos kp np) (Nat.coprime_one_right _) one
  exact ⟨square,reduced.1,reduced.2.1,by simpa only [Nat.mul_one] using reduced.2.2⟩

set_option maxRecDepth 8192 in
/-- The selected weights 150 and 91 reject this label modulo five, while
an alternative allocation 130 and 105 gives an integer square and a split. -/
theorem control_46 :
    let N := 45249671261437
    let z := 1571824435
    let d := 59905
    let k := 150*91
    Row N k z d ∧ z+d<N ∧ k=130*105 ∧ (z-d)/2=105*7484593 ∧ (z+d)/2=130*6045709 ∧
    Nat.gcd 105 130=5 ∧ content z k=5 ∧
    (¬ ∃ x y : ZMod 5, x*y=N ∧ 150*x+91*y=z) ∧
    Row N (k/25) (z/5) (d/5) ∧ (z/5-d/5).gcd N=7484593 ∧ (z/5+d/5).gcd N=6045709 ∧
    6045709*7484593=N ∧ Nat.Prime 6045709 ∧ Nat.Prime 7484593 := by
  have p : Nat.Prime 6045709 := by norm_num1
  have q : Nat.Prime 7484593 := by norm_num1
  dsimp only [Row,content]
  repeat' apply And.intro
  all_goals first | assumption | decide +kernel

/-- Another row of the same product, encountered earlier by the bounded scan.
Modulo 24 the selected weights reject it. Its ordinary pair of residues passes
and its two linear gcds recover both certified primes. -/
theorem control_46_earlier :
    let N := 45249671261437
    let z := 1886189322
    let d := 71886
    let k := 189*104
    Row N k z d ∧ z+d<N ∧ k=126*156 ∧ (z-d)/2=126*7484593 ∧ (z+d)/2=156*6045709 ∧
    Nat.gcd 126 156=6 ∧ content z k=6 ∧
    (¬ ∃ x y : ZMod 24, x*y=N ∧ 189*x+104*y=z) ∧
    AdmissibleSum ((k*N:ℕ):ZMod 24) (z:ZMod 24) ∧
    (z-d).gcd N=7484593 ∧ (z+d).gcd N=6045709 ∧
    Row N (k/36) (z/6) (d/6) ∧ (z/6-d/6).gcd N=7484593 ∧ (z/6+d/6).gcd N=6045709 := by
  have row : Row 45249671261437 (189*104) 1886189322 71886 := by unfold Row; decide +kernel
  have pass := ordinary_local 24 row
  have fail : ¬ ∃ x y : ZMod 24, x*y=(45249671261437:ℕ) ∧ 189*x+104*y=(1886189322:ℕ) := by
    rw [QuotientStripLevelMod24.exact_labels _ _ _ _ (by decide +kernel)]
    decide +kernel
  dsimp only [Row,content]
  repeat' apply And.intro
  all_goals first | assumption | decide +kernel

open QuotientStripScheduleCost QuotientStripSlopeRestart QuotientStripWideSlopeGeometry.Rounded

private theorem sixth_at {n r : ℕ} (pos : 0<r) (lo : (2*(r-1)+1)^6<64*n)
    (hi : 64*n≤(2*r+1)^6) : roundedSixth n=r := by
  unfold roundedSixth
  apply (Nat.find_eq_iff _).mpr
  refine ⟨⟨pos,hi⟩,?_⟩
  intro k h lower
  exact (not_le_of_gt lo) (lower.2.trans (Nat.pow_le_pow_left (by omega) 6))

private theorem origin_at {n a : ℕ} (lo : a^2≤(n-1)/2) (hi : (n-1)/2<(a+1)^2) :
    first n=a+1 := by
  apply congrArg (·+1)
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hi)) (Nat.le_sqrt'.mpr lo)

private theorem control_shape (n : ℕ) (root : roundedSixth n=189) (start : first n=4756558) :
    width n=378 ∧ startAt n (first n) 617=4989784 ∧ stopAt n (first n) 617=4990161 ∧
    startAt n (first n) 1277=5239264 ∧ stopAt n (first n) 1277=5239641 := by
  simp only [startAt,stopAt,width,root,start]
  decide +kernel

/-- The indicated zero-based ordinary blocks have the supplied coordinates.
At these coordinates each checked label is the upper endpoint of its exact
rounded integer chord interval. -/
theorem control_46_blocks :
    let N := 45249671261437
    (width N=378 ∧ startAt N (first N) 617=4989784 ∧ stopAt N (first N) 617=4990161 ∧
      startAt N (first N) 1277=5239264 ∧ stopAt N (first N) 1277=5239641) ∧
    labelLow N 4989784 4990161 189 104=1886189320 ∧ labelHigh N 4989784 4990161 189 104=1886189322 ∧
    labelLow N 5239264 5239641 150 91=1571824434 ∧ labelHigh N 5239264 5239641 150 91=1571824435 := by
  refine ⟨control_shape _ (sixth_at (by decide) (by decide +kernel) (by decide +kernel))
    (origin_at (a:=4756557) (by decide +kernel) (by decide +kernel)),?_⟩
  decide +kernel

/-- The squares on blocks 617 and 1277 reduce to the same primitive Lehman
row. Its label is the first integer above the square root of 4·546·N. -/
theorem control_46_common_row :
    let N := 45249671261437
    let k := 546
    let z := 314364887
    let d := 11981
    (189*104/6^2,1886189322/6,71886/6)=(k,z,d) ∧
    (150*91/5^2,1571824435/5,59905/5)=(k,z,d) ∧
    Row N k z d ∧ (z^2).Coprime (k*N) ∧ (z-1)^2<4*k*N ∧ 4*k*N<z^2 := by
  dsimp only [Row,Nat.Coprime]
  repeat' apply And.intro
  all_goals decide +kernel

end PrimeFactors.QuotientStripGlobalSquare
