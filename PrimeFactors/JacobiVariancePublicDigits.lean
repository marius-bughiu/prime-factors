import PrimeFactors.JacobiVarianceFactorPrecision
import PrimeFactors.FixedRatioBandPopulationShare
import PrimeFactors.PrimeGridWindowPopulation

/-! # Public and varying digits of the full-period signed-prefix variance

A public upper bound on the larger factor predicts a quantized variance near
the upper product boundary. Two explicit boxes give opposite outcomes of the
first refined cut at the same leading 37 product bits. Their cardinalities
use the published unconditional theta endpoint estimates as an explicit input. -/

namespace PrimeFactors.JacobiVariancePublicDigits
open Finset JacobiVarianceFactorPrecision FixedRatioBandUnconditionalIntervals
open FixedRatioBandPopulationShare (RangeTable)
open private PrimeFactors.PrimeGridWindowPopulation.pair_injective PrimeFactors.PrimeGridWindowPopulation.product from PrimeFactors.PrimeGridWindowPopulation
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- This arithmetic condition on the product and a public factor cap is
sufficient to read all the leading fractional cuts at the indicated scale. -/
theorem corner {p q B K : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (cap : q≤B) (positive : 0<K)
    (test : 2*K*(B^2-p*q)^2≤B^2*(p*q)) :
    ⌊24*(K:ℝ)*reading (p*q)⌋=(K:ℤ)*(2*((p*q:ℕ):ℤ)-4)-1 := by
  let N : ℝ := (p:ℝ)*q
  have P : (0:ℝ)<p := by exact_mod_cast hp.out.pos
  have Q : (0:ℝ)<q := by exact_mod_cast hq.out.pos
  have C : (q:ℝ)≤B := by exact_mod_cast cap
  have O : (p:ℝ)≤q := by exact_mod_cast ord.le
  have k : (0:ℝ)<K := by exact_mod_cast positive
  have cp : (0:ℝ)<B := Q.trans_le C
  have Np : 0<N := mul_pos P Q
  have room : p*q≤B^2 := by rw [sq]; exact Nat.mul_le_mul (ord.le.trans cap) cap
  have given : 2*(K:ℝ)*((B:ℝ)^2-N)^2≤(B:ℝ)^2*N := by
    have h : ((2*K*(B^2-p*q)^2:ℕ):ℝ)≤((B^2*(p*q):ℕ):ℝ) := by exact_mod_cast test
    push_cast [Nat.cast_sub room] at h
    exact h
  have gap : ((q:ℝ)-p)*B≤(B:ℝ)^2-N := by
    dsimp [N]
    nlinarith only [mul_nonneg (sub_nonneg.mpr C) (add_nonneg cp.le P.le)]
  have gc := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr O) cp.le) gap 2
  have weight := mul_le_mul_of_nonneg_left gc (by positivity : 0≤2*(K:ℝ))
  have small : 2*(K:ℝ)*((q:ℝ)-p)^2≤N := by
    apply (mul_le_mul_right (sq_pos_of_pos cp)).mp
    nlinarith only [weight.trans given]
  have sep : (p:ℝ)+2≤q := by
    exact_mod_cast (show p+2≤q by have := Nat.odd_iff.mp op; have := Nat.odd_iff.mp oq; omega)
  have size : 1<((q:ℝ)-p)^2 := by nlinarith only [sep,sq_nonneg ((q:ℝ)-p-1)]
  have z:=residual ord.ne (by rintro rfl; exact (by decide : ¬Odd 2) op)
    (by rintro rfl; exact (by decide : ¬Odd 2) oq)
  change 2*N-4-24*reading (p*q)=2*(((q:ℝ)-p)^2-1)/N at z
  have both : 0<(K:ℝ)*(2*N-4-24*reading (p*q)) ∧ (K:ℝ)*(2*N-4-24*reading (p*q))≤1 := by
    rw [z,mul_div_assoc',div_le_one Np]
    exact ⟨div_pos (mul_pos k (mul_pos (by norm_num) (sub_pos.mpr size))) Np,by nlinarith only [small,k]⟩
  apply Int.floor_eq_iff.mpr
  push_cast
  dsimp only [N] at both
  constructor <;> nlinarith only [both.1,both.2]

/-- If the product is within 1/T of the top of the public square, all
quantization scales up to T²/4 have the same predicted final bin. -/
theorem leading {p q B K T : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (cap : q≤B) (positive : 0<K)
    (wide : B^2≤2*(p*q)) (near : T*(B^2-p*q)≤B^2) (scale : 4*K≤T^2) :
    ⌊24*(K:ℝ)*reading (p*q)⌋=(K:ℤ)*(2*((p*q:ℕ):ℤ)-4)-1 := by
  apply corner ord op oq cap positive
  have sqr:=Nat.pow_le_pow_left near 2
  have l:=Nat.mul_le_mul_right ((B^2-p*q)^2) scale
  have r:=Nat.mul_le_mul_left (B^2) wide
  rw [mul_pow] at sqr
  calc
    2*K*(B^2-p*q)^2 ≤ B^2*(p*q) := by
      have h : 2*(2*K*(B^2-p*q)^2)≤2*(B^2*(p*q)) := by
        calc
          _ = 4*K*(B^2-p*q)^2 := by ring
          _ ≤ (B^2)^2 := l.trans sqr
          _ = B^2*B^2 := sq _
          _ ≤ B^2*(2*(p*q)) := r
          _ = _ := by ring
      omega

/-- Thirty-two leading one bits in a full-width product give the first
sixty-two fractional binary digits of 24V from the product alone. -/
theorem thirty_two {p q : ℕ} [Fact p.Prime] [Fact q.Prime] [NeZero (p*q)]
    (ord : p<q) (op : Odd p) (oq : Odd q) (cap : q≤2^1024)
    (top : (2^32-1)*2^2016≤p*q) :
    ⌊24*(2:ℝ)^62*reading (p*q)⌋=(2:ℤ)^62*(2*((p*q:ℕ):ℤ)-4)-1 := by
  exact_mod_cast leading (B:=2^1024) (K:=2^62) (T:=2^32) ord op oq cap
    (by decide +kernel) (by omega) (by omega) (by decide +kernel)

private abbrev tick : ℕ := 2^1019
private abbrev width : ℕ := 5*2^984
private abbrev A (a : ℕ) := a*tick
private noncomputable def band (a : ℕ) := segment (A a:ℕ) (A a+width:ℕ)

private theorem band_supply (table : RangeTable) {a : ℕ} (lo : 18≤a) (hi : a≤30) :
    2^974<(band a).card := by
  have L : (2:ℝ)^1023≤((A a:ℕ):ℝ) := by
    exact_mod_cast (by decide +kernel : 2^1023≤18*tick).trans (Nat.mul_le_mul_right tick lo)
  have H : ((A a+width:ℕ):ℝ)≤(2:ℝ)^1024 := by
    exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right tick hi) width).trans
      (by decide +kernel : 30*tick+width≤2^1024)
  have order : ((A a:ℕ):ℝ)≤((A a+width:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right (A a) width
  have estimate:=interval_count_of_bounds ((by positivity : (0:ℝ)<2^1023).trans_le L) order (by exact_mod_cast H)
    (table _ L (order.trans H)) (table _ (L.trans order) H)
  have upper : (A a:ℝ)≤30*(2:ℝ)^1019 := by exact_mod_cast Nat.mul_le_mul_right tick hi
  change _ < ((band a).card:ℝ)*710 at estimate
  rw [Nat.cast_add] at estimate
  have numerical : (2:ℝ)^974*710 < (1-2/10^12)*width-(4/10^12)*(30*2^1019) := by norm_num [width]
  exact_mod_cast (show (2:ℝ)^974<(band a).card by linarith only [estimate,numerical,upper])

private def leftIndex (fine : Bool) : ℕ := if fine then 20 else 18
private def rightIndex (fine : Bool) : ℕ := if fine then 27 else 30
private noncomputable def pairs (fine : Bool) := band (leftIndex fine) ×ˢ band (rightIndex fine)
noncomputable def products (fine : Bool) := (pairs fine).image PrimeFactors.PrimeGridWindowPopulation.product

private theorem data {fine : Bool} {v : ℕ×ℕ} (mem : v∈pairs fine) :
    v.1.Prime ∧ v.2.Prime ∧ A (leftIndex fine)<v.1 ∧ v.1≤A (leftIndex fine)+width ∧
    A (rightIndex fine)<v.2 ∧ v.2≤A (rightIndex fine)+width := by
  obtain ⟨pm,qm⟩:=mem_product.mp mem
  obtain ⟨pp,_,pl,ph⟩:=mem_segment.mp pm
  obtain ⟨qp,_,ql,qh⟩:=mem_segment.mp qm
  exact ⟨pp,qp,by exact_mod_cast pl,by exact_mod_cast ph,by exact_mod_cast ql,by exact_mod_cast qh⟩

private theorem layout (fine : Bool) :
    let a:=A (leftIndex fine); let b:=A (rightIndex fine)
    2^1023≤a ∧ a+width<b ∧ b+width<2^1024 ∧ b+width<2*a ∧
    135*2^29*2^2011≤a*b ∧ (a+width)*(b+width)<(135*2^29+1)*2^2011 ∧
    (if fine then 4*(b+width-a)^2≤a*b else (a+width)*(b+width)+4<4*(b-(a+width))^2) := by
  cases fine <;> decide +kernel

/-- Both possible floor values occur on populations of genuine products in
one 37-bit leading bin. Their counts use the explicit theta estimates. -/
theorem population (table : RangeTable) (fine : Bool) : 2^1948<(products fine).card := by
  have a:=band_supply table (a:=leftIndex fine) (by cases fine <;> decide) (by cases fine <;> decide)
  have b:=band_supply table (a:=rightIndex fine) (by cases fine <;> decide) (by cases fine <;> decide)
  have same:=PrimeFactors.PrimeGridWindowPopulation.pair_injective (pairs fine) (by
    intro v h
    obtain ⟨pp,qp,_,ph,ql,_⟩:=data h
    exact ⟨pp,qp,ph.trans_lt ((layout fine).2.1.trans ql)⟩)
  rw [products,same,pairs,card_product,show (2:ℕ)^1948=2^974*2^974 by decide +kernel]
  exact (Nat.mul_lt_mul_of_pos_right a (by positivity)).trans_le (Nat.mul_le_mul_left _ b.le)

theorem product_spec {fine : Bool} {n : ℕ} [NeZero n] (h : n∈products fine) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2^1023≤p ∧ p<q ∧ q<2^1024 ∧ n=p*q ∧
      n/2^2011=135*2^29 ∧ ⌊48*reading n⌋=4*(n:ℤ)-(if fine then 9 else 10) := by
  obtain ⟨v,hv,rfl⟩:=mem_image.mp h
  obtain ⟨pp,qp,pl,ph,ql,qh⟩:=data hv
  obtain ⟨base,sep,top,bal,start,last,gate⟩:=layout fine
  letI : Fact v.1.Prime:=⟨pp⟩
  letI : Fact v.2.Prime:=⟨qp⟩
  letI : NeZero (v.1*v.2):=⟨Nat.mul_ne_zero pp.ne_zero qp.ne_zero⟩
  have ord:=ph.trans_lt (sep.trans ql)
  have hi:=qh.trans_lt top
  have odd (x : ℕ) (pr : x.Prime) (big : 2^1023≤x) := pr.odd_of_ne_two
    (ne_of_gt ((by decide +kernel : 2<2^1023).trans_le big))
  have bin : v.1*v.2/2^2011=135*2^29 :=
    Nat.div_eq_of_lt_le (start.trans (Nat.mul_le_mul pl.le ql.le))
      ((Nat.mul_le_mul ph qh).trans_lt last)
  refine ⟨v.1,v.2,pp,qp,base.trans pl.le,ord,hi,rfl,bin,?_⟩
  change ⌊48*reading (v.1*v.2)⌋=4*((v.1*v.2:ℕ):ℤ)-_
  rw [next_cut ord (odd _ pp (base.trans pl.le)) (odd _ qp ((base.trans pl.le).trans ord.le))
    (qh.trans_lt (bal.trans_le (Nat.mul_le_mul_left 2 pl.le)))]
  cases fine
  · have gs : A (rightIndex false)-(A (leftIndex false)+width)≤v.2-v.1 := by omega
    have order:=Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left gs 2)
    have ng : v.1*v.2+4<4*(v.2-v.1)^2 :=
      (Nat.add_le_add_right (Nat.mul_le_mul ph qh) 4).trans_lt (gate.trans_le order)
    have bound : (v.1:ℤ)*v.2+4<4*((v.2:ℤ)-v.1)^2 := by
      rw [←Nat.cast_sub ord.le]
      exact_mod_cast ng
    rw [if_neg (by linarith only [bound])]
    rfl
  · have gs : v.2-v.1≤A (rightIndex true)+width-A (leftIndex true) := by omega
    have order:=Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left gs 2)
    have ok : 4*(v.2-v.1)^2≤v.1*v.2 := order.trans (gate.trans (Nat.mul_le_mul pl.le ql.le))
    have bound : 4*((v.2:ℤ)-v.1)^2≤(v.1:ℤ)*v.2 := by rw [←Nat.cast_sub ord.le]; exact_mod_cast ok
    rw [if_pos (by linarith only [bound])]
    rfl

/-- Two selected twenty-bit products differing by two share their high
sixteen bits and fall on opposite sides of the first fractional cut. -/
theorem controls :
    555911=631*881 ∧ 555913=569*977 ∧ (555911:ℕ)/16=555913/16 ∧
    ⌊48*reading 555911⌋=4*(555911:ℤ)-9 ∧ ⌊48*reading 555913⌋=4*(555913:ℤ)-10 := by
  letI : Fact (Nat.Prime 631):=⟨by decide⟩
  letI : Fact (Nat.Prime 881):=⟨by decide⟩
  letI : Fact (Nat.Prime 569):=⟨by decide⟩
  letI : Fact (Nat.Prime 977):=⟨by decide⟩
  have a:=next_cut (p:=631) (q:=881) (by decide) (by decide) (by decide) (by decide)
  have b:=next_cut (p:=569) (q:=977) (by decide) (by decide) (by decide) (by decide)
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · exact a.trans (by decide)
  · exact b.trans (by decide)

end PrimeFactors.JacobiVariancePublicDigits
