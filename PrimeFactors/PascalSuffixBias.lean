import PrimeFactors.PascalPrefixPopulation

/-! Conditional suffix frequencies in two specified boxes of balanced
prime pairs. The residue-class bijection is finite arithmetic. Relative
frequencies for primes use the supplied endpoint estimates. -/

namespace PrimeFactors.PascalSuffixBias

open Finset WideResiduePrimeSupply PascalPrefixPopulation PascalResidueSuffix
open FactorSumPascalCoefficient
open scoped Classical
set_option exponentiation.threshold 16384

abbrev H : ℕ := 2^256
abbrev Word := Fin H

/-- All prime pairs in the two boxes with the prescribed product ending. -/
noncomputable def sample (r : ℕ) : Finset (ℕ×ℕ) :=
  ((Ioc P (P+W)) ×ˢ (Ioc (Q+8) (Q+8+W))).filter
    (fun z => z.1.Prime ∧ z.2.Prime ∧ z.1*z.2 ≡ r [MOD M])

noncomputable def word (z : ℕ×ℕ) : Word :=
  ⟨raw (z.1*z.2)%H,Nat.mod_lt _ (by decide)⟩

/-- Uniform sampling always refers to pairs in sample r. -/
noncomputable def fiber (r : ℕ) (c : Word) : Finset (ℕ×ℕ) :=
  (sample r).filter (fun z => word z=c)

theorem mem_sample {r p q : ℕ} : (p,q) ∈ sample r ↔
    P<p ∧ p≤P+W ∧ Q+8<q ∧ q≤Q+8+W ∧ p.Prime ∧ q.Prime ∧ p*q≡r [MOD M] := by
  simp only [sample,mem_filter,mem_product,mem_Ioc]
  tauto

attribute [local irreducible] sample raw inBand through

private theorem matching_half {p q r c u : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (op : Odd p) (oq : Odd q) (bal : q<2*p)
    (product : p*q≡r [MOD M]) (reading : raw (p*q)≡c [MOD H])
    (root : equation r c u≡0 [ZMOD (2:ℤ)^257]) : q≡2*u+1 [MOD M] := by
  have hn := product.of_dvd (by decide +kernel : H∣M)
  have nn : ((p*q:ℕ):ℤ)≡r [ZMOD (2:ℤ)^256] := by
    simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr hn
  have cr : (c:ℤ)≡raw (p*q) [ZMOD (2:ℤ)^256] := by
    simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr reading.symm
  have ns : equation (p*q) c u≡equation r c u [ZMOD (2:ℤ)^256] :=
    (((Int.ModEq.refl _).sub nn).sub (Int.ModEq.refl _))
  have solution := ns.trans (root.of_dvd (pow_dvd_pow (2:ℤ) (by decide : 256≤257)))
  have half := (characterizes hp hq lt op oq bal c u 256 cr).mp solution
  have h : q/2≡u [MOD H] := Int.natCast_modEq_iff.mp
    (by simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using half.symm)
  have twice : 2*(q/2)≡2*u [MOD M] := h.mul_left' 2
  have eq : 2*(q/2)+1=q := by obtain ⟨j,hj⟩:=oq; omega
  rw [←eq]; exact twice.add_right 1

/-- The arithmetic class-pair certificate uses no statement about primes
in intervals. Both coordinates are canonical representatives modulo M. -/
def Valid (r : ℕ) (c : Word) (z : ℕ×ℕ) : Prop :=
  z.1<M ∧ z.2<M ∧ z.1.Coprime M ∧ z.2.Coprime M ∧ z.1*z.2≡r [MOD M] ∧
  ∃ u : ℕ, z.2≡2*u+1 [MOD M] ∧ equation r c.val u≡0 [ZMOD (2:ℤ)^257]

theorem unique_classes (r : ℕ) (odd : Odd r) (c : Word) : ∃! z, Valid r c z := by
  obtain ⟨a,b,u,al,bl,au,bu,pair,bb,root⟩ := labels r c.val odd
  refine ⟨(a,b),⟨al,bl,au,bu,pair,u,bb,root⟩,?_⟩
  rintro ⟨v,w⟩ ⟨vl,wl,_,_,product,j,wj,rj⟩
  have sm : (2:ℤ)^256 ∣ (2:ℤ)^257 := pow_dvd_pow _ (by decide)
  have he := (difference r c.val j u 256).mp ((rj.of_dvd sm).trans (root.of_dvd sm).symm)
  have hj : j≡u [MOD H] := Int.natCast_modEq_iff.mp
    (by simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using he)
  have lift : 2*j≡2*u [MOD M] := hj.mul_left' 2
  have wmod := wj.trans ((lift.add_right 1).trans bb.symm)
  have vmod := Nat.ModEq.cancel_right_of_coprime bu.symm.gcd_eq_one
    (((Nat.ModEq.refl v).mul wmod).symm.trans (product.trans pair.symm))
  exact Prod.ext ((Nat.mod_eq_of_lt vl).symm.trans (Eq.trans vmod (Nat.mod_eq_of_lt al)))
    ((Nat.mod_eq_of_lt wl).symm.trans (Eq.trans wmod (Nat.mod_eq_of_lt bl)))

private noncomputable def classPair (r : ℕ) (odd : Odd r) (c : Word) : ℕ × ℕ :=
  (unique_classes r odd c).exists.choose

private theorem valid_pair (r : ℕ) (odd : Odd r) (c : Word) : Valid r c (classPair r odd c) :=
  (unique_classes r odd c).exists.choose_spec

/-- The suffix determines the odd residue of the larger prime. -/
noncomputable def rightEnding (r : ℕ) (odd : Odd r) (c : Word) : (ZMod M)ˣ :=
  ZMod.unitOfCoprime (classPair r odd c).2 (valid_pair r odd c).2.2.2.1

/-- Every odd residue occurs once. Thus uniform residue-class sampling is
exactly uniform on the coefficient words before any prime counts enter. -/
theorem permutation_of_endings (r : ℕ) (odd : Odd r) :
    Function.Bijective (rightEnding r odd) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,?_⟩
  · intro c d h
    obtain ⟨j,bj,cj⟩ := (valid_pair r odd c).2.2.2.2.2
    obtain ⟨k,bk,dk⟩ := (valid_pair r odd d).2.2.2.2.2
    have same := congrArg Units.val h
    simp only [rightEnding,ZMod.coe_unitOfCoprime] at same
    have bb := (ZMod.natCast_eq_natCast_iff ..).mp same
    have lift := (bj.symm.trans (bb.trans bk)).add_right_cancel' 1
    have half : j≡k [MOD H] := Nat.ModEq.mul_left_cancel' (by decide : 2≠0) lift
    have ij : (j:ℤ)≡k [ZMOD (2:ℤ)^256] := by
      simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr half
    have sm : (2:ℤ)^256∣(2:ℤ)^257 := pow_dvd_pow _ (by decide)
    have hc := ((difference r c.val k j 256).mpr ij.symm).trans (cj.of_dvd sm)
    have cd := (observation_difference r k c.val d.val 256).mp (hc.trans (dk.of_dvd sm).symm)
    have hcd : c.val≡d.val [MOD H] := Int.natCast_modEq_iff.mp
      (by simpa only [H,Nat.cast_pow,Nat.cast_ofNat] using cd)
    exact Fin.ext ((Nat.mod_eq_of_lt c.isLt).symm.trans (Eq.trans hcd (Nat.mod_eq_of_lt d.isLt)))
  · rw [Fintype.card_fin,ZMod.card_units_eq_totient]
    change 2^256=(2^(256+1)).totient
    rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp

/-- Conditioning on the product and coefficient endings selects one
rectangle of prime residue classes. The equality covers *all* such pairs. -/
theorem rectangle (r : ℕ) (odd : Odd r) (c : Word) :
    ∃ a b : ℕ, a<M ∧ b<M ∧ a.Coprime M ∧ b.Coprime M ∧ a*b≡r [MOD M] ∧
      fiber r c = (inBand M a P W) ×ˢ (inBand M b (Q+8) W) := by
  obtain ⟨a,b,u,al,bl,au,bu,pair,bb,root⟩ := labels r c.val odd
  refine ⟨a,b,al,bl,au,bu,pair,?_⟩
  ext ⟨p,q⟩
  simp only [fiber,mem_filter,mem_sample,mem_product,mem_band]
  have dis : P+W≤Q+8 := by decide +kernel
  have sz : Q+8+W≤2*P := by decide +kernel
  have small : 2<P := by decide +kernel
  constructor
  · rintro ⟨⟨pl,pu,ql,qu,pp,qp,pr⟩,w⟩
    have read : raw (p*q)≡c.val [MOD H] := (congrArg Fin.val w).trans (Nat.mod_eq_of_lt c.isLt).symm
    have qb := (matching_half pp qp (by omega) (pp.odd_of_ne_two (by omega))
      (qp.odd_of_ne_two (by omega)) (by omega) pr read root).trans bb.symm
    have pb := Nat.ModEq.cancel_right_of_coprime bu.symm.gcd_eq_one
      (((Nat.ModEq.refl p).mul qb).symm.trans (pr.trans pair.symm))
    exact ⟨⟨pp,Eq.trans pb (Nat.mod_eq_of_lt al),pl,pu⟩,qp,Eq.trans qb (Nat.mod_eq_of_lt bl),ql,qu⟩
  · rintro ⟨⟨pp,pa,pl,pu⟩,qp,qb,ql,qu⟩
    have pr : p≡a [MOD M] := pa.trans (Nat.mod_eq_of_lt al).symm
    have qr : q≡b [MOD M] := qb.trans (Nat.mod_eq_of_lt bl).symm
    have prod := (pr.mul qr).trans pair
    refine ⟨⟨pl,pu,ql,qu,pp,qp,prod⟩,Fin.ext ?_⟩
    exact Eq.trans (suffix pp qp (by omega) (pp.odd_of_ne_two (by omega)) (qp.odd_of_ne_two (by omega))
      (by omega) prod (qr.trans bb) root) (Nat.mod_eq_of_lt c.isLt)

private abbrev E : ℕ := 26400*2^512
private noncomputable def center (A : ℕ) : ℝ := increment A W/M.totient

open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply

private theorem same_main {a b d c μ e : ℝ} (low : |a-c|≤e) (high : |b-(c+μ)|≤e)
    (diff : d+a=b) : |d-μ| ≤ 2*e := by
  rw [abs_le] at low high ⊢
  constructor <;> linarith

private theorem class_error (hyp : Estimates) {A a : ℕ} (al : a<M) (unit : a.Coprime M)
    (side : A=P ∨ A=Q+8) : |((inBand M a A W).card:ℝ)-center A| ≤ E := by
  obtain ⟨c,lo,hi⟩ := hyp a al unit A (by rcases side with rfl|rfl <;> simp)
  have bot : 2^1023≤A := by rcases side with rfl|rfl <;> decide +kernel
  have top : A+W≤WideResiduePrimeSupply.B := by rcases side with rfl|rfl <;> decide +kernel
  have ord := Nat.le_add_right A W
  have e₁ := lo.trans (error_cap (by decide : 3≤M) (by decide +kernel) (by exact_mod_cast bot)
    (by exact_mod_cast ord.trans top))
  have e₂ := hi.trans (error_cap (by decide : 3≤M) (by decide +kernel) (by exact_mod_cast bot.trans ord)
    (by exact_mod_cast top))
  have cards : ((inBand M a A W).card:ℝ)+(through M a A).card=(through M a (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add M a A W
  rw [add_div] at e₂
  have close := same_main e₁ e₂ cards
  exact close.trans (by norm_num [E])

private theorem room {A : ℕ} (side : A=P ∨ A=Q+8) : 229*(E:ℝ)<center A := by
  have bot : 2^1023≤A := by rcases side with rfl|rfl <;> decide +kernel
  have top : A+W≤WideResiduePrimeSupply.B := by rcases side with rfl|rfl <;> decide +kernel
  have phi : M.totient=H := by
    change (2^(256+1)).totient=2^256
    rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp
  have lower := div_le_div_of_nonneg_right (increment_lower bot top) (Nat.cast_nonneg M.totient)
  apply lt_of_lt_of_le _ lower
  rw [phi]; norm_num [W,H,E]

/-- Class counts in either box differ by a factor at most 115/114. -/
theorem class_ratio (hyp : Estimates) {A a b : ℕ}
    (al : a<M) (au : a.Coprime M) (bl : b<M) (bu : b.Coprime M) (side : A=P ∨ A=Q+8) :
    114*(inBand M a A W).card ≤ 115*(inBand M b A W).card := by
  have hi := (abs_le.mp (class_error hyp al au side)).2
  have lo := (abs_le.mp (class_error hyp bl bu side)).1
  have res : 114*((inBand M a A W).card:ℝ) ≤ 115*((inBand M b A W).card:ℝ) := by
    linarith only [hi,lo,room side]
  exact_mod_cast res

theorem fiber_ratio (hyp : Estimates) (r : ℕ) (odd : Odd r) (c d : Word) :
    12996*(fiber r c).card ≤ 13225*(fiber r d).card := by
  obtain ⟨a,b,al,bl,au,bu,_,hc⟩ := rectangle r odd c
  obtain ⟨a',b',al',bl',au',bu',_,hd⟩ := rectangle r odd d
  rw [hc,hd,card_product,card_product]
  have he := Nat.mul_le_mul (class_ratio hyp al au al' au' (.inl rfl))
    (class_ratio hyp bl bu bl' bu' (.inr rfl))
  simpa only [mul_mul_mul_comm 114 _ 114 _,mul_mul_mul_comm 115 _ 115 _] using he

/-- Success event for an arbitrary list of guesses. -/
noncomputable def hits (r : ℕ) (S : Finset Word) := (sample r).filter (fun z => word z∈S)

private theorem count (r : ℕ) (S : Finset Word) :
    (hits r S).card = ∑ c ∈ S, (fiber r c).card :=
  (sum_card_fiberwise_eq_card_filter (sample r) S word).symm

private theorem all (r : ℕ) : hits r univ=sample r := by simp [hits]

private theorem weighted (hyp : Estimates) (r : ℕ) (odd : Odd r) (S T : Finset Word) :
    12996*(hits r S).card*T.card ≤ 13225*(hits r T).card*S.card := by
  have first (d : Word) : 12996*(hits r S).card ≤ S.card*(13225*(fiber r d).card) := by
    rw [count,mul_sum]
    exact (sum_le_sum (fun c _ => fiber_ratio hyp r odd c d)).trans_eq (by simp)
  have both := sum_le_sum (s:=T) (fun d _=>first d)
  rw [sum_const,nsmul_eq_mul,←mul_sum,←mul_sum,←count] at both
  simpa only [mul_comm,mul_left_comm,mul_assoc] using both

open private PrimeFactors.PascalPrefixPopulation.mass from PrimeFactors.PascalPrefixPopulation

theorem sample_positive (hyp : Estimates) (r : ℕ) (odd : Odd r) : 0<(sample r).card := by
  obtain ⟨a,b,al,bl,au,bu,_,eq⟩ := rectangle r odd (0:Word)
  have low := Nat.zero_lt_of_lt (PrimeFactors.PascalPrefixPopulation.mass hyp al au (.inl rfl))
  have high := Nat.zero_lt_of_lt (PrimeFactors.PascalPrefixPopulation.mass hyp bl bu (.inr rfl))
  have hh : 0<(fiber r 0).card := by rw [eq,card_product]; exact Nat.mul_pos low high
  exact hh.trans_le (Finset.card_le_card (filter_subset _ _))

/-- Cross-multiplied prediction bound. The list may be chosen separately
for every observed product ending. -/
theorem predictor (hyp : Estimates) (r : ℕ) (odd : Odd r) (S : Finset Word) :
    12996*(hits r S).card*H ≤ 13225*(sample r).card*S.card := by
  simpa only [all,card_univ,Fintype.card_fin] using weighted hyp r odd S univ

/-- Even the best single guess based on r and the two common leading words
succeeds with probability at most (115/114)^2 / 2^256. -/
theorem single_guess (hyp : Estimates) (r : ℕ) (odd : Odd r) (c : Word) :
    12996*(fiber r c).card*H ≤ 13225*(sample r).card := by
  simpa only [hits,fiber,mem_singleton,card_singleton,mul_one] using predictor hyp r odd {c}

/-- The probability of each individual word also has the matching
multiplicative lower bound. -/
theorem pointwise (hyp : Estimates) (r : ℕ) (odd : Odd r) (c : Word) :
    12996*(sample r).card ≤ 13225*(fiber r c).card*H ∧
    12996*(fiber r c).card*H ≤ 13225*(sample r).card := by
  refine ⟨?_,single_guess hyp r odd c⟩
  have e := weighted hyp r odd univ {c}
  rw [all] at e
  simpa only [hits,fiber,mem_singleton,card_singleton,mul_one,card_univ,Fintype.card_fin] using e

/-- Sharp form of the comparison using the mass on the complement. -/
theorem odds (hyp : Estimates) (r : ℕ) (odd : Odd r) (S : Finset Word) :
    12996*(hits r S).card*(H-S.card) ≤ 13225*((sample r).card-(hits r S).card)*S.card := by
  have h := weighted hyp r odd S Sᶜ
  have hc : (hits r Sᶜ).card+(hits r S).card=(sample r).card := by
    simpa [hits,add_comm] using filter_card_add_filter_neg_card_eq_card
      (s:=sample r) (fun z=>word z∈S)
  rw [Finset.card_compl,Fintype.card_fin] at h
  have cv : (hits r Sᶜ).card=(sample r).card-(hits r S).card := by omega
  rwa [cv] at h

private theorem one_sided {u t : ℝ} (tpos : 0≤t)
    (oddsRatio : 12996*u*(1-t)≤13225*(1-u)*t) : u-t≤1/229 := by
  by_contra! h
  have extra := mul_pos (show 0<u-(t+1/229) by linarith) (show 0<12996+229*t by linarith)
  nlinarith only [extra,oddsRatio,sq_nonneg (229*t-114)]

/-- Total-variation distance from the exactly uniform 256-bit distribution
is at most 1/229. This bounds the advantage for *every* event of suffixes. -/
theorem event_bias (hyp : Estimates) (r : ℕ) (odd : Odd r) (S : Finset Word) :
    |((hits r S).card:ℝ)/(sample r).card-(S.card:ℝ)/H| ≤ 1/229 := by
  let n : ℝ := (sample r).card
  let k : ℝ := S.card
  let h : ℝ := H
  let a : ℝ := (hits r S).card
  have np : 0<n := Nat.cast_pos.mpr (sample_positive hyp r odd)
  have sep : 0<h := Nat.cast_pos.mpr (show 0<H by decide)
  have kn : S.card ≤ H := by simpa only [Fintype.card_fin] using S.card_le_univ
  have an : (hits r S).card ≤ (sample r).card := card_le_card (filter_subset _ _)
  have right : 12996*a*(h-k) ≤ 13225*(n-a)*k := by
    have e := odds hyp r odd S
    simpa only [Nat.cast_mul,Nat.cast_sub kn,Nat.cast_sub an,
      Nat.cast_ofNat] using (show ((12996*(hits r S).card*(H-S.card):ℕ):ℝ) ≤
        ((13225*((sample r).card-(hits r S).card)*S.card:ℕ):ℝ) by exact_mod_cast e)
  have lowerNat := weighted hyp r odd Sᶜ S
  have comp : (hits r Sᶜ).card+(hits r S).card=(sample r).card := by
    simpa [hits,add_comm] using filter_card_add_filter_neg_card_eq_card
      (s:=sample r) (fun z=>word z∈S)
  rw [Finset.card_compl,Fintype.card_fin,show (hits r Sᶜ).card=(sample r).card-(hits r S).card by omega] at lowerNat
  have left : 12996*(n-a)*k ≤ 13225*a*(h-k) := by
    simpa only [Nat.cast_mul,Nat.cast_sub kn,Nat.cast_sub an,Nat.cast_ofNat]
      using (show ((12996*((sample r).card-(hits r S).card)*S.card:ℕ):ℝ)≤
        ((13225*(hits r S).card*(H-S.card):ℕ):ℝ) by exact_mod_cast lowerNat)
  have nh : 0<n*h := mul_pos np sep
  have U : (1-a/n)=(n-a)/n := by field_simp
  have T : (1-k/h)=(h-k)/h := by field_simp
  have up : 12996*(a/n)*(1-k/h) ≤13225*(1-a/n)*(k/h) := by
    rw [U,T]
    convert div_le_div_of_nonneg_right right nh.le using 1 <;> ring
  have dn : 12996*(1-a/n)*(1-(1-k/h))≤13225*(1-(1-a/n))*(1-k/h) := by
    rw [sub_sub_cancel,sub_sub_cancel,U,T]
    convert div_le_div_of_nonneg_right left nh.le using 1 <;> ring
  have kt : 0≤k/h := div_nonneg (Nat.cast_nonneg _) sep.le
  have kt' : 0≤1-k/h := by
    rw [T]; exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr kn)) sep.le
  rw [abs_le]
  exact ⟨by linarith only [one_sided kt' dn],one_sided kt up⟩

end PrimeFactors.PascalSuffixBias
