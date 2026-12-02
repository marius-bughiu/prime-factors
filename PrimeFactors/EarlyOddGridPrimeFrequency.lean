import PrimeFactors.EarlyOddGridPopulation
import PrimeFactors.CenteredGridPrimeBands

/-! # The short initial grid on actual 2048-bit products

The arithmetic column bound is unconditional. The transfer to these two prime
bands assumes the explicit endpoint estimates of Ernvall-Hytönen and Palojärvi,
Corollary 2, at modulus 65537. -/

namespace PrimeFactors.EarlyOddGridPrimeFrequency
open Finset WideResiduePrimeSupply
open LastGridPrimeFrequency (start W)
open EarlyOddGridPopulation (Word)
open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply
open private PrimeFactors.UnconditionalPrimePairSumFrequency.difference from PrimeFactors.UnconditionalPrimePairSumFrequency
set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

abbrev M : ℕ := 65537
abbrev U := (ZMod M)ˣ

noncomputable def band (side : Bool) (x : U) := inBand M x.val.val (start side) W
def Endpoints (side : Bool) (v : ℝ) := ∀x : U, BandEndpoints M x.val.val (start side) W v

private theorem limits (side : Bool) : 2^1023≤start side ∧ start side+W≤B :=
  by cases side <;> decide +kernel

/-- All reduced residues are in the domain of the two published estimates. -/
theorem source_domain (side : Bool) (x : U) :
    x.val.val.Coprime M ∧ 3≤M ∧ M≤start side ∧ M≤start side+W := by
  refine ⟨ZMod.val_coe_unit_coprime x,by decide,?_,?_⟩ <;> cases side <;> decide +kernel

private noncomputable def center (side : Bool) := increment (start side) W/M.totient
private noncomputable abbrev err : ℝ := 26400*(2:ℝ)^512
private abbrev F : ℕ := 2^460

private theorem centered {side : Bool} {v : ℝ} (input : Endpoints side v) (x : U) :
    |((band side x).card:ℝ)-center side|≤err := by
  let A:=start side
  have cap : M≤B := (source_domain side x).2.2.2.trans (limits side).2
  have z:=input x
  have lo:=z.1.trans (error_cap (by decide : 3≤M) cap (by exact_mod_cast (limits side).1)
    (by exact_mod_cast (Nat.le_add_right (start side) W).trans (limits side).2))
  have hi:=z.2.trans (error_cap (by decide : 3≤M) cap
    (by exact_mod_cast (limits side).1.trans (Nat.le_add_right (start side) W)) (by exact_mod_cast (limits side).2))
  have counts : ((band side x).card:ℝ)+(through M x.val.val A).card=(through M x.val.val (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add M x.val.val A W
  rw [add_div] at hi
  exact (PrimeFactors.UnconditionalPrimePairSumFrequency.difference lo hi counts).trans (by norm_num [err])

private theorem margin (side : Bool) : (F:ℝ)*err<center side := by
  have h := div_le_div_of_nonneg_right (increment_lower (limits side).1 (limits side).2)
    (show (0:ℝ)≤M.totient by positivity)
  have size : M.totient=65536 := Nat.totient_prime (by norm_num : Nat.Prime M)
  apply lt_of_lt_of_le _ h
  rw [size]
  norm_num [F,err,W,LastGridPrimeFrequency.X]
private theorem compare {side : Bool} {v : ℝ} (input : Endpoints side v) (x y : U) :
    (F-1)*(band side x).card≤(F+1)*(band side y).card := by
  have hi:=(abs_le.mp (centered input x)).2
  have lo:=(abs_le.mp (centered input y)).1
  have room:=margin side
  have high : ((F:ℝ)-1)*((band side x).card:ℝ)≤((F:ℝ)-1)*(center side+err) :=
    mul_le_mul_of_nonneg_left (by linarith only [hi]) (by norm_num [F])
  have low : ((F:ℝ)+1)*(center side-err)≤((F:ℝ)+1)*((band side y).card:ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [lo]) (by positivity)
  have both : ((F:ℝ)-1)*((band side x).card:ℝ)≤((F:ℝ)+1)*((band side y).card:ℝ) := by
    nlinarith only [high,low,room]
  have cast : ((F-1 : ℕ):ℝ)=(F:ℝ)-1 := by rw [Nat.cast_sub (by decide +kernel : 1≤F)]; norm_num
  rw [←cast] at both
  exact_mod_cast both

/-- Actual ordered pairs with first residue drawn from `rows`, second residue
fixed by the observed product and both primes in the specified intervals. -/
noncomputable def pairs (n : U) (rows : Finset U) : Finset (ℕ × ℕ) :=
  rows.biUnion fun x => band false x ×ˢ band true (n/x)

private theorem mem_band_cast {s : Bool} {p : ℕ} {x : U} : p ∈ band s x ↔
    p.Prime ∧ (p:ZMod M)=x.val ∧ start s < p ∧ p ≤ start s+W := by
  rw [band,mem_band]
  have eq : p%M=x.val.val ↔ (p:ZMod M)=x.val := by
    constructor
    · intro h
      exact ZMod.val_injective M (by simpa only [ZMod.val_natCast] using h)
    · intro h
      simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rw [eq]

attribute [local irreducible] band

private theorem mem_rows {n : U} {rows : Finset U} {p q : ℕ} :
    (p,q) ∈ pairs n rows ↔ ∃ x ∈ rows, p∈band false x ∧ q∈band true (n/x) := by
  simp [pairs]

attribute [local irreducible] pairs

/-- Complete membership, so every qualifying prime pair is in the denominator. -/
theorem mem_sample {n : U} {p q : ℕ} : (p,q) ∈ pairs n univ ↔
    p.Prime ∧ q.Prime ∧ start false < p ∧ p ≤ start false+W ∧
    start true < q ∧ q ≤ start true+W ∧ ((p*q:ℕ):ZMod M)=n.val := by
  rw [mem_rows]
  constructor
  · rintro ⟨x,_,hp,hq⟩
    obtain ⟨pp,px,lo,hi⟩ := mem_band_cast.mp hp
    obtain ⟨qp,qy,ql,qh⟩ := mem_band_cast.mp hq
    refine ⟨pp,qp,lo,hi,ql,qh,?_⟩
    rw [Nat.cast_mul,px,qy,← Units.val_mul,mul_comm,div_mul_cancel]
  · rintro ⟨pp,qp,lo,hi,ql,qh,prod⟩
    have cop : p.Coprime M := pp.coprime_iff_not_dvd.mpr (fun dv =>
      (not_le_of_gt ((by decide +kernel : M≤start false).trans_lt lo)) (Nat.le_of_dvd (by decide) dv))
    let x := ZMod.unitOfCoprime p cop
    have px : (p:ZMod M)=x.val := (ZMod.coe_unitOfCoprime ..).symm
    have qy : (q:ZMod M)=(n/x).val := by
      rw [Nat.cast_mul,px] at prod
      change _ = n.val*↑x⁻¹
      rw [←prod,mul_comm x.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    apply Exists.intro x
    constructor
    · simp only [mem_univ]
    constructor
    · exact (mem_band_cast (s:=false) (x:=x)).mpr ⟨pp,px,lo,hi⟩
    · exact (mem_band_cast (s:=true) (x:=n/x)).mpr ⟨qp,qy,ql,qh⟩

/-- Passing from sampled pairs to distinct products preserves every row count. -/
theorem distinct_products (n : U) (rows : Finset U) :
    ((pairs n rows).image fun z => z.1*z.2).card=(pairs n rows).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h₁ ⟨a,b⟩ h₂ eq
  obtain ⟨_,_,ph,qh⟩ := mem_rows.mp h₁
  obtain ⟨_,_,ah,bh⟩ := mem_rows.mp h₂
  obtain ⟨pp,_,_,pmax⟩ := mem_band_cast.mp ph
  have ap := (mem_band_cast.mp ah).1
  obtain ⟨bp,_,bmin,_⟩ := mem_band_cast.mp bh
  change p*q=a*b at eq
  have divides : p ∣ a*b := eq ▸ dvd_mul_right p q
  rw [show start false+W=start true by decide +kernel] at pmax
  have pb := pmax.trans_lt bmin
  have pa : p=a := (pp.dvd_mul.mp divides).elim (Nat.prime_dvd_prime_iff_eq pp ap).mp
    (fun d => False.elim (pb.ne ((Nat.prime_dvd_prime_iff_eq pp bp).mp d)))
  subst a
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos eq)

private theorem exact_count (n : U) (rows : Finset U) : (pairs n rows).card =
    ∑ x∈rows,(band false x).card*(band true (n/x)).card := by
  unfold pairs
  rw [card_biUnion]; simp only [card_product]
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro z hx hy
  have first := (mem_band_cast.mp (mem_product.mp hx).1).2.1
  have other := (mem_band_cast.mp (mem_product.mp hy).1).2.1
  exact ne (Units.ext (first.symm.trans other))


private noncomputable def weight (n x : U) := (band false x).card*(band true (n/x)).card

private theorem weight_ratio {v w : ℝ} (left : Endpoints false v) (right : Endpoints true w)
    (n x y : U) : (F-1)^2*weight n x ≤ (F+1)^2*weight n y := by
  have h := Nat.mul_le_mul (compare left x y) (compare right (n/x) (n/y))
  simpa only [weight,pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- Any four guesses from the first sixteen actual parities can cover
at most this fraction of the finite sample in every fixed public product class.
The two disjoint prime bands give each product one ordering. -/
theorem fraction {v w : ℝ} (left : Endpoints false v) (right : Endpoints true w)
    (R : ℕ) (n : U) (rule : Word 16→Finset U) (cap : ∀z,(rule z).card≤4) :
    let S:=EarlyOddGridPopulation.hits n (fun z=>rule (EarlyOddGridPopulation.addPublic M 16 R z))
    100000*(pairs n S).card ≤ 20020*(pairs n univ).card := by
  let S:=EarlyOddGridPopulation.hits n (fun z=>rule (EarlyOddGridPopulation.addPublic M 16 R z))
  have limits:=EarlyOddGridPopulation.example_65537 R n rule cap
  have size : S.card≤13120 := limits.1
  let sample:=pairs n univ
  let good:=pairs n S
  have double (y : U) : (F-1)^2*good.card≤S.card*((F+1)^2*weight n y) := by
    rw [show good.card=∑x∈S,weight n x from exact_count n S,mul_sum]
    exact (sum_le_sum (fun x _=>weight_ratio left right n x y)).trans_eq (by simp)
  have all := sum_le_sum (s:=univ) (fun y _=>double y)
  simp only [sum_const,nsmul_eq_mul,card_univ,limits.2,←mul_sum] at all
  have total : (∑y,weight n y)=sample.card := (exact_count n univ).symm
  rw [total] at all
  have bound : 65536*((F-1)^2*good.card)≤13120*((F+1)^2*sample.card) :=
    all.trans (Nat.mul_le_mul_right _ size)
  change 100000*good.card≤20020*sample.card
  have numeric : 100000*(13120*(F+1)^2)≤20020*(65536*(F-1)^2) := by decide +kernel
  apply Nat.le_of_mul_le_mul_left (c:=65536*(F-1)^2) _ (by decide +kernel)
  calc
    _ = 100000*(65536*((F-1)^2*good.card)) := by ring
    _ ≤ 100000*(13120*((F+1)^2*sample.card)) := Nat.mul_le_mul_left _ bound
    _ = (100000*(13120*(F+1)^2))*sample.card := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ numeric).trans_eq (by ring)

attribute [local irreducible] EarlyOddGridPopulation.word EarlyOddGridPopulation.addPublic
  EarlyOddGridPopulation.hits

/-- Prime pairs in the selected rows are exactly those for which the rule,
given the actual sixteen measurements, lists the first prime's ending. -/
theorem successful {R : ℕ} (ro : Odd R) (n : U) (public : (R:ZMod M)=n.val)
    (rule : Word 16→Finset U) {p q : ℕ} :
    (p,q)∈pairs n (EarlyOddGridPopulation.hits n (fun z=>rule (EarlyOddGridPopulation.addPublic M 16 R z))) ↔
      (p,q)∈pairs n univ ∧ ∃ x∈rule (EarlyOddGridPopulation.measurements M 16 (p*q)),x.val=(p:ZMod M) := by
  let S:=EarlyOddGridPopulation.hits n (fun z=>rule (EarlyOddGridPopulation.addPublic M 16 R z))
  have raw {x : U} (hp : p∈band false x) (hq : q∈band true (n/x)) :
      EarlyOddGridPopulation.measurements M 16 (p*q)=
        EarlyOddGridPopulation.addPublic M 16 R (EarlyOddGridPopulation.word 16 n x) := by
    haveI : Fact M.Prime := ⟨by norm_num⟩
    obtain ⟨pp,px,lp,rp⟩:=mem_band_cast.mp hp
    obtain ⟨qp,qy,lq,_⟩:=mem_band_cast.mp hq
    have neq : p≠q := (rp.trans_lt (by simpa only [show start false+W=start true by decide +kernel] using lq)).ne
    have po : Odd p:=pp.odd_of_ne_two (by have := (by decide +kernel : 2≤start false).trans_lt lp; omega)
    have qo : Odd q:=qp.odd_of_ne_two (by have := (by decide +kernel : 2≤start true).trans_lt lq; omega)
    have pc : p.Coprime M:=pp.coprime_iff_not_dvd.mpr (fun h=>
      (not_le_of_gt ((by decide +kernel : M≤start false).trans_lt lp)) (Nat.le_of_dvd (by decide) h))
    have qc : q.Coprime M:=qp.coprime_iff_not_dvd.mpr (fun h=>
      (not_le_of_gt ((by decide +kernel : M≤start true).trans_lt lq)) (Nat.le_of_dvd (by decide) h))
    have pcast : ZMod.unitOfCoprime p pc=x:=Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using px)
    have qcast : ZMod.unitOfCoprime q qc=n/x:=Units.ext (by simpa only [ZMod.coe_unitOfCoprime] using qy)
    have eq : p*q ≡ R [MOD M*2] := by
      apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : M.Coprime 2)).mp
      refine ⟨(ZMod.natCast_eq_natCast_iff ..).mp ?_,(Nat.odd_iff.mp (po.mul qo)).trans (Nat.odd_iff.mp ro).symm⟩
      rw [Nat.cast_mul,px,qy,public,←Units.val_mul,mul_comm,div_mul_cancel]
    simpa only [pcast,qcast,show x*(n/x)=n by rw [mul_comm,div_mul_cancel]] using
      EarlyOddGridPopulation.actual (K:=16) (by decide : Odd M) pp qp neq po qo pc qc eq
  constructor
  · intro h
    obtain ⟨x,yes,hp,hq⟩:=mem_rows.mp h
    constructor
    · rw [mem_rows]
      apply Exists.intro x
      constructor
      · simp only [mem_univ]
      · exact ⟨hp,hq⟩
    · rw [raw hp hq]
      apply Exists.intro x
      constructor
      · simp only [EarlyOddGridPopulation.hits,mem_filter,mem_univ,true_and] at yes
        exact yes
      · exact ((mem_band_cast (s:=false) (x:=x)).mp hp).2.1.symm
  · rintro ⟨h,x,hx,px⟩
    obtain ⟨a,_,hp,hq⟩:=mem_rows.mp h
    have ax : x=a := Units.ext (px.trans (mem_band_cast.mp hp).2.1)
    have hx' : a∈rule (EarlyOddGridPopulation.measurements M 16 (p*q)) := ax ▸ hx
    rw [raw hp hq] at hx'
    rw [mem_rows]
    apply Exists.intro a
    constructor
    · simp only [EarlyOddGridPopulation.hits,mem_filter,mem_univ,true_and]
      exact hx'
    · exact ⟨hp,hq⟩

/-- The factor intervals used in this sample force the advertised bit widths. -/
theorem full_size {n : U} {p q : ℕ} (h : (p,q)∈pairs n univ) :
    2^1023 ≤ p ∧ p < q ∧ q < 2^1024 ∧ 2^2047 ≤ p*q ∧ p*q < 2^2048 := by
  obtain ⟨pp,qp,lo,hi,ql,qh,_⟩:=mem_sample.mp h
  let X := LastGridPrimeFrequency.X
  change 10*X<p at lo
  change p≤10*X+3*X at hi
  change 13*X<q at ql
  change q≤13*X+3*X at qh
  have top : q<16*X := by
    refine lt_of_le_of_ne (by omega) ?_
    rintro rfl
    exact (Nat.not_prime_mul (by decide : 16≠1) (by decide +kernel : X≠1)) qp
  have low := Nat.mul_le_mul lo.le ql.le
  have high := Nat.mul_le_mul hi top.le
  have sq := Nat.mul_pos (by decide +kernel : 0<X) (by decide +kernel : 0<X)
  rw [show 2^1023=8*X by decide +kernel,show 2^1024=16*X by decide +kernel,
    show 2^2047=128*(X*X) by decide +kernel,show 2^2048=256*(X*X) by decide +kernel]
  exact ⟨by omega,by omega,top,by nlinarith only [low,sq],by nlinarith only [high,sq]⟩

private theorem many {side : Bool} {v : ℝ} (input : Endpoints side v) (x : U) :
    2^996<(band side x).card := by
  have h:=div_le_div_of_nonneg_right (increment_lower (limits side).1 (limits side).2)
    (show (0:ℝ)≤M.totient by positivity)
  have size : M.totient=65536 := Nat.totient_prime (by norm_num : Nat.Prime M)
  have bound : (2:ℝ)^996+err < center side := lt_of_lt_of_le (by rw [size]; norm_num [err,W,LastGridPrimeFrequency.X]) h
  have low:=(abs_le.mp (centered input x)).1
  exact_mod_cast (show (2:ℝ)^996<((band side x).card:ℝ) from by linarith)

theorem sample_size {v w : ℝ} (left : Endpoints false v) (right : Endpoints true w) (n : U) :
    2^2008<(pairs n univ).card := by
  have each (x : U) : 2^1992 < weight n x := calc
    _ = (2^996)*(2^996) := by decide +kernel
    _ < _ := Nat.mul_lt_mul_of_lt_of_le (many left x) (many right (n/x)).le (Nat.zero_lt_of_lt (many right (n/x)))
  rw [exact_count]
  have sum := sum_lt_sum_of_nonempty (s:=(univ : Finset U)) univ_nonempty (fun x _=>each x)
  have card : Fintype.card U=65536 := by rw [ZMod.card_units_eq_totient,Nat.totient_prime (by norm_num : Nat.Prime M)]; decide
  rw [sum_const,nsmul_eq_mul,card_univ,card] at sum
  exact (show 2^2008=65536*2^1992 by decide +kernel) ▸ sum

end PrimeFactors.EarlyOddGridPrimeFrequency
