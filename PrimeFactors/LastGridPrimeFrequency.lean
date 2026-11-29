import PrimeFactors.UnconditionalPrimePairSumFrequency
import PrimeFactors.DyadicFactorOrbitCount

/-! The fraction of equal endings modulo 128 among prime pairs in two
separated 1024-bit intervals, conditional on each eligible product remainder. -/
namespace PrimeFactors.LastGridPrimeFrequency

open Finset Real WideResiduePrimeSupply
open private PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap
  PrimeFactors.UnconditionalPrimePairSumFrequency.difference from PrimeFactors.UnconditionalPrimePairSumFrequency
open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply

set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

abbrev U := (ZMod 128)ˣ
abbrev X : ℕ := 2^1020
abbrev W : ℕ := 3*X
noncomputable def start (right : Bool) : ℕ := (if right then 13 else 10)*X
noncomputable def band (right : Bool) (x : U) := inBand 128 x.val.val (start right) W
noncomputable def center (right : Bool) : ℝ := increment (start right) W/64
private noncomputable def tolerance (right : Bool) : ℝ := if right then 0.00107 else 0.00085

/-- The published BMOR prime-count inequality at the endpoints of one interval.
`c` stands for Li at the lower endpoint. -/
def Endpoints (right : Bool) (c : ℝ) : Prop := ∀ x : U,
    let A := start right
    |((through 128 x.val.val A).card : ℝ) - c/64| ≤ (A:ℝ)/(840*(log A)^2) ∧
    |((through 128 x.val.val (A+W)).card : ℝ) - (c+increment A W)/64| ≤
      ((A+W:ℕ):ℝ)/(840*(log (A+W:ℕ))^2)

private theorem sizes (right : Bool) : 2^1023 ≤ start right ∧ start right+W ≤ 2^1024 := by
  cases right <;> decide +kernel

private theorem center_pos (right : Bool) : 0 < center right := by
  have lower := increment_lower (sizes right).1 (sizes right).2
  exact div_pos ((by positivity : (0:ℝ) < (W:ℝ)/710).trans_le lower) (by norm_num)

/-- Error relative to the common center for each prime residue count. -/
private theorem class_error {right : Bool} {c : ℝ} (bounds : Endpoints right c) (x : U) :
    |((band right x).card : ℝ)-center right| ≤ tolerance right*center right := by
  let A := start right
  obtain ⟨lo,hi⟩ := bounds x
  have cap₁ := lo.trans (PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap (sizes right).1)
  have cap₂ := hi.trans (PrimeFactors.UnconditionalPrimePairSumFrequency.endpoint_cap
    ((sizes right).1.trans (Nat.le_add_right _ W)))
  rw [add_div] at cap₂
  have count : ((band right x).card:ℝ)+(through 128 x.val.val A).card=(through 128 x.val.val (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add 128 x.val.val A W
  have err := PrimeFactors.UnconditionalPrimePairSumFrequency.difference cap₁ cap₂ count
  have bound : (A:ℝ)/(840*700^2) + ((A+W:ℕ):ℝ)/(840*700^2) ≤
      tolerance right*((W:ℝ)/710/64) := by cases right <;> norm_num [A,start,tolerance,W,X]
  have enough := div_le_div_of_nonneg_right (increment_lower (sizes right).1 (sizes right).2)
    (by norm_num : (0:ℝ)≤64)
  exact err.trans (bound.trans (mul_le_mul_of_nonneg_left enough
    (by cases right <;> norm_num [tolerance])))

/-- Actual ordered pairs with first residue drawn from `rows`, second residue
fixed by the observed product and both primes in the specified intervals. -/
noncomputable def pairs (n : U) (rows : Finset U) : Finset (ℕ × ℕ) :=
  rows.biUnion fun x => band false x ×ˢ band true (n/x)

noncomputable def roots (n : U) : Finset U := univ.filter fun x => x^2=n

private theorem mem_band_cast {s : Bool} {p : ℕ} {x : U} : p ∈ band s x ↔
    p.Prime ∧ (p:ZMod 128)=x.val ∧ start s < p ∧ p ≤ start s+W := by
  rw [band,mem_band]
  have eq : p%128=x.val.val ↔ (p:ZMod 128)=x.val := by
    constructor
    · intro h
      exact ZMod.val_injective 128 (by simpa only [ZMod.val_natCast] using h)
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
    start true < q ∧ q ≤ start true+W ∧ ((p*q:ℕ):ZMod 128)=n.val := by
  rw [mem_rows]
  constructor
  · rintro ⟨x,_,hp,hq⟩
    obtain ⟨pp,px,lo,hi⟩ := mem_band_cast.mp hp
    obtain ⟨qp,qy,ql,qh⟩ := mem_band_cast.mp hq
    refine ⟨pp,qp,lo,hi,ql,qh,?_⟩
    rw [Nat.cast_mul,px,qy,← Units.val_mul,mul_comm,div_mul_cancel]
  · rintro ⟨pp,qp,lo,hi,ql,qh,prod⟩
    have cop : p.Coprime 128 := pp.coprime_iff_not_dvd.mpr (fun dv =>
      (not_le_of_gt ((by decide +kernel : 128≤start false).trans_lt lo)) (Nat.le_of_dvd (by decide) dv))
    let x := ZMod.unitOfCoprime p cop
    have px : (p:ZMod 128)=x.val := (ZMod.coe_unitOfCoprime ..).symm
    have qy : (q:ZMod 128)=(n/x).val := by
      rw [Nat.cast_mul,px] at prod
      change _ = n.val*↑x⁻¹
      rw [←prod,mul_comm x.val, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    exact ⟨x,mem_univ _,mem_band_cast.mpr ⟨pp,px,lo,hi⟩,mem_band_cast.mpr ⟨qp,qy,ql,qh⟩⟩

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

/-- The numerator comprises exactly the prime pairs with equal residues. -/
theorem mem_needed {n : U} {p q : ℕ} : (p,q) ∈ pairs n (roots n) ↔
    (p,q) ∈ pairs n univ ∧ p%128=q%128 := by
  rw [mem_rows,mem_rows]
  constructor
  · rintro ⟨x,hx,hp,hq⟩
    have equal : x=n/x := (eq_div_iff_mul_eq').mpr (by simpa [sq] using (mem_filter.mp hx).2)
    exact ⟨⟨x,mem_univ _,hp,hq⟩,(ZMod.natCast_eq_natCast_iff ..).mp
      (((mem_band_cast.mp hp).2.1.trans (congrArg Units.val equal)).trans (mem_band_cast.mp hq).2.1.symm)⟩
  · rintro ⟨⟨x,_,hp,hq⟩,same⟩
    have eq : x=n/x := Units.ext (((mem_band_cast.mp hp).2.1.symm.trans
      ((ZMod.natCast_eq_natCast_iff ..).mpr same)).trans (mem_band_cast.mp hq).2.1)
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,by simpa [sq] using (eq_div_iff_mul_eq'.mp eq)⟩,hp,hq⟩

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

private theorem cuts (n : U) (one : n.val.val%8=1) :
    (roots n).card=4 ∧ (univ\roots n).card=60 := by
  have fixed : (roots n).card=FactorOrbitGuessRanks.fixed n := by
    unfold FactorOrbitGuessRanks.fixed
    apply congrArg Finset.card
    ext x
    simp [roots]
  have four := fixed.trans ((DyadicFactorOrbitCount.fixed_count (k:=7) (by decide) n).trans (if_pos one))
  have full : (univ : Finset U).card=64 := by
    rw [card_univ, ZMod.card_units_eq_totient]
    exact Nat.totient_prime_pow_succ Nat.prime_two 6
  exact ⟨four,by rw [card_sdiff (subset_univ _),full,four]⟩

private theorem cell_range {c₁ c₂ : ℝ} (left : Endpoints false c₁) (right : Endpoints true c₂)
    (x y : U) : let Z := center false*center true
    0.99808*Z ≤ ((band false x).card:ℝ)*(band true y).card ∧
      ((band false x).card:ℝ)*(band true y).card ≤ 1.001921*Z := by
  have A := abs_le.mp (class_error left x)
  have B := abs_le.mp (class_error right y)
  simp only [tolerance,Bool.false_eq_true,if_false,if_true] at A B
  have ca := center_pos false
  have cb := center_pos true
  have xl : 0.99915*center false ≤ (band false x).card := by linarith only [A.1]
  have xh : ((band false x).card:ℝ) ≤ 1.00085*center false := by linarith only [A.2]
  have yl : 0.99893*center true ≤ (band true y).card := by linarith only [B.1]
  have yh : ((band true y).card:ℝ) ≤ 1.00107*center true := by linarith only [B.2]
  have lower := mul_le_mul xl yl (by positivity) (Nat.cast_nonneg _)
  have upper := mul_le_mul xh yh (Nat.cast_nonneg _) (by positivity)
  have z := mul_nonneg ca.le cb.le
  constructor <;> dsimp only <;> nlinarith only [lower,upper,z]

private theorem pair_range {c₁ c₂ : ℝ} (left : Endpoints false c₁) (right : Endpoints true c₂)
    (n : U) (rows : Finset U) : let Z := center false*center true
    (rows.card:ℝ)*(0.99808*Z) ≤ (pairs n rows).card ∧
      ((pairs n rows).card:ℝ) ≤ rows.card*(1.001921*Z) := by
  have lo := sum_le_sum (s:=rows) fun x _ => (cell_range left right x (n/x)).1
  have hi := sum_le_sum (s:=rows) fun x _ => (cell_range left right x (n/x)).2
  rw [exact_count]
  push_cast
  simpa only [sum_const,nsmul_eq_mul] using And.intro lo hi

/-- Each product residue one modulo eight has its own nonempty denominator.
These are proportions in a finite sample of actual primes, using BMOR's
published endpoint estimates as premises. -/
theorem frequency {c₁ c₂ : ℝ} (left : Endpoints false c₁) (right : Endpoints true c₂)
    (n : U) (one : n.val.val%8=1) :
    let H := (pairs n (roots n)).card
    let T := (pairs n univ).card
    0 < T ∧ 0.06227 < (H:ℝ)/T ∧ (H:ℝ)/T < 0.06273 := by
  have split : (pairs n (roots n)).card+(pairs n (univ\roots n)).card=(pairs n univ).card := by
    simp_rw [exact_count]
    rw [add_comm, sum_sdiff (subset_univ _)]
  have eq := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  obtain ⟨four,sixty⟩ := cuts n one
  have hits := pair_range left right n (roots n)
  have others := pair_range left right n (univ\roots n)
  rw [four] at hits
  rw [sixty] at others
  push_cast at hits others
  have z := mul_pos (center_pos false) (center_pos true)
  have total : (0:ℝ)<(pairs n univ).card := by nlinarith only [hits.1,others.1,eq,z]
  refine ⟨by exact_mod_cast total,(lt_div_iff₀ total).mpr ?_,(div_lt_iff₀ total).mpr ?_⟩ <;>
    nlinarith only [hits.1,hits.2,others.1,others.2,eq,z]

/-- Once the projected grid detects equal endings, neither of the two
remaining common-sign states accounts for more than 50.1% of that subpopulation. -/
theorem diagonal_share {c₁ c₂ : ℝ} (left : Endpoints false c₁) (right : Endpoints true c₂)
    (n x : U) (one : n.val.val%8=1) (root : x^2=n) :
    let state : Finset U := {x,-x}
    let H := (pairs n state).card
    let T := (pairs n (roots n)).card
    0 < T ∧ 0.499 < (H:ℝ)/T ∧ (H:ℝ)/T < 0.501 := by
  let state : Finset U := {x,-x}
  have different : x ≠ -x := by
    intro eq
    have h := congrArg (fun a : U => a.val*(x⁻¹).val) eq
    have norm : x.val*(x⁻¹).val=1 := by rw [← Units.val_mul,mul_inv_cancel,Units.val_one]
    exact (by decide : (1:ZMod 128) ≠ -1) (by simpa only [Units.val_neg,neg_mul,norm] using h)
  have two : state.card=2 := by simp [state,different]
  have sub : state⊆roots n := by
    intro y hy
    rcases (show y=x ∨ y=-x by simpa [state] using hy) with rfl|rfl <;>
      simp [roots,root,neg_sq]
  have rest : (roots n \ state).card=2 := by rw [card_sdiff sub,(cuts n one).1,two]
  have split : (pairs n state).card+(pairs n (roots n \ state)).card=(pairs n (roots n)).card := by
    simp_rw [exact_count]
    rw [add_comm,sum_sdiff sub]
  have eq := congrArg (Nat.cast : ℕ → ℝ) split
  push_cast at eq
  have hits := pair_range left right n state
  have others := pair_range left right n (roots n \ state)
  rw [two] at hits
  rw [rest] at others
  push_cast at hits others
  have z := mul_pos (center_pos false) (center_pos true)
  have total : (0:ℝ)<(pairs n (roots n)).card := by nlinarith only [hits.1,others.1,eq,z]
  refine ⟨by exact_mod_cast total,(lt_div_iff₀ total).mpr ?_,(div_lt_iff₀ total).mpr ?_⟩ <;>
    nlinarith only [hits.1,hits.2,others.1,others.2,eq,z]

/-- All counted products have distinct 1024-bit factors and exactly 2048 bits. -/
theorem full_size {n : U} {p q : ℕ} (inside : (p,q)∈pairs n univ) :
    2^1023 ≤ p ∧ p < q ∧ q < 2^1024 ∧ 2^2047 ≤ p*q ∧ p*q < 2^2048 := by
  obtain ⟨pp,qp,lo,hi,ql,qh,_⟩ := mem_sample.mp inside
  change 10*X<p at lo
  change p≤10*X+3*X at hi
  change 13*X<q at ql
  change q≤13*X+3*X at qh
  have top : q < 16*X := by
    apply lt_of_le_of_ne (by omega)
    intro eq
    rw [eq] at qp
    exact (Nat.not_prime_mul (by decide : 16≠1) (by decide +kernel : X≠1)) qp
  have xp : 0<X := by decide +kernel
  have sqp := Nat.mul_pos xp xp
  have low := Nat.mul_le_mul lo.le ql.le
  have high := Nat.mul_le_mul hi (by omega : q ≤ 16*X)
  change 8*X≤p ∧ p<q ∧ q<16*X ∧ 128*(X*X)≤p*q ∧ p*q<256*(X*X)
  exact ⟨by omega,by omega,top,by nlinarith only [low,sqp],by nlinarith only [high,sqp]⟩

end PrimeFactors.LastGridPrimeFrequency
