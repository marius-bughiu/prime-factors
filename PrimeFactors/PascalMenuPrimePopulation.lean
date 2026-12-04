import PrimeFactors.PascalSuffixBias
import PrimeFactors.QuarticLocalPopulation

/-! Selection events on the complete five-prime residue table transfer to actual
products of two primes in the two Pascal prefix boxes. The progression estimates
at this odd modulus are explicit assumptions. -/
namespace PrimeFactors.PascalMenuPrimePopulation
open Finset WideResiduePrimeSupply
open PascalPrefixPopulation (P Q W)
open private PrimeFactors.WideResiduePrimeSupply.count_add from PrimeFactors.WideResiduePrimeSupply
open private PrimeFactors.QuarticLocalPopulation.relative from PrimeFactors.QuarticLocalPopulation
open private PrimeFactors.PascalSuffixBias.same_main from PrimeFactors.PascalSuffixBias
open private PrimeFactors.PascalPrefixPopulation.prefixes from PrimeFactors.PascalPrefixPopulation
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxRecDepth 4096

abbrev M : ℕ := 17*19*23*29*31
abbrev U := (ZMod M)ˣ
abbrev Cell := U×U

/-- Left and right endpoint estimates for each unit class in each of the two boxes. -/
def Estimates := ∀ u : U,∀ A∈({P,Q+8}:Finset ℕ),
  ∃ c : ℝ,BandEndpoints M u.val.val A W c

private noncomputable def center (A : ℕ) : ℝ := increment A W/M.totient
private noncomputable abbrev err : ℝ := 26400*2^512
private noncomputable abbrev eps : ℝ := (9/10)/2^241
noncomputable def band (A : ℕ) (u : U) := inBand M u.val.val A W

private theorem bounds {A : ℕ} (side : A=P ∨ A=Q+8) : 2^1023≤A ∧ A+W≤B := by
  rcases side with rfl|rfl <;> decide +kernel

private theorem room {A : ℕ} (side : A=P ∨ A=Q+8) : err<eps*center A := by
  obtain ⟨left,right⟩ := bounds side
  have pos : 0<(M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by decide : 0<M)
  have lim : (M.totient:ℝ)≤M := by exact_mod_cast Nat.totient_le M
  have low : (W:ℝ)/710/M≤center A :=
    (div_le_div_of_nonneg_left (by positivity) pos lim).trans
      (div_le_div_of_nonneg_right (increment_lower left right) pos.le)
  exact (by norm_num [err,eps,M,W] : err<eps*((W:ℝ)/710/M)).trans_le
    (mul_le_mul_of_nonneg_left low (by norm_num [eps]))

private theorem class_error (h : Estimates) {A : ℕ} (side : A=P ∨ A=Q+8) (u : U) :
    |((band A u).card:ℝ)-center A|<eps*center A := by
  obtain ⟨c,lo,hi⟩ := h u A (by rcases side with rfl|rfl <;> simp)
  obtain ⟨bot,top⟩ := bounds side
  have ord := Nat.le_add_right A W
  have low := lo.trans (error_cap (by decide : 3≤M) (by decide +kernel)
    (by exact_mod_cast bot) (by exact_mod_cast ord.trans top))
  have high := hi.trans (error_cap (by decide : 3≤M) (by decide +kernel)
    (by exact_mod_cast bot.trans ord) (by exact_mod_cast top))
  have eq : ((band A u).card:ℝ)+(through M u.val.val A).card=(through M u.val.val (A+W)).card := by
    exact_mod_cast PrimeFactors.WideResiduePrimeSupply.count_add M u.val.val A W
  rw [add_div] at high
  apply lt_of_le_of_lt _ (room side)
  exact (PrimeFactors.PascalSuffixBias.same_main low high eq).trans (by norm_num [err])

private theorem mem_class {A p : ℕ} {u : U} : p∈band A u ↔
    p.Prime ∧ p%M=u.val.val ∧ A<p ∧ p≤A+W := mem_band

attribute [local irreducible] band inBand through

noncomputable def pairs (C : Finset Cell) : Finset (ℕ×ℕ) :=
  C.biUnion fun v => band P v.1 ×ˢ band (Q+8) v.2

noncomputable def products (C : Finset Cell) := (pairs C).image fun z => z.1*z.2

theorem mem_pairs {C : Finset Cell} {p q : ℕ} :
    (p,q)∈pairs C ↔ ∃ z∈C,p∈band P z.1 ∧ q∈band (Q+8) z.2 := by simp [pairs]

private theorem unit_eq {u v : U} (same : u.val.val=v.val.val) : u=v :=
  Units.ext (ZMod.val_injective M same)

private noncomputable def weight (v : Cell) : ℝ :=
  (band P v.1).card*(band (Q+8) v.2).card

private theorem disjoint_cells {a b : Cell} (ne : a≠b) :
    Disjoint (band P a.1 ×ˢ band (Q+8) a.2) (band P b.1 ×ˢ band (Q+8) b.2) := by
  apply disjoint_left.mpr
  intro z za zb
  obtain ⟨a1,a2⟩ := mem_product.mp za
  obtain ⟨b1,b2⟩ := mem_product.mp zb
  exact ne (Prod.ext (unit_eq ((mem_class.mp a1).2.1.symm.trans (mem_class.mp b1).2.1))
    (unit_eq ((mem_class.mp a2).2.1.symm.trans (mem_class.mp b2).2.1)))

private theorem mass (C : Finset Cell) : ((pairs C).card:ℝ)=∑v∈C,weight v := by
  unfold pairs
  rw [card_biUnion (fun _ _ _ _ ne => disjoint_cells ne)]
  simp [weight]

/-- The denominator contains every prime pair in the boxes. -/
theorem mem_all {p q : ℕ} : (p,q)∈pairs univ ↔
    p.Prime ∧ q.Prime ∧ P<p ∧ p≤P+W ∧ Q+8<q ∧ q≤Q+8+W := by
  simp only [mem_pairs,mem_univ,true_and]
  constructor
  · rintro ⟨z,pc,qc⟩
    obtain ⟨pp,_,pl,ph⟩ := mem_class.mp pc
    obtain ⟨qp,_,ql,qh⟩ := mem_class.mp qc
    exact ⟨pp,qp,pl,ph,ql,qh⟩
  · rintro ⟨pp,qp,pl,ph,ql,qh⟩
    have unit {x : ℕ} (prime : x.Prime) (big : M<x) : x.Coprime M :=
      prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) big)
    let u : U := ZMod.unitOfCoprime p (unit pp ((by decide +kernel : M≤P).trans_lt pl))
    let v : U := ZMod.unitOfCoprime q (unit qp ((by decide +kernel : M≤Q+8).trans_lt ql))
    refine ⟨(u,v),?_,?_⟩
    · exact mem_class.mpr ⟨pp,by simp only [u,ZMod.coe_unitOfCoprime,ZMod.val_natCast],pl,ph⟩
    · exact mem_class.mpr ⟨qp,by simp only [v,ZMod.coe_unitOfCoprime,ZMod.val_natCast],ql,qh⟩

/-- Every residue-selected prime pair represents a different integer product. -/
theorem distinct_products (C : Finset Cell) : (products C).card=(pairs C).card := by
  apply card_image_of_injOn
  rintro ⟨p,q⟩ h₁ ⟨a,b⟩ h₂ eq
  obtain ⟨_,_,pc,_⟩ := mem_pairs.mp h₁
  obtain ⟨_,_,ac,bc⟩ := mem_pairs.mp h₂
  obtain ⟨pp,_,_,ph⟩ := mem_class.mp pc
  obtain ⟨bp,_,bl,_⟩ := mem_class.mp bc
  change p*q=a*b at eq
  have div : p∣a*b := eq ▸ dvd_mul_right p q
  have sep := ph.trans ((by decide +kernel : P+W≤Q+8))
  have same := (pp.dvd_mul.mp div).elim (Nat.prime_dvd_prime_iff_eq pp (mem_class.mp ac).1).mp
    (fun d => False.elim ((sep.trans_lt bl).ne ((Nat.prime_dvd_prime_iff_eq pp bp).mp d)))
  subst a
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left pp.pos eq)

/-- Both leading words are fixed throughout the actual 2,048-bit populations. -/
theorem common_prefix {C : Finset Cell} {N : ℕ} (hit : N∈products C) :
    2^2047≤N ∧ N<2^2048 ∧ N/PascalPrefixPopulation.K=42*2^216 ∧
      FactorSumPascalCoefficient.raw N/PascalPrefixPopulation.K=49*2^215 := by
  obtain ⟨⟨p,q⟩,pair,rfl⟩ := mem_image.mp hit
  obtain ⟨_,_,pc,qc⟩ := mem_pairs.mp pair
  obtain ⟨pp,_,pl,ph⟩ := mem_class.mp pc
  obtain ⟨qp,_,ql,qh⟩ := mem_class.mp qc
  exact PrimeFactors.PascalPrefixPopulation.prefixes pp qp pl ph ql qh

private theorem loc (h : Estimates) {A : ℕ} (side : A=P ∨ A=Q+8) (u : U) :
    (1-eps)*center A≤(band A u).card ∧ ((band A u).card:ℝ)≤(1+eps)*center A := by
  have eq := abs_lt.mp (class_error h side u)
  constructor <;> linarith only [eq.1,eq.2]

private theorem center_pos {A : ℕ} (side : A=P ∨ A=Q+8) : 0<center A := by
  have h := (by norm_num [err] : 0<err).trans (room side)
  exact pos_of_mul_pos_right h (by norm_num [eps])

private theorem cell_limits (h : Estimates) (u : Cell) :
    (1-eps)^2*(center P*center (Q+8))≤weight u ∧
      weight u≤(1+eps)^2*(center P*center (Q+8)) := by
  obtain ⟨pl,pu⟩ := loc h (Or.inl rfl) u.1
  obtain ⟨ql,qu⟩ := loc h (Or.inr rfl) u.2
  have cp := center_pos (Or.inl rfl)
  have cq := center_pos (Or.inr rfl)
  have ep : 0≤1-eps := by norm_num [eps]
  have low := mul_le_mul pl ql (mul_nonneg ep cq.le) (Nat.cast_nonneg _)
  have high := mul_le_mul pu qu (Nat.cast_nonneg _) (mul_nonneg (by norm_num [eps]) cp.le)
  dsimp only [weight]
  constructor <;> linarith only [low,high]

/-- Each unit class differs from the common prime-count density in its box by
less than 2^-241 in relative terms. -/
theorem class_relative (h : Estimates) {A : ℕ} (side : A=P ∨ A=Q+8) (u : U) :
    |((band A u).card:ℝ)/(increment A W/M.totient)-1|<1/2^241 := by
  change |((band A u).card:ℝ)/center A-1|<_
  have cp := center_pos side
  rw [show ((band A u).card:ℝ)/center A-1=(((band A u).card:ℝ)-center A)/center A by
    rw [sub_div,div_self cp.ne'],abs_div,abs_of_pos cp]
  apply (div_lt_iff₀ cp).mpr
  exact (class_error h side u).trans (mul_lt_mul_of_pos_right (by norm_num [eps]) cp)

/-- Every nonempty residue event is realized by at least one product. -/
theorem positive (h : Estimates) {C : Finset Cell} (active : C.Nonempty) :
    0<(products C).card := by
  obtain ⟨u,hu⟩ := active
  have pos := mul_pos (sq_pos_of_pos (by norm_num [eps] : 0<1-eps))
    (mul_pos (center_pos (Or.inl rfl)) (center_pos (Or.inr rfl)))
  have count := pos.trans_le (cell_limits h u).1
  have one := single_le_sum (f:=weight) (fun v _ => by dsimp [weight]; positivity) hu
  rw [distinct_products]
  have hpos : (0:ℝ)<(pairs C).card := by rw [mass]; exact count.trans_le one
  exact_mod_cast hpos

/-- The factor's unit residue. Every prime entering the two boxes is coprime to M. -/
noncomputable def factorClass (p : ℕ) : U :=
  if hp : p.Coprime M then ZMod.unitOfCoprime p hp else 1

private theorem factorClass_of_band {p A : ℕ} {u : U} (h : p∈band A u) : factorClass p=u := by
  have residue : (p:ZMod M)=u.val :=
    ZMod.val_injective M ((ZMod.val_natCast M p).trans (mem_class.mp h).2.1)
  have cop := (ZMod.isUnit_iff_coprime p M).mp (residue ▸ u.isUnit)
  apply Units.ext
  simpa only [factorClass,dif_pos cop,ZMod.coe_unitOfCoprime] using residue

/-- Average of a residue-dependent score when drawing a distinct semiprime
uniformly from the boxes. -/
noncomputable def actualMean (mark : Cell→ℝ) : ℝ :=
  (∑v,weight v*mark v)/(products univ).card

/-- Average of the same score over the uniform ordered pair of unit classes. -/
noncomputable def uniformMean (mark : Cell→ℝ) : ℝ := (∑v,mark v)/Fintype.card Cell

/-- The weighted expression is precisely a sum over the actual prime pairs, with
each pair (and hence each product) counted once. -/
theorem mean_over_pairs (mark : Cell→ℝ) :
    actualMean mark=(∑ z∈pairs univ, mark (factorClass z.1,factorClass z.2))/(pairs univ).card := by
  rw [actualMean,distinct_products]
  apply congrArg (fun t : ℝ => t/(pairs univ).card)
  unfold pairs
  rw [sum_biUnion (fun _ _ _ _ ne => disjoint_cells ne)]
  apply sum_congr rfl
  intro u _
  symm
  calc
    _ = ∑ _z∈band P u.1 ×ˢ band (Q+8) u.2,mark u := by
      apply sum_congr rfl
      intro z hz
      obtain ⟨p,q⟩ := mem_product.mp hz
      rw [factorClass_of_band p,factorClass_of_band q]
    _ = _ := by simp [weight]

/-- Every nonnegative score, including every remaining-candidate fraction, retains
the same multiplicative bias bound on the actual semiprime population. -/
theorem mean_bias (h : Estimates) (mark : Cell→ℝ) (nonneg : ∀u,0≤mark u) :
    |actualMean mark-uniformMean mark|≤uniformMean mark/2^239 := by
  let z := center P*center (Q+8)
  have pos : 0<z := mul_pos (center_pos (Or.inl rfl)) (center_pos (Or.inr rfl))
  have scale : (2:ℝ)^239*(1+eps)^2≤(2^239+1)*(1-eps)^2 := by norm_num [eps]
  have rate := PrimeFactors.QuarticLocalPopulation.relative weight mark
    (l:=(1-eps)^2*z) (u:=(1+eps)^2*z) (f:=(2:ℝ)^239)
    (mul_pos (sq_pos_of_pos (by norm_num [eps])) pos) (by positivity)
    (by simpa only [←mul_assoc] using mul_le_mul_of_nonneg_right scale pos.le)
    (cell_limits h) nonneg
  rwa [actualMean,uniformMean,distinct_products,mass]

/-- For any finite union of unit residue cells the relative probability error is
at most 2^-239. The actual probability samples distinct semiprime products uniformly. -/
theorem event_bias (h : Estimates) (C : Finset Cell) :
    |((products C).card:ℝ)/(products univ).card-(C.card:ℝ)/Fintype.card Cell| ≤
      ((C.card:ℝ)/Fintype.card Cell)/2^239 := by
  let mark := fun u : Cell => if u∈C then (1:ℝ) else 0
  have rate := mean_bias h mark (fun u => by dsimp [mark]; split_ifs <;> norm_num)
  rw [distinct_products,distinct_products,mass,mass]
  simpa [actualMean,uniformMean,distinct_products,mass,mark] using rate

end PrimeFactors.PascalMenuPrimePopulation
