import PrimeFactors.CenteredGridPrimeObservations

/-! # Sign accuracy after all radius-one signed readings

The denominator counts actual pairs in (10X,13X] × (13X,16X] with X=2^1020.
The two inputs are the explicit progression bounds from EHP Corollary 2. -/

namespace PrimeFactors.CenteredGridSignFrequency

open Finset CenteredGridPrimeBands CenteredGridPrimeObservations
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
attribute [local irreducible] rectangle population band T good selected

private theorem cell_compare {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    (a b : Cell) : (F-1)^2*(rectangle a).card≤(F+1)^2*(rectangle b).card := by
  have cmp:=Nat.mul_le_mul (CenteredGridPrimeBands.compare left a.1 b.1) (CenteredGridPrimeBands.compare right a.2 b.2)
  simpa only [rectangle,card_product,pow_two,Nat.mul_mul_mul_comm] using cmp

private theorem cell_supply {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    (a : Cell) : 2^1694<(rectangle a).card := by
  rw [rectangle,card_product,show (2:ℕ)^1694=2^847*2^847 by decide +kernel]
  exact (Nat.mul_lt_mul_of_pos_right (supply left a.1) (by positivity : 0<2^847)).trans_le
    (Nat.mul_le_mul_left _ (supply right a.2).le)

private theorem populated {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    {C : Finset Cell} (mem : C.Nonempty) : 2^1694<(population C).card := by
  obtain ⟨z,hz⟩:=mem
  apply (cell_supply left right z).trans_le
  apply card_le_card
  intro t ht
  rw [population]; exact mem_biUnion.mpr ⟨z,hz,ht⟩

private theorem matched {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    (C : Finset Cell) : (F-1)^2*(population C).card≤(F+1)^2*(population (C.image flip)).card := by
  rw [total,total,sum_image involution.injective.injOn,mul_sum,mul_sum]
  exact sum_le_sum fun z _=>cell_compare left right z (flip z)

private theorem margin {c b : ℕ} (bp : 0<b) (hi : (F-1)^2*c≤(F+1)^2*b) :
    (F-2)*c<(F+2)*b := by
  have four : (F-2)*(F+1)^2<(F+2)*(F-1)^2 := by decide +kernel
  apply Nat.lt_of_mul_lt_mul_left (a:=(F-1)^2)
  calc
    _ = (F-2)*((F-1)^2*c) := by ring
    _ ≤ (F-2)*((F+1)^2*b) := Nat.mul_le_mul_left _ hi
    _ < (F+2)*((F-1)^2*b) := by simpa only [←Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right four bp
    _ = _ := by ring

private theorem divide {C B : ℕ} (cp : 0<C) (bp : 0<B)
    (cl : (F-2)*C<(F+2)*B) (bl : (F-2)*B<(F+2)*C) :
    |(C:ℝ)/(C+B)-1/2|<1/(F:ℝ) := by
  have f : (0:ℝ)<F:=by positivity
  have pos : 0<(C:ℝ)+B:=by positivity
  have cast : ((F-2 : ℕ):ℝ)=(F:ℝ)-2 := by rw [Nat.cast_sub (by decide +kernel : 2≤F)]; norm_num
  have cl' : ((F:ℝ)-2)*C<((F:ℝ)+2)*B := by rw [←cast]; exact_mod_cast cl
  have bl' : ((F:ℝ)-2)*B<((F:ℝ)+2)*C := by rw [←cast]; exact_mod_cast bl
  have frac : (C:ℝ)/(C+B)-1/2=(C-B)/(2*((C:ℝ)+B)) := by
    field_simp [pos.ne']; ring
  have den : 0<2*((C:ℝ)+B):=by positivity
  rw [frac,abs_lt,←neg_div]
  exact ⟨(div_lt_div_iff₀ f den).mpr (by nlinarith only [bl']),
    (div_lt_div_iff₀ den f).mpr (by nlinarith only [cl'])⟩

/-- Every nonempty observable selection has more than 2^1694 correct
products and more than 2^1694 incorrect products. The success fraction is
within 2^(-321) of one half, including for a single attained observation. -/
theorem frequency {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    (keep : Word → Prop) (guess : Word → Bool) (nonempty : (selected keep).Nonempty) :
    let C:=(population (good keep guess)).card
    let B:=(population (selected keep\good keep guess)).card
    let A:=(population (selected keep)).card
    2^1694<C ∧ 2^1694<B ∧ C+B=A ∧ |(C:ℝ)/A-1/2|<1/(2:ℝ)^321 := by
  let G:=good keep guess
  let R:=selected keep\G
  have sub : G⊆selected keep := by dsimp only [G]; rw [good]; exact filter_subset ..
  have reflect : G.image flip=R:=flip_good keep guess
  have back : R.image flip=G := by
    rw [←reflect,image_image]
    simp only [Function.comp_def,involution _,image_id']
  have eq : G.card=R.card := by rw [←reflect,card_image_of_injective _ involution.injective]
  have add := card_sdiff sub
  have pos:=card_pos.mpr nonempty
  have gp : G.Nonempty := card_pos.mp (by dsimp only [R] at eq; omega)
  have rp : R.Nonempty := card_pos.mp (eq ▸ card_pos.mpr gp)
  have c:=populated left right gp
  have b:=populated left right rp
  have sum : (population G).card+(population R).card=(population (selected keep)).card := by
    rw [total,total,total,add_comm,sum_sdiff sub]
  have hi:=matched left right G
  have lo:=matched left right R
  rw [reflect] at hi
  rw [back] at lo
  refine ⟨c,b,sum,?_⟩
  rw [←show (F:ℝ)=(2:ℝ)^321 from by norm_num [F]]
  change |((population G).card:ℝ)/((population (selected keep)).card:ℝ)-1/2|<1/(F:ℝ)
  rw [←sum,Nat.cast_add]
  exact divide (by omega) (by omega) (margin (by omega) hi) (margin (by omega) lo)

/-- The nonconstant observation at 131·139 occurs with both signs in the
two 1024-bit prime bands, with more than 2^1694 distinct products for each. -/
theorem one_word {l v : ℝ} (left : Endpoints false l) (right : Endpoints true v)
    (guess : Word → Bool) :
    let keep:=fun w=>w=measured 18209
    let C:=(population (good keep guess)).card
    let B:=(population (selected keep\good keep guess)).card
    2^1694<C ∧ 2^1694<B := by
  have h:=frequency left right _ guess example_attained
  exact ⟨h.1,h.2.1⟩

end PrimeFactors.CenteredGridSignFrequency
