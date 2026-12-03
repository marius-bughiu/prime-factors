import PrimeFactors.CubicPowerCollisionPopulation
import Mathlib.Data.Fintype.BigOperators

/-! Uniform independent coefficient draws, allowing repeated inputs in a word
but counting only collisions of distinct inputs. -/
namespace PrimeFactors.CubicPowerCollisionSampling

open Finset CubicPowerCollision CubicPowerPermutation CubicIrreducibleFamily
open MixedPrefixSample CubicPowerCollisionPopulation
open scoped Classical
open private eligible_props prime_props from PrimeFactors.SingleBasePopulation
open private hits_eq from PrimeFactors.CubicPowerCollisionPopulation
set_option exponentiation.threshold 8192
set_option maxRecDepth 4096
attribute [local irreducible] eligible primes

variable {A B : Type*} [Fintype A]

noncomputable def words (f : A → B) (t : ℕ) : Finset (Fin t → A) :=
  univ.filter (fun w => ∃i j, i<j ∧ (w i,w j)∈different f)

private noncomputable def box {t : ℕ} (i j : Fin t) (xy : A×A) : Finset (Fin t → A) :=
  Fintype.piFinset (fun l => if l=i then {xy.1} else if l=j then {xy.2} else univ)

private theorem box_size {t : ℕ} {i j : Fin t} (ne : i≠j) (xy : A×A) :
    (box i j xy).card = (Fintype.card A)^(t-2) := by
  let S : Finset (Fin t):={i,j}
  have two : S.card=2:=card_pair ne
  have term (l : Fin t) : (if l=i then ({xy.1}:Finset A) else if l=j then {xy.2} else univ).card =
      if l∉S then Fintype.card A else 1 := by
    by_cases h : l=i <;> by_cases k : l=j <;> simp [h,k,S,ne.symm]
  rw [box,Fintype.card_piFinset,prod_congr rfl (fun l _=>term l)]
  rw [←prod_filter]
  simp only [prod_const]
  congr 1
  have eq : (univ.filter fun l=>l∉S)= Sᶜ:=by ext;simp
  rw [eq,card_compl,two,Fintype.card_fin]

/-- At fixed distinct sites each ordered colliding input pair admits
exactly |A|^(t−2) completions, regardless of the index pair. -/
theorem word_bound (f : A→B) (t : ℕ) :
    (words f t).card ≤ t.choose 2*(different f).card*(Fintype.card A)^(t-2) := by
  let site (j : Fin t) (i : Fin j.val) : Fin t := ⟨i.val,i.isLt.trans j.isLt⟩
  let S (j : Fin t) (i : Fin j.val) := (different f).biUnion (box (site j i) j)
  have size (j : Fin t) (i : Fin j.val) : (S j i).card≤(different f).card*(Fintype.card A)^(t-2) :=
    card_biUnion_le_card_mul _ _ _ (fun xy _ => (box_size (show site j i≠j by
      intro eq;have :=congrArg Fin.val eq;change i.val=j.val at this;omega) xy).le)
  have cover : words f t ⊆ univ.biUnion (fun j => univ.biUnion (S j)) := by
    intro w hw
    obtain ⟨i,j,lt,h⟩:=(mem_filter.mp hw).2
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_biUnion.mpr ⟨⟨i.val,lt⟩,mem_univ _,?_⟩⟩
    refine mem_biUnion.mpr ⟨(w i,w j),h,Fintype.mem_piFinset.mpr ?_⟩
    intro z
    change w z∈(if z=i then {w i} else if z=j then {w j} else univ)
    split_ifs with h k <;> simp_all
  apply (card_le_card cover).trans ((card_biUnion_le.trans (sum_le_sum (fun j _=>card_biUnion_le_card_mul
    _ _ _ (fun i _=>size j i)))).trans ?_)
  simp only [card_univ,Fintype.card_fin,←sum_mul]
  change (∑j : Fin t, (j:ℕ))*_≤_
  rw [Fin.sum_univ_eq_sum_range (fun j=>j),sum_range_id,Nat.choose_two_right]
  exact le_of_eq (by ring)

noncomputable def chance (n t : ℕ) : ℚ :=
  if nz : n=0 then 0 else
    letI : NeZero n:=⟨nz⟩
    ((words (coefficientMap (n:=n) n) t).card : ℚ)/((n:ℚ)^2)^t

theorem chance_le {n t : ℕ} (np : 1<n) (length : 2≤t) :
    chance n t ≤ t.choose 2*rate n := by
  have nz : n≠0:=by omega
  letI : NeZero n:=⟨nz⟩
  let f:=coefficientMap (n:=n) n
  let D:=n^2
  have d2 : 1<D:=by dsimp [D];nlinarith
  have cap:=word_bound f t
  simp only [Fintype.card_prod,ZMod.card,←sq] at cap
  change _ ≤ t.choose 2*(different f).card*D^(t-2) at cap
  have div : ((words f t).card:ℚ)/(D:ℚ)^t ≤ t.choose 2*(hits n:ℚ)/(D:ℚ)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have scale:=Nat.mul_le_mul_right (D^2) cap
    rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel length] at scale
    rw [hits_eq]
    exact_mod_cast scale
  rw [chance,dif_neg nz]
  change ((words f t).card:ℚ)/(D:ℚ)^t≤_
  rw [rate,←mul_div_assoc]
  apply div.trans
  change ((t.choose 2:ℕ):ℚ)*(hits n:ℚ)/(D:ℚ)^2≤((t.choose 2:ℕ):ℚ)*(hits n:ℚ)/((D*(D-1):ℕ):ℚ)
  apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.mul_pos (by omega : 0<D) (by omega : 0<D-1))
  exact_mod_cast (show D*(D-1)≤D^2 by rw [sq];exact Nat.mul_le_mul_left _ (Nat.sub_le ..))

noncomputable def meanChance (t : ℕ) : ℚ := (∑ z∈eligible,chance (z.1*z.2) t)/eligible.card

/-- All samples share the same randomly selected product. -/
theorem sample_mean {t : ℕ} (length : 2≤t) :
    meanChance t ≤ t.choose 2*mean := by
  have bound:=sum_le_sum (s:=eligible) (fun z hz => chance_le (t:=t) (n:=z.1*z.2) (by
    obtain ⟨hp,hq,_⟩:=eligible_props hz
    exact (prime_props hp).2.2.one_lt.trans_le (Nat.le_mul_of_pos_right _ (prime_props hq).2.2.pos)) length)
  rw [←mul_sum] at bound
  rw [meanChance,mean,←mul_div_assoc]
  exact div_le_div_of_nonneg_right bound (by positivity)

theorem example_budget : meanChance (2^64) < 1/(2:ℚ)^3950 := by
  have b:=sample_mean (t:=2^64) (by decide)
  have k : ((2^64).choose 2 : ℚ)≤(2:ℚ)^127 := by
    exact_mod_cast (show (2^64).choose 2≤2^127 by rw [Nat.choose_two_right];decide +kernel)
  have pos : 0≤mean:=div_nonneg (sum_nonneg fun z _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have price:=b.trans (mul_le_mul_of_nonneg_right k pos)
  have h:=mul_lt_mul_of_pos_left population (by positivity : 0<(2:ℚ)^127)
  have eq : (2:ℚ)^127*(1/2^4077)=1/2^3950:=by norm_num
  exact price.trans_lt (h.trans_eq eq)

end PrimeFactors.CubicPowerCollisionSampling
