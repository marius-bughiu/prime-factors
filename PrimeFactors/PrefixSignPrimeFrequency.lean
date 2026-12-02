import PrimeFactors.JointDyadicPrimeFrequency
import PrimeFactors.RationalPrefixSignBalance
import PrimeFactors.QuarticLocalSquareCriterion

/-! # Frequency of the missing sign after observing a full dyadic grid

The data consist of the product modulo 128 and all Jacobi-prefix parities at
multiples of 1/64. A rule may condition on any event defined by those data.
The two prime intervals and endpoint assumptions are those of
`JointDyadicPrimeFrequency`. -/

namespace PrimeFactors.PrefixSignPrimeFrequency

open Finset JointDyadicPrimeFrequency LastGridPrimeFrequency
open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity
open private PrimeFactors.JointDyadicPrimeFrequency.unit PrimeFactors.JointDyadicPrimeFrequency.unit_val
  from PrimeFactors.JointDyadicPrimeFrequency
open private PrimeFactors.TripledDyadicPrefix.equal_low from PrimeFactors.TripledDyadicPrefix

set_option maxRecDepth 4096
set_option exponentiation.threshold 4096
attribute [local irreducible] population

abbrev Word := ℕ × (ℕ → ZMod 2)

/-- The measured product remainder and the parities of inclusive prefixes. -/
noncomputable def measured (N : ℕ) : Word :=
  (N%128,fun j=>(JacobiEighthParity.characterSum N (j*N/64):ZMod 2))

private noncomputable def floors (p q j : ℕ) : ZMod 2 :=
  (j*(p*q)/64 : ℕ) - (j*p/64 : ℕ) - (j*q/64 : ℕ) + (j/64 : ℕ)

private noncomputable def word (p q : ℕ) : Word := ((p*q)%128, floors p q)

/-- True means that the ordinary sum is 2 modulo 8, so orientation preserves its sign. -/
def positive (p q : ℕ) : Bool := decide ((p+q)%8=2)

/-- The missing sign is also the answer to whether −1 has a square root
modulo this product. -/
theorem positive_iff_square {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (gate : (p*q)%8=1) :
    positive p q=true ↔ IsSquare (-1 : ZMod (p*q)) := by
  have same:=PrimeFactors.TripledDyadicPrefix.equal_low p q gate
  have odd : Odd (p*q) := Nat.odd_iff.mpr (by omega)
  rw [QuarticLocalSquareCriterion.square_iff odd]
  simp only [positive,decide_eq_true_eq]
  constructor
  · intro s a ap divides
    rcases ap.dvd_mul.mp divides with hp|hq
    · have eq:=(Nat.prime_dvd_prime_iff_eq ap pp).mp hp; omega
    · have eq:=(Nat.prime_dvd_prime_iff_eq ap qp).mp hq; omega
  · intro support
    have low:=support p pp (dvd_mul_right ..)
    omega

private theorem reduce_word (p q : ℕ) : word p q=word (p%128) (q%128) := by
  have a : p≡p%128 [MOD 128] := (Nat.mod_modEq ..).symm
  have b : q≡q%128 [MOD 128] := (Nat.mod_modEq ..).symm
  apply Prod.ext
  · exact a.mul b
  funext j
  change floors p q j=floors (p%128) (q%128) j
  simp only [floors,PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (d:=64) (a.mul b) j,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (d:=64) a j,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit (d:=64) b j]

private theorem read_word {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    measured (p*q)=word (p%128) (q%128) := by
  rw [←reduce_word]
  exact Prod.ext rfl (funext fun j=>FiniteRationalPrefixAmbiguity.raw_four_floors pp qp ne j 64)

private noncomputable def reverseIndex (i : Fin 64) : Fin 64 := ⟨63-i.val,by omega⟩
private noncomputable def reflect (c : Cell) : Cell := (reverseIndex c.1,reverseIndex c.2)
private noncomputable def cellWord (c : Cell) := word (residue c.1) (residue c.2)
private def cellSign (c : Cell) := positive (residue c.1) (residue c.2)

private theorem involution : Function.Involutive reflect := by
  intro ⟨i,j⟩
  apply Prod.ext <;> apply Fin.ext <;> dsimp [reflect,reverseIndex] <;> omega

private theorem neg_residue (i : Fin 64) : residue i+residue (reverseIndex i)=128 := by
  dsimp [residue,reverseIndex]; omega

private theorem reflected_word (c : Cell) : cellWord (reflect c)=cellWord c := by
  have neg (i : Fin 64) : (residue (reverseIndex i) : ZMod 128)=-(residue i : ZMod 128) := by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,Nat.add_comm,neg_residue]; decide
  have units (i : Fin 64) : PrimeFactors.JointDyadicPrimeFrequency.unit (reverseIndex i)=
      -PrimeFactors.JointDyadicPrimeFrequency.unit i := by
    apply Units.ext
    simpa only [PrimeFactors.JointDyadicPrimeFrequency.unit,ZMod.coe_unitOfCoprime,Units.val_neg] using neg i
  apply Prod.ext
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    change ((residue (reverseIndex c.1)*residue (reverseIndex c.2):ℕ):ZMod 128)=
      ((residue c.1*residue c.2:ℕ):ZMod 128)
    simp only [Nat.cast_mul,neg,neg_mul_neg]
  · have eq:=RationalPrefixSignBalance.profile_neg
      (PrimeFactors.JointDyadicPrimeFrequency.unit c.1,PrimeFactors.JointDyadicPrimeFrequency.unit c.2)
    simp only [←units] at eq
    funext j
    have e:=congrFun (congrFun eq (⟨64,by decide,by decide⟩ : RationalPrefixSignBalance.Denominator 128)) j
    simpa only [RationalPrefixSignBalance.profile,PrimeFactors.JointDyadicPrimeFrequency.unit_val,
      cellWord,reflect,word,floors] using e

private theorem reflected_eligible (c : Cell) : reflect c∈eligible ↔ c∈eligible := by
  have eq:=congrArg Prod.fst (reflected_word c)
  change (residue (reflect c).1*residue (reflect c).2)%128=(residue c.1*residue c.2)%128 at eq
  simp only [eligible,mem_filter,mem_univ,true_and]
  omega

private theorem reflected_sign {c : Cell} (ok : c∈eligible) : cellSign (reflect c)= !cellSign c := by
  have g : (residue c.1*residue c.2)%8=1 := by simpa only [eligible,mem_filter,mem_univ,true_and] using ok
  have same:=PrimeFactors.TripledDyadicPrefix.equal_low _ _ g
  have odd : residue c.1%2=1 := by dsimp [residue]; omega
  have a:=neg_residue c.1; have b:=neg_residue c.2
  simp only [cellSign,reflect,positive]
  by_cases h : (residue c.1+residue c.2)%8=2
  · simp [h,show (residue (reverseIndex c.1)+residue (reverseIndex c.2))%8≠2 by omega]
  · simp [h,show (residue (reverseIndex c.1)+residue (reverseIndex c.2))%8=2 by omega]

open scoped Classical in
noncomputable def selected (keep : Word → Prop) : Finset Cell := eligible.filter fun c=>keep (cellWord c)
open scoped Classical in
noncomputable def correct (keep : Word → Prop) (guess : Word → Bool) : Finset Cell :=
  (selected keep).filter fun c=>guess (cellWord c)=cellSign c

/-- Conditioning on any part of the observed data preserves exact equality
between the number of correct and incorrect ordered residue cells. -/
theorem equal_cells (keep : Word → Prop) (guess : Word → Bool) :
    (correct keep guess).card=(selected keep\correct keep guess).card := by
  classical
  apply card_bijective reflect involution.bijective
  intro c
  simp only [correct,selected,mem_sdiff,mem_filter,reflected_word,reflected_eligible]
  by_cases ok : c∈eligible <;> by_cases k : keep (cellWord c) <;> simp [ok,k]
  rw [reflected_sign ok]
  cases guess (cellWord c) <;> cases cellSign c <;> decide

/-- Membership uses only the measured data for selection, and compares a
guess with the actual sign of the sum of the two primes. -/
theorem measured_event (keep : Word → Prop) (guess : Word → Bool) {p q : ℕ} :
    ((p,q)∈population (selected keep) ↔ (p,q)∈population eligible ∧ keep (measured (p*q))) ∧
    ((p,q)∈population (correct keep guess) ↔ (p,q)∈population (selected keep) ∧
      guess (measured (p*q))=positive p q) := by
  classical
  have actual (h : (p,q)∈population eligible) :=
    read_word (p:=p) (q:=q) ((JointDyadicPrimeFrequency.mem_sample (p:=p) (q:=q)).mp h).1 ((JointDyadicPrimeFrequency.mem_sample (p:=p) (q:=q)).mp h).2.1 (JointDyadicPrimeFrequency.full_size (C:=eligible) (p:=p) (q:=q) h).2.1.ne
  have a : (p,q)∈population (selected keep) ↔ (p,q)∈population eligible ∧ keep (measured (p*q)) := by
    exact (mem_filter_residues (p:=p) (q:=q) (C:=eligible) (fun u v=>keep (word u v))).trans
      (and_congr_right (fun h=>by rw [actual h]))
  refine ⟨a,?_⟩
  apply (mem_filter_residues (p:=p) (q:=q) (C:=selected keep) (fun u v=>guess (word u v)=positive u v)).trans
  apply and_congr_right
  intro h
  rw [actual (a.mp h).1]
  have sign : positive (p%128) (q%128)=positive p q := by unfold positive; congr 1; apply propext; omega
  rw [sign]

/-- Any guess of the sign succeeds on between 49.9039% and 50.0961% of
any nonempty observable selection in the two prime intervals. -/
theorem frequency {l r : ℝ} (left : Endpoints false l) (right : Endpoints true r)
    (keep : Word → Prop) (guess : Word → Bool) (nonempty : (selected keep).Nonempty) :
    let C:=population (correct keep guess)
    let T:=population (selected keep)
    0<T.card ∧ 0.499039<(C.card:ℝ)/T.card ∧ (C.card:ℝ)/T.card<0.500961 := by
  have sub : correct keep guess⊆selected keep := filter_subset ..
  obtain ⟨z,zp,split,good,bad⟩:=partition_estimates left right sub
  have cells:=equal_cells keep guess
  have n:=card_sdiff sub
  have nz:=card_pos.mpr nonempty
  have pc : 0<(correct keep guess).card := by omega
  rw [←cells] at bad
  have splitR:=congrArg (Nat.cast : ℕ→ℝ) split
  push_cast at splitR
  have scale : 0<((correct keep guess).card:ℝ)*z := mul_pos (by exact_mod_cast pc) zp
  have pos : 0<((population (selected keep)).card:ℝ) := by nlinarith only [good.1,bad.1,splitR,scale]
  dsimp only
  refine ⟨by exact_mod_cast pos,(lt_div_iff₀ pos).mpr ?_,(div_lt_iff₀ pos).mpr ?_⟩ <;>
    nlinarith only [good.1,good.2,bad.1,bad.2,splitR,scale]

/-- Two chosen products give the same entire word, including a nonzero
reading, but have opposite signs modulo 8. -/
theorem control : positive 29 109=true ∧ positive 227 19=false ∧
    measured 3161=measured 4313 ∧ (measured 3161).1=89 ∧ (measured 3161).2 2=1 := by
  refine ⟨by decide,by decide,?_,by decide,?_⟩
  · apply Prod.ext (show (measured 3161).1=(measured 4313).1 by decide)
    funext j
    exact FiniteRationalPrefixAmbiguity.reflected_profile (p:=29) (q:=109) (a:=227) (b:=19)
      (d:=64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) j
  · change (measured (29*109)).2 2=1
    rw [read_word (p:=29) (q:=109) (by decide) (by decide) (by decide)]
    decide +kernel

end PrimeFactors.PrefixSignPrimeFrequency
