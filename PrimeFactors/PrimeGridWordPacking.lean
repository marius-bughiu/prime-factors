import PrimeFactors.PairedGridEncoding

/-! # Storage when low digits of two grid words are constrained

Splitting off the low bit in each of the first R coordinates makes the
possible low-bit patterns a separate finite parameter. The remaining
coordinate counts are independent of the allowed pattern. -/

namespace PrimeFactors.PrimeGridWordPacking

open EvenMomentNewtonReadings EvenMomentFactorialBounds PairedGridEncoding

abbrev Upper (k R : ℕ) := Code k 7 (fun i => bits 4 i + if i<R then 1 else 0)
abbrev High (R : ℕ) := Upper 30 R × Upper 31 R
abbrev Pattern (R : ℕ) := (Fin R → Fin 2) × (Fin R → Fin 2)

private theorem width (i : Fin 7) : bits 4 i < 30 := by
  simp only [bits,DifferenceLane.factorial_bits]
  fin_cases i <;> norm_num [Nat.digits_of_two_le_of_pos]

noncomputable def upper {k : ℕ} (large : 30≤k) (R : ℕ) (w : Words k) : Upper k R := fun i =>
  if hi : i.val<R then
    ⟨(w i).val/2,by
      have h := (w i).isLt
      have lt := (width i).trans_le large
      simp only [if_pos hi]
      have eq : k-bits 4 i = (k-(bits 4 i+1))+1 := by omega
      have h2 := lt_of_lt_of_eq h (show (2:ℕ)^(k-bits 4 i)=2^(k-(bits 4 i+1))*2 by rw [eq,pow_succ])
      omega⟩
  else ⟨(w i).val,by simpa only [if_neg hi,add_zero] using (w i).isLt⟩

noncomputable def low {k R : ℕ} (le : R≤7) (w : Words k) (i : Fin R) : Fin 2 :=
  ⟨(w (i.castLE le)).val%2,Nat.mod_lt _ (by decide)⟩

noncomputable def high (R : ℕ) (w : Word) : High R := (upper (by decide) R w.1,upper (by decide) R w.2)

noncomputable def pattern {R : ℕ} (le : R≤7) (w : Word) : Pattern R := (low le w.1,low le w.2)

private theorem unique {k R : ℕ} (large : 30≤k) (le : R≤7) {w v : Words k}
    (same : upper large R w=upper large R v) (par : low le w=low le v) : w=v := by
  funext i
  apply Fin.ext
  have h := congrArg Fin.val (congrFun same i)
  by_cases small : i.val<R
  · have bit := congrArg Fin.val (congrFun par (⟨i.val,small⟩:Fin R))
    change (w i).val%2=(v i).val%2 at bit
    simp only [upper,dif_pos small] at h
    omega
  · simpa only [upper,dif_neg small] using h

/-- The stored high parts and the chosen pattern recover the original word. -/
theorem split_injective {R : ℕ} (le : R≤7) :
    Function.Injective (fun w : Word => (pattern le w,high R w)) := by
  intro w v same
  exact Prod.ext (unique (by decide) le (congrArg (fun x => x.2.1) same)
    (congrArg (fun x => x.1.1) same)) (unique (by decide) le
    (congrArg (fun x => x.2.2) same) (congrArg (fun x => x.1.2) same))

/-- An allowed menu of low-bit patterns costs only its own cardinality. -/
theorem menu_bound {R : ℕ} (le : R≤7) (menu : Finset (Pattern R)) :
    Fintype.card {w : Word // pattern le w∈menu} ≤ menu.card*Fintype.card (High R) := by
  let f (w : {w : Word // pattern le w∈menu}) : (↑menu : Type) × High R :=
    (⟨pattern le w,w.property⟩,high R w)
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    apply split_injective le
    have a : pattern le x.val=pattern le y.val := congrArg (fun u : (↑menu : Type) × High R => u.1.val) eq
    have b : high R x.val=high R y.val := congrArg (fun u : (↑menu : Type) × High R => u.2) eq
    exact Prod.ext a b
  simpa using Fintype.card_le_of_injective f inj

/-- Two separated digits on each branch leave 231 free bits. Separating
all seven leading digits on each branch leaves 221. -/
theorem remaining : Fintype.card (High 2)=2^231 ∧ Fintype.card (High 7)=2^221 := by
  constructor <;> rw [Fintype.card_prod,code_card,code_card] <;>
    norm_num [Finset.sum_range_succ,bits,DifferenceLane.factorial_bits,Nat.digits_of_two_le_of_pos]

end PrimeFactors.PrimeGridWordPacking
