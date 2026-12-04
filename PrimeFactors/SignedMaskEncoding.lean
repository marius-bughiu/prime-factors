import PrimeFactors.SignedDigitResidueRead

/-! A fixed mask of nonadjacent signed binary digits can be reconstructed
from the upper word of the input and the ternary digits on its selected
lower positions. The complete lower word is unnecessary. -/
namespace PrimeFactors.SignedMaskEncoding

open SignedBinaryWeight Finset

set_option exponentiation.threshold 4096

noncomputable def lowPositions (keep : ℕ → Bool) : Finset ℕ := (range 1024).filter (fun i => keep i=true)

abbrev Code (keep : ℕ → Bool) := Fin (2^1024+1) × (↥(lowPositions keep) → Fin 3)

noncomputable def selected (keep : ℕ → Bool) (n : ℕ) : ℤ :=
  value ((target n).filter fun x => keep x.1)

private noncomputable def highWord (xs : List Digit) : List Digit :=
  (xs.filter fun x => 1024≤x.1).map (fun x => (x.1-1024,x.2))

private noncomputable def highNat (n : ℕ) := (value (highWord (target n))).toNat

private noncomputable def trit : List Digit → ℕ → Fin 3
  | [], _ => 0
  | x::xs, i => if x.1=i then (if x.2 then 1 else 2) else trit xs i

private noncomputable def signedTrit (s : Fin 3) : ℤ := if s=1 then 1 else if s=2 then -1 else 0

/-- Upper integer and one ternary digit per selected lower position. -/
noncomputable def code (keep : ℕ → Bool) (n : ℕ) : Code keep :=
  (⟨highNat n%(2^1024+1),Nat.mod_lt _ (by positivity)⟩, fun i => trit (target n) i.val)

/-- The upper integer anchors a width-2^1024 error interval on each side. -/
def center (keep : ℕ → Bool) (c : Code keep) : ℤ := (2:ℤ)^1024*(c.1.val:ℤ)

/-- The high component's nonadjacent digits are uniquely decoded from an
ordinary natural number. Its selected digits are shifted back by 1024. -/
noncomputable def decode (keep : ℕ → Bool) (c : Code keep) : ℤ :=
  (∑ i : ↥(lowPositions keep), signedTrit (c.2 i)*2^i.val) +
    (2:ℤ)^1024*value ((target c.1.val).filter fun x => keep (1024+x.1))

theorem code_size (keep : ℕ → Bool) (few : (lowPositions keep).card≤512) :
    Fintype.card (Code keep)≤(2^1024+1)*3^512 := by
  simp only [Code,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) few)

theorem small_side (keep : ℕ → Bool) :
    (lowPositions keep).card≤512 ∨ (lowPositions fun i => !keep i).card≤512 := by
  have sum := Finset.filter_card_add_filter_neg_card_eq_card (s:=range 1024) (fun i => keep i=true)
  simp [lowPositions] at sum ⊢
  omega

private theorem complementary (f : Nat → Bool) (xs : List Digit) :
    value (xs.filter (fun a => !f a.1)) + value (xs.filter (fun a => f a.1))=value xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    cases h : f x.1 <;> simp [List.filter_cons,h,value] at ih ⊢ <;> omega

theorem selected_complement (keep : ℕ → Bool) (n : ℕ) :
    selected (fun i => !keep i) n = (n:ℤ)-selected keep n := by
  have eq := complementary keep (target n)
  rw [(target_spec n).1] at eq
  exact eq_sub_iff_add_eq.mpr eq

private theorem top {n : ℕ} (width : n<2^2048) : ∀ a∈target n, a.1≤2048 := by
  apply SignedDigitResidueRead.coefficient_height (target_spec n).2.2.1
  rw [(target_spec n).1,abs_of_nonneg (Int.natCast_nonneg n)]
  exact_mod_cast width.le

theorem selected_congr {f g : ℕ → Bool} {n : ℕ} (width : n<2^2048)
    (eq : ∀ i≤2048, f i=g i) : selected f n=selected g n := by
  unfold selected
  congr 1
  apply List.filter_congr
  exact fun a ha => eq a.1 (top width a ha)

theorem selected_bound (keep : ℕ → Bool) {n : ℕ} (width : n<2^2048) :
    |selected keep n|<(2:ℤ)^2049 := by
  apply SignedFourDigitWindow.abs_value_lt
  · exact ((target_spec n).2.2.1.filter _).imp (by intro a b gap; omega)
  · intro a ha
    exact Nat.lt_succ_of_le (top width a (List.mem_filter.mp ha).1)

private theorem ordered_high (xs : List Digit) (ordered : xs.Pairwise (fun a b => a.1+2≤b.1)) :
    (highWord xs).Pairwise (fun a b => a.1+2≤b.1) := by
  apply List.pairwise_map.mpr
  apply (ordered.filter _).imp_of_mem
  intro a b ha hb gap
  have ah : 1024≤a.1 := of_decide_eq_true (List.mem_filter.mp ha).2
  have bh : 1024≤b.1 := of_decide_eq_true (List.mem_filter.mp hb).2
  dsimp only
  omega

private theorem split_value (keep : ℕ → Bool) (xs : List Digit) :
    value (xs.filter (fun x => keep x.1)) =
      value (xs.filter (fun x => decide (x.1∈lowPositions keep))) +
      (2:ℤ)^1024 * value ((highWord xs).filter (fun x => keep (1024+x.1))) := by
  induction xs with
  | nil => simp [value,highWord]
  | cons x xs ih =>
    by_cases h : x.1<1024
    · have h' : ¬1024≤x.1 := by omega
      cases hl : keep x.1 <;>
        simp [lowPositions,h,h',hl,List.filter_cons,highWord,value] at ih ⊢ <;> omega
    · have h' : 1024≤x.1 := by omega
      have total : 1024+(x.1-1024)=x.1 := by omega
      have restore : (2:ℤ)^1024*term (x.1-1024,x.2)=term x := by
        unfold term
        rw [mul_left_comm,←pow_add,total]
      cases hl : keep x.1 <;>
        simp [lowPositions,h,h',total,hl,List.filter_cons,highWord,value,mul_add] at ih ⊢ <;> omega

private theorem anchor (n : ℕ) :
    |(n:ℤ)-(2:ℤ)^1024*value (highWord (target n))|<(2:ℤ)^1024 := by
  have eq := split_value (fun _ => true) (target n)
  simp only [List.filter_true,(target_spec n).1] at eq
  have small : |value ((target n).filter fun x => decide (x.1∈lowPositions (fun _ => true)))|<(2:ℤ)^1024 := by
    apply SignedFourDigitWindow.abs_value_lt
    · exact ((target_spec n).2.2.1.filter _).imp (by intro a b gap; omega)
    · intro a ha
      simpa [lowPositions] using (List.mem_filter.mp ha).2
  rwa [show (n:ℤ)-(2:ℤ)^1024*value (highWord (target n)) =
      value ((target n).filter fun x => decide (x.1∈lowPositions (fun _ => true))) by omega]

private theorem high_bounds {n : ℕ} (width : n<2^2048) :
    0≤value (highWord (target n)) ∧ value (highWord (target n))≤(2:ℤ)^1024 := by
  obtain ⟨lo,hi⟩ := abs_lt.mp (anchor n)
  have lower : (0:ℤ)≤n := Int.natCast_nonneg _
  have upper : (n:ℤ)<(2:ℤ)^1024*(2:ℤ)^1024 := by
    rw [←pow_add]
    exact_mod_cast width
  constructor <;> omega

private theorem high_eq {n : ℕ} (width : n<2^2048) :
    (highNat n:ℤ)=value (highWord (target n)) := Int.toNat_of_nonneg (high_bounds width).1

private theorem code_head (keep : ℕ → Bool) {n : ℕ} (width : n<2^2048) :
    (code keep n).1.val=highNat n := by
  have small : highNat n≤2^1024 := by
    exact_mod_cast (high_eq width ▸ (high_bounds width).2 : (highNat n:ℤ)≤(2:ℤ)^1024)
  exact Nat.mod_eq_of_lt (by omega)

theorem near_center (keep : ℕ → Bool) {n : ℕ} (width : n<2^2048) :
    |(n:ℤ)-center keep (code keep n)|<(2:ℤ)^1024 := by
  rw [center,code_head keep width,high_eq width]
  exact anchor n

private theorem trit_present (xs : List Digit) {i : ℕ} (hit : trit xs i≠0) :
    ∃ x∈xs, x.1=i := by
  induction xs with
  | nil => exact False.elim (hit rfl)
  | cons x xs ih =>
    by_cases atHead : x.1=i
    · exact ⟨x,List.mem_cons_self,atHead⟩
    · obtain ⟨y,hy,eq⟩ := ih (by simpa [trit,atHead] using hit)
      exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

/-- A nonzero low code digit occurs at that exact position in the canonical word. -/
theorem code_nonzero (keep : ℕ → Bool) (n : ℕ) (i : ↥(lowPositions keep))
    (hit : (code keep n).2 i≠0) : ∃ x∈target n, x.1=i.val := trit_present _ hit

private theorem trit_absent (xs : List Digit) (i : ℕ) (h : i∉xs.map Prod.fst) :
    trit xs i=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [trit,Ne.symm h.1,ih h.2]

private theorem lower_sum (P : Finset ℕ) (xs : List Digit) (distinct : (xs.map Prod.fst).Nodup) :
    (∑ i∈P, signedTrit (trit xs i)*(2:ℤ)^i) =
      value (xs.filter fun x => decide (x.1∈P)) := by
  induction xs with
  | nil => simp [trit,signedTrit,value]
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have step (i : ℕ) :
        signedTrit (trit (x::xs) i)*(2:ℤ)^i =
          (if i=x.1 then term x else 0)+signedTrit (trit xs i)*2^i := by
      by_cases eq : i=x.1
      · subst i
        cases h : x.2 <;> simp [trit,term,sign,signedTrit,h,trit_absent _ _ absent]
      · simp [trit,eq,Ne.symm eq]
    simp_rw [step]
    rw [Finset.sum_add_distrib,ih tail]
    by_cases inside : x.1∈P <;> simp [inside,List.filter_cons,value]

theorem selected_eq_decode (keep : ℕ → Bool) {n : ℕ} (width : n<2^2048) :
    selected keep n=decode keep (code keep n) := by
  have high := SignedDigitResidueRead.target_of_separated (highWord (target n))
    (ordered_high _ (target_spec n).2.2.1) (high_eq width).symm
  rw [selected,split_value,decode,code_head keep width,high]
  apply congrArg (fun z : ℤ => z+(2:ℤ)^1024*value ((highWord (target n)).filter (fun x => keep (1024+x.1))))
  change _=∑ i : ↥(lowPositions keep), signedTrit (trit (target n) i.val)*(2:ℤ)^i.val
  rw [Finset.sum_coe_sort (lowPositions keep) (fun i : ℕ => signedTrit (trit (target n) i)*(2:ℤ)^i)]
  exact (lower_sum _ _ (target_distinct n)).symm

end PrimeFactors.SignedMaskEncoding
