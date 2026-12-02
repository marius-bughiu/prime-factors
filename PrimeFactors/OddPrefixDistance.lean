import PrimeFactors.OddPrefixShortSteps
import PrimeFactors.OddPrefixDifferenceRuns

/-! # A growing distance between half-grid parity words at odd primes -/

namespace PrimeFactors.OddPrefixDistance
open Finset OddPrefixShiftKernel OddPrefixDifferenceRuns
open private PrimeFactors.OddPrefixShiftKernel.diff_column PrimeFactors.OddPrefixShiftKernel.diff
  PrimeFactors.OddPrefixShiftKernel.atom from PrimeFactors.OddPrefixShiftKernel
open private PrimeFactors.OddPrimePrefixRecovery.opposite from PrimeFactors.OddPrimePrefixRecovery

private theorem congr_interval (s : List ℕ) (f g : ℕ → Bit) (j : ℕ)
    (same : ∀ i, j ≤ i → i ≤ j+s.sum → f i = g i) :
    differences s f j = differences s g j := by
  induction s generalizing j with
  | nil => exact same j (by omega) (by simp)
  | cons a s ih =>
    simp only [differences,List.sum_cons] at *
    rw [ih (j+a) (fun i l r=>same i (by omega) (by omega)), ih j (fun i l r=>same i l (by omega))]

private theorem differences_add (s : List ℕ) (f g : ℕ → Bit) (j : ℕ) :
    differences s (fun k=>f k+g k) j = differences s f j+differences s g j := by
  induction s generalizing j with
  | nil => rfl
  | cons a s ih => simp only [differences,ih]; abel

private theorem perm {s t : List ℕ} (p : s.Perm t) (f : ℕ → Bit) (j : ℕ) :
    differences s f j = differences t f j := by
  induction p generalizing j with
  | nil => rfl
  | cons a p ih => simp only [differences,ih]
  | swap a b s => simp only [differences]; rw [show j+a+b = j+b+a by omega]; abel
  | trans p q hp hq => exact (hp j).trans (hq j)

private theorem push (s : List ℕ) (a : ℕ) (f : ℕ → Bit) (j : ℕ) :
    differences (s++[a]) f j = differences s (fun k=>f (k+a)+f k) j := by
  induction s generalizing j with
  | nil => rfl
  | cons b s ih => simp only [List.cons_append,differences,ih]

private theorem const (s : List ℕ) (j : ℕ) :
    differences s (fun _=>1) j = (if s=[] then 1 else 0) := by
  induction s generalizing j with
  | nil => rfl
  | cons a s ih => simp [differences, ih, CharTwo.add_self_eq_zero]

private theorem annihilate (s : List ℕ) (a : ℕ) (ha : a ∈ s) (len : 2 ≤ s.length)
    (f : ℕ → Bit) {l j : ℕ} (lo : 0 < j) (hi : j+s.sum < l)
    (step : ∀ k, 0 < k → k+a < l → f (k+a)+f k = 1) : differences s f j = 0 := by
  let t:=s.erase a
  have pm : s.Perm (t++[a]) := (List.perm_cons_erase ha).trans (List.perm_append_singleton a t).symm
  have width:=pm.sum_eq
  simp only [List.sum_append,List.sum_singleton] at width
  have ne : t≠[] := by
    intro e
    have length:=pm.length_eq
    simp [e] at length
    omega
  rw [perm pm,push,congr_interval t _ (fun _=>1) j (fun i il ir=>step i (by omega) (by omega)),const,if_neg ne]

private theorem step_column {l : ℕ} [NeZero l] (lo : Odd l) (a : (ZMod l)ˣ) (s : ℕ)
    (sign : (a⁻¹ : (ZMod l)ˣ).val = (s : ZMod l) ∨ (a⁻¹ : (ZMod l)ˣ).val= -(s : ZMod l))
    (k : ℕ) (kp : 0 < k) (ks : k+s < l) :
    column a ((k+s : ℕ) : ZMod l)+column a (k : ZMod l)=1 := by
  have nz (i : ℕ) (ip : 0 < i) (il : i < l) : (i : ZMod l)≠0 := by
    intro z
    have v:=congrArg ZMod.val z
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt il,Nat.ne_of_gt ip] at v
  rcases sign with plus|minus
  · have eq:=congrFun (PrimeFactors.OddPrefixShiftKernel.diff_column lo a) (↑(k+s : ℕ) : ZMod l)
    rw [show PrimeFactors.OddPrefixShiftKernel.atom 0 ((k+s : ℕ) : ZMod l)=0 from if_neg (nz _ (by omega) ks),add_zero] at eq
    rw [add_comm]
    simpa only [PrimeFactors.OddPrefixShiftKernel.diff,plus,Nat.cast_add,add_sub_cancel_right] using eq
  · have eq:=congrFun (PrimeFactors.OddPrefixShiftKernel.diff_column lo a) (k : ZMod l)
    rw [show PrimeFactors.OddPrefixShiftKernel.atom 0 (k : ZMod l)=0 by simp [PrimeFactors.OddPrefixShiftKernel.atom,nz k kp (by omega)],add_zero] at eq
    simpa only [PrimeFactors.OddPrefixShiftKernel.diff,minus,sub_neg_eq_add,Nat.cast_add] using eq

/-- Four steps annihilate the four-column discrepancy on the interior;
their total width determines the exposed first and last sites. -/
theorem recurrence {l : ℕ} [NeZero l] (lo : Odd l) (a : Fin 4 → (ZMod l)ˣ)
    (s : Fin 4 → ℕ) (sign : ∀i, (a i)⁻¹.val = (s i : ZMod l) ∨ (a i)⁻¹.val= -(s i : ZMod l))
    (j : ℕ) (jp : 0 < j) (hi : j+(s 0+s 1+s 2+s 3)<l) :
    differences [s 0,s 1,s 2,s 3]
      (fun k=>column (a 0) k+column (a 1) k+column (a 2) k+column (a 3) k) j = 0 := by
  let steps:=[s 0,s 1,s 2,s 3]
  have zero (i : Fin 4) : differences steps (fun k=>column (a i) k) j = 0 := by
    apply annihilate steps (s i) (by fin_cases i <;> simp [steps]) (by simp [steps]) _ jp
      (by simpa [steps,add_assoc] using hi)
    exact step_column lo (a i) _ (sign i)
  change differences steps _ j = 0
  rw [differences_add,differences_add,differences_add,zero 0,zero 1,zero 2,zero 3]
  simp

/-- The discrepancy between the words of the first and last two residues. -/
noncomputable def discrepancy {l : ℕ} (a : Fin 4 → (ZMod l)ˣ) (j : ZMod l) : Bit :=
  column (a 0) j+column (a 1) j+column (a 2) j+column (a 3) j

private theorem scale {l : ℕ} (a : Fin 4 → (ZMod l)ˣ) (h : (ZMod l)ˣ) (j : ZMod l) :
    discrepancy (fun i=>a i*h) j = discrepancy a (j*h.val) := by
  simp only [discrepancy,column,Units.val_mul]
  simp only [mul_assoc,mul_comm (h:ZMod l)]

private theorem even_word {l : ℕ} [NeZero l] (lo : Odd l) (a : Fin 4 → (ZMod l)ˣ) (j : ZMod l) :
    discrepancy a (-j) = discrepancy a j := by
  by_cases z : j = 0
  · simp [z]
  simp only [discrepancy,PrimeFactors.OddPrimePrefixRecovery.opposite lo _ z]
  linear_combination (norm := (ring_nf; rfl))

private def folded {l : ℕ} (j : ZMod l) := min j.val (-j).val

private theorem fold_spec {l : ℕ} [NeZero l] {j : ZMod l} (nz : j ≠ 0) :
    0 < folded j ∧ folded j ≤ l/2 ∧ ((folded j : ZMod l)=j ∨ (folded j : ZMod l)= -j) := by
  haveI : NeZero j := ⟨nz⟩
  have small := j.val_lt
  have pos : 0 < j.val := Nat.pos_of_ne_zero (fun e=>nz ((ZMod.val_eq_zero _).mp e))
  have neg := ZMod.val_neg_of_ne_zero j
  by_cases low : j.val ≤ (-j).val
  · simp only [folded,min_eq_left low,ZMod.natCast_zmod_val,true_or,and_true]
    omega
  · simp only [folded,min_eq_right (by omega : (-j).val ≤ j.val),ZMod.natCast_zmod_val,or_true,and_true]
    omega

private theorem same_sign {l : ℕ} [NeZero l] {a b : ℕ} (ap : 0 < a) (bp : 0 < b)
    (ah : a ≤ l/2) (bh : b ≤ l/2) (odd : Odd l)
    (eq : (a : ZMod l)=(b : ZMod l) ∨ (a : ZMod l)= -(b : ZMod l)) : a = b := by
  rcases eq with eq|eq
  · have :=congrArg ZMod.val eq
    simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a < l),Nat.mod_eq_of_lt (by omega : b < l)] using this
  · have zero : ((a+b : ℕ) : ZMod l)=0 := by rw [Nat.cast_add,eq,neg_add_cancel]
    obtain ⟨r,rr⟩:=odd
    have less : a+b < l := by omega
    have z := congrArg ZMod.val zero
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt less,ZMod.val_zero] at z
    omega

/-- If the complete word is nonzero, at least `t` distinct sites disagree
on the positive half-grid for every `(8*t)^4 < l`. -/
theorem weight {l t : ℕ} [Fact l.Prime] (lo : Odd l) (room : (8*t)^4 < l)
    (a : Fin 4 → (ZMod l)ˣ) (nz : ∃j, discrepancy a j ≠ 0) :
    t ≤ ((Icc 1 (l/2)).filter (fun j : ℕ=>discrepancy a j ≠ 0)).card := by
  classical
  by_cases tz : t = 0
  · simp [tz]
  obtain ⟨h,s,short⟩ := OddPrefixShortSteps.four (by omega : 0 < 8*t) room (fun i=>(a i)⁻¹)
  let A (i : Fin 4) := a i*h⁻¹
  let steps := [s 0,s 1,s 2,s 3]
  let w := steps.sum
  let f (k : ℕ) := discrepancy A (k:ZMod l)
  have fscale (k : ℕ) : f k = discrepancy a ((k:ZMod l)*(h⁻¹ : (ZMod l)ˣ).val) := scale a h⁻¹ _
  have law (j : ℕ) (jp : 0 < j) (jb : j+w < l) : differences steps f j = 0 := by
    apply recurrence lo A s _ j jp
    · simpa [w,steps,add_assoc] using jb
    · intro i
      simpa only [A,mul_inv_rev,inv_inv,Units.val_mul] using (short i).2.2
  obtain ⟨z,hz⟩:=nz
  let y:=z*h.val
  have fy : f y.val ≠ 0 := by
    rw [fscale,ZMod.natCast_zmod_val]
    simpa only [y,mul_assoc,Units.mul_inv,mul_one] using hz
  have yp : 0 < y.val := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero] at fy
    simp [f,discrepancy,column] at fy
  have positive : ∀u ∈ steps, 0 < u := by
    intro u hu
    simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> exact (short _).1
  let cap:=(l-1)/(8*t)
  have wc : w ≤ 4*cap := by
    have h0:=(short 0).2.1
    have h1:=(short 1).2.1
    have h2:=(short 2).2.1
    have h3:=(short 3).2.1
    simp only [w,steps,List.sum_cons,List.sum_nil,add_zero,cap]
    omega
  have fit : t*w ≤ l/2 := by
    have m:=Nat.mul_le_mul_left t wc
    have d:=Nat.mul_div_le (l-1) (8*t)
    change 8*t*cap ≤ l-1 at d
    nlinarith only [m,d,Nat.mod_add_div l 2,Nat.mod_lt l (by decide : 0 < 2),Nat.sub_le l 1]
  have hits (i : Fin t) : ∃x, 1+i.val*w ≤ x ∧ x < 1+(i.val+1)*w ∧ f x ≠ 0 := by
    have iv:=Nat.mul_le_mul_right w (show i.val+1≤t from i.isLt)
    have b : 1+i.val*w+w ≤ l := by
      rw [Nat.add_mul,Nat.one_mul] at iv
      omega
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
      OddPrefixDifferenceRuns.hit steps positive f law ⟨y.val,yp,y.val_lt,fy⟩
        (start:=1+i.val*w) (by omega) b
  choose x hx using hits
  have bounds (i : Fin t) : 0 < x i ∧ x i ≤ l/2 := by
    have iv:=Nat.mul_le_mul_right w (show i.val+1≤t from i.isLt)
    obtain ⟨low,high,_⟩:=hx i
    omega
  let g (i : Fin t) := (x i : ZMod l)*(h⁻¹ : (ZMod l)ˣ).val
  have gn (i : Fin t) : g i ≠ 0 := by
    intro e
    have zf:=(hx i).2.2
    rw [fscale] at zf
    change discrepancy a (g i)≠0 at zf
    simp [e,discrepancy,column] at zf
  have inSet (i : Fin t) : folded (g i) ∈ (Icc 1 (l/2)).filter (fun j : ℕ=>discrepancy a j ≠ 0) := by
    obtain ⟨gp,gl,gs⟩:=fold_spec (gn i)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨gp,gl⟩,?_⟩
    have zf:=(hx i).2.2
    rw [fscale] at zf
    change discrepancy a (g i)≠0 at zf
    rcases gs with gs|gs
    · rwa [gs]
    · rwa [gs,even_word lo]
  have gi {i j : Fin t} (eq : folded (g i)=folded (g j)) : i = j := by
    have ga:=(fold_spec (gn i)).2.2
    have gb:=(fold_spec (gn j)).2.2
    rw [eq] at ga
    have raw : g i = g j ∨ g i= -g j := by
      rcases ga with ga|ga <;> rcases gb with gb|gb
      · exact Or.inl (ga.symm.trans gb)
      · exact Or.inr (ga.symm.trans gb)
      · exact Or.inr (by rw [←gb,ga,neg_neg])
      · exact Or.inl (neg_injective (ga.symm.trans gb))
    have xi : x i = x j := by
      apply same_sign (bounds i).1 (bounds j).1 (bounds i).2 (bounds j).2 lo
      rcases raw with eq|eq
      · exact Or.inl (mul_right_cancel₀ (h⁻¹).ne_zero eq)
      · exact Or.inr (mul_right_cancel₀ (h⁻¹).ne_zero (by simpa only [neg_mul] using eq))
    apply Fin.ext
    have order (r z : Fin t) (lt : r < z) : x r < x z := by
      have m:=Nat.mul_le_mul_right w (show r.val+1 ≤ z.val from lt)
      have hr:=(hx r).2.1
      have hz:=(hx z).1
      omega
    rcases lt_trichotomy i j with ij|ij|ij
    · exact (Nat.ne_of_lt (order _ _ ij) xi).elim
    · exact congrArg Fin.val ij
    · exact (Nat.ne_of_lt (order _ _ ij) xi.symm).elim
  have total:=Finset.card_le_card_of_injOn (s:=(univ : Finset (Fin t))) (fun i=>folded (g i))
    (fun i _=>inSet i) (fun _ _ _ _ eq=>gi eq)
  simpa using total

/-- Two inequivalent residue pairs with equal product have growing distance. -/
theorem fixed_product {l t : ℕ} [Fact l.Prime] (lo : Odd l) (room : (8*t)^4 < l)
    (a b c e : (ZMod l)ˣ) (prod : a*b = c*e) (distinct : ¬Equivalent a b c e) :
    t ≤ ((Icc 1 (l/2)).filter (fun j : ℕ=>column a j+column b j ≠ column c j+column e j)).card := by
  classical
  let v : Fin 4 → (ZMod l)ˣ := ![a,b,c,e]
  have dk (j : ZMod l) : discrepancy v j = 0 ↔ column a j+column b j = column c j+column e j := by
    change column a j+column b j+column c j+column e j = 0 ↔ _
    rw [add_assoc (column a j+column b j),add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  have nz : ∃j,discrepancy v j ≠ 0 := by
    by_contra! same
    exact distinct (OddPrimePrefixRecovery.units lo a b c e prod (fun j=>(dk j).mp (same j)))
  simpa only [ne_eq,dk] using weight lo room v nz

open private PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit from PrimeFactors.FiniteRationalPrefixAmbiguity

/-- At fixed public product residue modulo twice the denominator, the same
lower bound counts the actual inclusive Jacobi-prefix parity disagreements. -/
theorem measured {l t p q c e : ℕ} [Fact l.Prime] (lo : Odd l) (room : (8*t)^4 < l)
    (pp : p.Prime) (qp : q.Prime) (cp : c.Prime) (ep : e.Prime) (pq : p≠q) (ce : c≠e)
    (po : Odd p) (qo : Odd q) (co : Odd c) (eo : Odd e)
    (pc : p.Coprime l) (qc : q.Coprime l) (cc : c.Coprime l) (ec : e.Coprime l)
    (prod : p*q ≡ c*e [MOD l*2]) (distinct : ¬Equivalent
      (ZMod.unitOfCoprime p pc) (ZMod.unitOfCoprime q qc)
      (ZMod.unitOfCoprime c cc) (ZMod.unitOfCoprime e ec)) :
    t ≤ ((Icc 1 (l/2)).filter (fun j : ℕ=>
      (JacobiEighthParity.characterSum (p*q) (j*(p*q)/l):Bit) ≠
      (JacobiEighthParity.characterSum (c*e) (j*(c*e)/l):Bit))).card := by
  classical
  have product : ZMod.unitOfCoprime p pc*ZMod.unitOfCoprime q qc =
      ZMod.unitOfCoprime c cc*ZMod.unitOfCoprime e ec := by
    apply Units.ext
    simp only [Units.val_mul,ZMod.coe_unitOfCoprime,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr (prod.of_dvd (dvd_mul_right l 2))
  refine (fixed_product lo room _ _ _ _ product distinct).trans (card_le_card ?_)
  intro j hj
  obtain ⟨ji,dis⟩:=mem_filter.mp hj
  refine mem_filter.mpr ⟨ji,fun eq=>dis ?_⟩
  rw [FiniteRationalPrefixAmbiguity.raw_four_floors pp qp pq,
    FiniteRationalPrefixAmbiguity.raw_four_floors cp ep ce,
    PrimeFactors.FiniteRationalPrefixAmbiguity.floor_bit prod j] at eq
  linear_combination eq + OddPrimePrefixRecovery.floor_column lo po pc j +
    OddPrimePrefixRecovery.floor_column lo qo qc j - OddPrimePrefixRecovery.floor_column lo co cc j -
    OddPrimePrefixRecovery.floor_column lo eo ec j

end PrimeFactors.OddPrefixDistance
