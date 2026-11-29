import PrimeFactors.DyadicParityLaneCollapse
import PrimeFactors.HigherGridParityDefinitions
import PrimeFactors.EvenMomentFactorialBounds
import Mathlib.Data.Nat.Choose.Lucas

/-! # The higher scaled grid digits use only five or six factor bits

Lucas reduction makes the grid weight periodic with period at most 64.
Opposite lanes have the same weight. The floor sums on the long dyadic
period therefore reduce to floor quotients on the small period. -/

namespace PrimeFactors.HigherGridParityResidues

open Finset EvenMomentFactorialBounds DyadicParityLaneCollapse

private theorem choose_period (s n r : ℕ) (small : r<2^s) :
    n.choose r ≡ (n%2^s).choose r [MOD 2] := by
  induction s generalizing n r with
  | zero =>
    have eq : r=0 := by simpa using small
    simp [eq,Nat.ModEq]
  | succ s ih =>
    have step (x : ℕ) := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=x) (k:=r)
    apply (step n).trans
    apply Nat.ModEq.trans _ (step _).symm
    rw [pow_succ' 2 s,Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),Nat.mod_mul_right_div_self]
    exact Nat.ModEq.mul_left _ (ih (n/2) (r/2) (by rw [pow_succ'] at small; omega))

private def flag (a r x : ℕ) : ℕ :=
  if x^2%16=a ∧ Odd ((x^2%128/16).choose r) then 1 else 0

private theorem actual_flag {a r N i : ℕ} (hr : r<8) : gate a r N i=flag a r (N*i) := by
  unfold gate flag
  by_cases hit : (N*i)^2%16=a
  · have approx := choose_period 3 (((N*i)^2-a)/16) r (by omega)
    have same : (((N*i)^2-a)/16)%8=(N*i)^2%128/16 := by omega
    rw [show 2^3=8 by decide,same] at approx
    have odds : Odd ((((N*i)^2-a)/16).choose r) ↔ Odd (((N*i)^2%128/16).choose r) := by
      simp only [Nat.odd_iff]
      change _%2=_%2 at approx
      omega
    simp only [hit, true_and, odds]
  · simp [hit]

private theorem flag_reduce128 (a r x : ℕ) : flag a r x=flag a r (x%128) := by
  have h := (Nat.mod_modEq x 128).pow 2
  have h16 := h.of_dvd (by decide : 16∣128)
  change (x%128)^2%128=x^2%128 at h
  change (x%128)^2%16=x^2%16 at h16
  unfold flag
  rw [h,h16]

private theorem finite_flags :
    ∀ r : Fin 8, ∀ a : Bool, ∀ t : Fin 128,
    let A := if a then 1 else 9
    let L := width r
    flag A r t=flag A r (t.val%L) ∧ flag A r (L-(t.val%L))=flag A r t ∧
      (Even t.val → flag A r t=0) := by decide +kernel

private theorem width_dvd (r : ℕ) : width r ∣ 128 := by unfold width; split_ifs <;> decide

private theorem flag_reduced {a r : ℕ} (kind : a=1 ∨ a=9) (hr : r<8) (x : ℕ) :
    flag a r x=flag a r (x%width r) ∧ flag a r (width r-(x%width r))=flag a r x ∧
      (Even x → flag a r x=0) := by
  let z : Fin 128 := ⟨x%128,Nat.mod_lt _ (by decide)⟩
  have inst : flag a r z=flag a r (z.val%width r) ∧ flag a r (width r-(z.val%width r))=flag a r z ∧
      (Even z.val → flag a r z=0) := by
    rcases kind with rfl|rfl
    · exact finite_flags ⟨r,hr⟩ true z
    · exact finite_flags ⟨r,hr⟩ false z
  dsimp only [z] at inst
  rw [Nat.mod_mod_of_dvd _ (width_dvd r),←flag_reduce128] at inst
  exact ⟨inst.1,inst.2.1,fun e => inst.2.2 ((Nat.even_iff.mpr (by
    rw [Nat.mod_mod_of_dvd x (by decide : 2∣128)]; exact Nat.even_iff.mp e)))⟩

private theorem flag_congr {a r x y : ℕ} (kind : a=1 ∨ a=9) (hr : r<8)
    (same : x ≡ y [MOD width r]) : flag a r x=flag a r y := by
  change x%width r=y%width r at same
  rw [(flag_reduced kind hr x).1,same,←(flag_reduced kind hr y).1]

private theorem flag_reverse {a r N b : ℕ} (kind : a=1 ∨ a=9) (hr : r<8) (lb : b≤width r) :
    flag a r (N*(width r-b))=flag a r (N*b) := by
  let L:=width r
  have lp : 0<L := by dsimp [L,width]; split_ifs <;> decide
  have tail : N*(L-b)+N*b=N*L := by rw [←Nat.mul_add,Nat.sub_add_cancel lb]
  have c : N*(L-b)+N*b ≡ 0 [MOD L] := by rw [tail]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  have neg : N*(L-b) ≡ L-(N*b)%L [MOD L] := by
    apply Nat.ModEq.add_right_cancel' ((N*b)%L)
    rw [Nat.sub_add_cancel (Nat.mod_lt _ lp).le]
    have z : 0 ≡ L [MOD L] := (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
    exact ((Nat.mod_modEq (N*b) L).add_left _).trans (c.trans z)
  exact (flag_congr kind hr neg).trans (flag_reduced kind hr (N*b)).2.1

private theorem sum_odd (g : ℕ → ℕ) (zero : ∀ i,Even i → g i=0) (n : ℕ) :
    (∑ i∈range (2*n),g i)=∑ j∈range n,g (2*j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,sum_range_succ,
      ih,zero (2*n) (even_two_mul n),add_zero]

private theorem expand_odd {a r U p q : ℕ} (kind : a=1 ∨ a=9) (hr : r<8) (four : 4∣U) :
    floorSum a r U p q = ∑ i∈range (U/2), flag a r ((p*q)*i) * threeFloors U p q i := by
  obtain ⟨z,hz⟩ := four
  have eq : U/2=2*(U/4) := by omega
  rw [eq,sum_odd _ (fun i hi => by
    rw [(flag_reduced kind hr ((p*q)*i)).2.2 (hi.mul_left _),zero_mul])]
  unfold floorSum
  apply sum_congr rfl
  intro t _
  dsimp only
  rw [actual_flag hr]
  rfl

private theorem layout {r : ℕ} (pos : 0<r) (hr : r<8) :
    ∃ l j : ℕ, width r=2*l ∧ 0<l ∧ Even l ∧ 2^(bits 4 r+3)=2*((2*l)*2^j) := by
  interval_cases r
  all_goals simp only [bits,DifferenceLane.factorial_bits]
  case «1» => exact ⟨8,2,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «2» => exact ⟨16,6,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «3» => exact ⟨16,10,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «4» => exact ⟨32,15,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «5» => exact ⟨32,19,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «6» => exact ⟨32,24,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩
  case «7» => exact ⟨32,28,by decide,by decide,by decide,by norm_num [Nat.digits_of_two_le_of_pos]⟩

private theorem collapse {a r p q : ℕ} (po : Odd p) (qo : Odd q) (kind : a=1 ∨ a=9) (hr : r<8) :
    floorSum a r (2^(bits 4 r+3)) p q ≡
      ∑ b∈range (width r/2), flag a r ((p*q)*b)*threeFloors (width r) p q b [MOD 2] := by
  have four : 4∣2^(bits 4 r+3) := (show 2^2∣2^(bits 4 r+3) from pow_dvd_pow 2 (by omega))
  rw [expand_odd kind hr four]
  by_cases z : r=0
  · subst r
    have prec : 2^(bits 4 0+3)=8 := by simp [bits]
    rw [prec,show width 0=8 by decide]
  obtain ⟨l,j,L,lp,evenl,prec⟩ := layout (Nat.pos_of_ne_zero z) hr
  let g := fun i => flag a r ((p*q)*i)
  have periodic (b v : ℕ) : g (b+2*l*v)=g b := by
    apply flag_congr kind hr
    apply Nat.ModEq.mul_left
    rw [←L]
    simp [Nat.ModEq]
  have mirror (b : ℕ) (h : b≤2*l) : g (2*l-b)=g b := by
    exact L ▸ flag_reverse (N:=p*q) kind hr (L.symm ▸ h)
  have cop (u : ℕ) (o : Odd u) : (2^j).Coprime u :=
    ((Nat.coprime_two_right.mpr o).pow_right _).symm
  have result := weighted_three lp (show 0<2^j by positivity) evenl po qo (cop p po) (cop q qo)
    g (fun i e => (flag_reduced kind hr _).2.2 (e.mul_left _)) periodic mirror
  rw [prec,L]
  simpa only [Nat.mul_div_cancel_left _ (by decide : 0<2)] using result

/-- At all eight orders the large floor sum equals the code computed from
the factor residues at width 8,16,32 or64. The two residues may be supplied
as a clue. -/
theorem floorSum_eq_code {p q : ℕ} (po : Odd p) (qo : Odd q) (a r : ℕ)
    (kind : a=1 ∨ a=9) (hr : r<8) :
    floorSum a r (2^(bits 4 r+3)) p q % 2 = code a r p q := by
  unfold code
  apply (collapse po qo kind hr).trans
  apply sum_congr_mod
  intro b _
  let L := width r
  have lp : 0<L := by dsimp [L,width]; split_ifs <;> decide
  have two : 2∣L := by dsimp [L,width]; split_ifs <;> decide
  have same : (p*q)*b ≡ (p%L*(q%L))*b [MOD L] :=
    (((Nat.mod_modEq p L).mul (Nat.mod_modEq q L)).mul_right b).symm
  rw [flag_congr kind hr same]
  exact (reduce_factors lp two po qo b).mul_left _

/-- Number of nonzero terms in the short formula. -/
def termCount (r : ℕ) : ℕ := if r=4 then 4 else if r=2 ∨ r=5 ∨ r=6 then 2 else 1

private theorem finite_counts :
    ∀ r : Fin 8, ∀ plus : Bool, ∀ z : Fin 64, Odd z.val →
      ((range (width r/2)).filter (fun b => smallGate (if plus then 1 else 9) r z b=1)).card =
        termCount r := by decide +kernel

theorem active_terms {N a r : ℕ} (no : Odd N) (kind : a=1 ∨ a=9) (hr : r<8) :
    ((range (width r/2)).filter (fun b => smallGate a r N b=1)).card=termCount r := by
  let z : Fin 64 := ⟨N%64,Nat.mod_lt _ (by decide)⟩
  have width64 : width r ∣ 64 := by unfold width; split_ifs <;> decide
  have oz : Odd z.val := Nat.odd_iff.mpr ((Nat.mod_mod_of_dvd N (by decide : 2∣64)).trans (Nat.odd_iff.mp no))
  have localEq (b : ℕ) : smallGate a r N b=smallGate a r z b :=
    flag_congr kind hr ((((Nat.mod_modEq N 64).of_dvd width64).mul_right b).symm)
  simp_rw [localEq]
  rcases kind with rfl|rfl
  · exact finite_counts ⟨r,hr⟩ true z oz
  · exact finite_counts ⟨r,hr⟩ false z oz

/-- Two directly computable short-grid controls with distinct prime factors. -/
theorem classroom :
    code 1 6 29 61=0 ∧ code 9 6 29 61=0 ∧ code 1 7 29 61=0 ∧ code 9 7 29 61=1 := by
  decide +kernel

end PrimeFactors.HigherGridParityResidues
