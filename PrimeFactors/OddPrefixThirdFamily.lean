import PrimeFactors.OddPrimePrefixRecovery

/-! # A fixed equal-product pair with limiting relative distance one third -/

namespace PrimeFactors.OddPrefixThirdFamily
open Finset OddPrefixShiftKernel

/-- The four-column discrepancy for (1,12) and (3,4), at a doubled site. -/
def disagreement (l t : ℕ) :=
  ((2*t)%l+(24*t)%l+(6*t)%l+(8*t)%l)%2

/-- The indices of the eight contributing cells of length 1/24. -/
noncomputable def cells : Finset ℕ := {1,5,6,10,13,17,18,22}

/-- The arithmetic cell test is exactly the original two-column disagreement.
The two pairs have the same product residue, 12. -/
theorem doubled_site {l : ℕ} [NeZero l] (h12 : Nat.Coprime 12 l)
    (h3 : Nat.Coprime 3 l) (h4 : Nat.Coprime 4 l) (t : ℕ) :
    (column (1 : (ZMod l)ˣ) ((2*t : ℕ) : ZMod l)+column (ZMod.unitOfCoprime 12 h12) (2*t : ℕ) ≠
     column (ZMod.unitOfCoprime 3 h3) (2*t : ℕ)+column (ZMod.unitOfCoprime 4 h4) (2*t : ℕ)) ↔
      disagreement l t=1 := by
  let S:=(2*t)%l+(24*t)%l+(6*t)%l+(8*t)%l
  have eq : column (1 : (ZMod l)ˣ) ((2*t : ℕ) : ZMod l)+column (ZMod.unitOfCoprime 12 h12) (2*t : ℕ) +
      (column (ZMod.unitOfCoprime 3 h3) (2*t : ℕ)+column (ZMod.unitOfCoprime 4 h4) (2*t : ℕ)) = (S:Bit) := by
    simp only [column,Units.val_one,mul_one,ZMod.coe_unitOfCoprime,←Nat.cast_mul,ZMod.val_natCast,
      S,Nat.cast_add,show 2*t*12=24*t by ring,show 2*t*3=6*t by ring,show 2*t*4=8*t by ring,add_assoc]
  have zero (a b : Bit) : a=b ↔ a+b=0 := by rw [add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  simp only [ne_eq]
  rw [zero,eq,ZMod.natCast_zmod_eq_zero_iff_dvd,Nat.dvd_iff_mod_eq_zero]
  change ¬S%2=0 ↔ S%2=1
  omega

private theorem floor_scale (l t a b : ℕ) (bp : 0 < b) (h : a*b = 24) :
    24*t/l/b = a*t/l := by
  rw [Nat.div_div_eq_div_mul,←h,show a*b*t = (a*t)*b by ring,Nat.mul_div_mul_right _ _ bp]

private theorem even_residue {l : ℕ} (lo : Odd l) (t : ℕ) :
    (2*t)%l%2 = (2*t/l)%2 := by
  have eq:=Nat.mod_add_div (2*t) l
  obtain ⟨k,lk⟩:=lo
  rw [lk] at eq ⊢
  rw [show (2*k+1)*((2*t)/(2*k+1))=2*(k*((2*t)/(2*k+1)))+((2*t)/(2*k+1)) by ring] at eq
  omega

private theorem cell_table {k : ℕ} (bound : k < 24) :
    (k/12+k+k/4+k/3)%2 = 1 ↔ k ∈ cells := by
  interval_cases k <;> decide

/-- Exact location of all disagreements, for every odd modulus. -/
theorem cell_iff {l : ℕ} (lo : Odd l) (t : ℕ) (tl : t < l) :
    disagreement l t = 1 ↔ 24*t/l ∈ cells := by
  let k:=24*t/l
  have lp : 0 < l := by omega
  have kl : k < 24 := (Nat.div_lt_iff_lt_mul lp).mpr ((Nat.mul_lt_mul_left (by decide : 0 < 24)).mpr tl)
  rw [←cell_table kl]
  have r2:=even_residue lo t
  have r6:=even_residue lo (3*t)
  have r8:=even_residue lo (4*t)
  have r24:=even_residue lo (12*t)
  simp only [←Nat.mul_assoc] at r6 r8 r24
  change _ ↔ (k/12+k+k/4+k/3)%2 = 1
  dsimp only [k]
  rw [floor_scale _ _ 2 12 (by decide) (by decide),floor_scale _ _ 6 4 (by decide) (by decide),
      floor_scale _ _ 8 3 (by decide) (by decide)]
  have q2 : (2*t)%l ≡ 2*t/l [MOD 2] := r2
  have q6 : (6*t)%l ≡ 6*t/l [MOD 2] := r6
  have q8 : (8*t)%l ≡ 8*t/l [MOD 2] := r8
  have q24 : (24*t)%l ≡ 24*t/l [MOD 2] := r24
  unfold disagreement
  rw [((q2.add q24).add q6).add q8]

/-- Left endpoint of a cell in integer site coordinates. -/
def endpoint (l k : ℕ) := (k*l+23)/24

private theorem count_cell {l k : ℕ} (lp : 0 < l) (kl : k < 24) :
    ((range l).filter (fun t=>24*t/l = k)).card = endpoint l (k+1)-endpoint l k := by
  have eq : (range l).filter (fun t=>24*t/l = k) = Ico (endpoint l k) (endpoint l (k+1)) := by
    ext t
    simp only [mem_filter,mem_range,mem_Ico,endpoint]
    rw [show 24*t/l = k ↔ k ≤ 24*t/l ∧ 24*t/l < k+1 by omega,Nat.le_div_iff_mul_le lp,
      Nat.div_lt_iff_lt_mul lp]
    have cap:=Nat.mul_le_mul_right l (show k+1 ≤ 24 by omega)
    omega
  rw [eq,Nat.card_Ico]

private theorem in_bounds {k : ℕ} (h : k ∈ cells) : k < 24 := by
  simp only [cells,mem_insert,mem_singleton] at h
  omega

/-- Integer count over the complete grid. Doubling a site permutes every odd grid. -/
theorem exact_count {l : ℕ} (lo : Odd l) (lp : 0 < l) :
    ((range l).filter (fun t=>disagreement l t = 1)).card =
    ∑ k ∈ cells, (endpoint l (k+1)-endpoint l k) := by
  have eq : (range l).filter (fun t=>disagreement l t = 1) =
      (range l).filter (fun t=>24*t/l ∈ cells) := by
    ext t
    simp only [mem_filter,mem_range]
    exact and_congr_right (fun h=>cell_iff lo t h)
  rw [eq,←sum_card_fiberwise_eq_card_filter]
  exact sum_congr rfl (fun k hk=>count_cell lp (in_bounds hk))

private theorem endpoint_shift (q r k : ℕ) :
    endpoint (24*q+r) k = k*q+endpoint r k := by
  unfold endpoint
  rw [show k*(24*q+r)+23=(k*r+23)+24*(k*q) by ring,Nat.add_mul_div_left _ _ (by decide : 0 < 24),add_comm]

private theorem cell_shift (q r k : ℕ) :
    endpoint (24*q+r) (k+1)-endpoint (24*q+r) k =
      q+(endpoint r (k+1)-endpoint r k) := by
  rw [endpoint_shift,endpoint_shift,Nat.add_mul,Nat.one_mul]
  have mono : endpoint r k ≤ endpoint r (k+1) := by
    unfold endpoint
    apply Nat.div_le_div_right
    rw [Nat.add_mul,Nat.one_mul]
    omega
  omega

/-- All 24-period blocks contribute eight disagreements, with a residual
correction determined solely by the modulus modulo 24. -/
theorem period_count {l : ℕ} (lo : Odd l) (lp : 0 < l) :
    ((range l).filter (fun t=>disagreement l t=1)).card =
    8*(l/24)+∑ k∈cells, (endpoint (l%24) (k+1)-endpoint (l%24) k) := by
  rw [exact_count lo lp]
  have e : l=24*(l/24)+l%24 := (Nat.div_add_mod l 24).symm
  conv_lhs => rw [e]
  simp only [cell_shift,sum_add_distrib,sum_const,nsmul_eq_mul]
  rfl

/-- For residues coprime to 6, the residual corrections are
0,0,4,4,4,4,8,8 in increasing order of the eight unit representatives. -/
theorem residual_correction {r : ℕ} (rl : r < 24) (unit : r.Coprime 6) :
    (∑ k∈cells, (endpoint r (k+1)-endpoint r k)) =
      (if r≤5 then 0 else if r≤17 then 4 else 8) := by
  interval_cases r <;> first | decide | exact (by decide : ¬_ ) unit |>.elim

end PrimeFactors.OddPrefixThirdFamily
