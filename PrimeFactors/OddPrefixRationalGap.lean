import PrimeFactors.OddPrefixRationalBox

/-! # A rational first crossing controlled by the next distinct numerator -/

namespace PrimeFactors.OddPrefixRationalGap

open Finset OddPrefixRationalWrap OddPrefixRationalPeriods OddPrefixFirstWrap OddPrefixShiftKernel
open private PrimeFactors.OddPrefixRationalWrap.pair_delta from PrimeFactors.OddPrefixRationalWrap

/-- Two sites in an arbitrary phase straddle d/M while the rival upper
bound L stays below its first threshold. -/
theorem bracket_gap {d M s L : ℕ} (sp : 0<s) (floorL : 3≤L) (lower : L<M)
    (room : 2*s*M<d) (gap : 2*s*M*L≤d*(M-L)) (t : ℕ) :
    ∃ j : ℕ, 0<j ∧ j≡d*t [MOD 2*s] ∧ (j+2*s)≡d*t [MOD 2*s] ∧
      j*M<d ∧ d≤(j+2*s)*M ∧ (j+2*s)*M<2*d ∧ (j+2*s)*L<d := by
  let P:=2*s
  let B:=(d-1)/M
  let A:=d*t%P
  have pp : 0<P := by dsimp [P]; omega
  have mp : 0<M := by omega
  have ap : A<P := Nat.mod_lt _ pp
  have pb : P≤B := (Nat.le_div_iff_mul_le mp).mpr (by change 2*s*M≤d-1; omega)
  let j:=A+(B-A)/P*P
  have lb : j≤B := by dsimp [j]; have := Nat.div_mul_le_self (B-A) P; omega
  have ub : B<j+P := by
    have z:=Nat.lt_mul_div_succ (B-A) pp
    rw [Nat.mul_comm P,Nat.add_mul,one_mul] at z
    dsimp [j]; omega
  have phase : j≡d*t [MOD P] := by dsimp [j,A]; simp [Nat.ModEq]
  have low : j*M<d := (Nat.mul_le_mul_right _ lb).trans_lt <|
    (Nat.div_mul_le_self (d-1) M).trans_lt (by omega)
  have cut := Nat.lt_mul_div_succ (d-1) mp
  rw [Nat.mul_comm M] at cut
  have crossed := (Nat.mul_le_mul_right M (show B+1≤j+P by omega))
  change P*M<d at room
  change P*M*L≤d*(M-L) at gap
  have sum : d*L+d*(M-L)=d*M := by rw [←Nat.mul_add,Nat.add_sub_of_le lower.le]
  have strict := Nat.mul_lt_mul_of_pos_right low (show 0<L by omega)
  refine ⟨j,by omega,phase,(show j+P≡j [MOD P] by simp [Nat.ModEq]).trans phase,low,?_,?_,?_⟩
  · change d≤(j+P)*M; change d-1<(B+1)*M at cut; omega
  · change (j+P)*M<2*d; nlinarith only [low,room]
  · apply Nat.lt_of_mul_lt_mul_right (show (j+P)*L*M<d*M from ?_)
    nlinarith only [gap,strict,sum]

private theorem label_eq {f g : Fraction} (n : f.num=g.num) (v : f.den=g.den) : f=g := by
  cases f; cases g; congr

private theorem phase_target {ι : Type*} [Fintype ι] (labels : ι→Fraction)
    (unique : Function.Injective labels) {M : ℕ} (attained : ∃i,(labels i).num=M)
    (reduced : ∀ i, 0<(labels i).den ∧ (labels i).num.Coprime (labels i).den) :
    ∃ (i₀ : ι) (t : ℕ), (labels i₀).num=M ∧
      ∀ i,(labels i).num=M → (t*M≡1 [MOD (labels i).den] ↔ i=i₀) := by
  classical
  let I:=univ.filter fun i=>(labels i).num=M
  let D:=I.image fun i=>(labels i).den
  obtain ⟨i,hi⟩:=attained
  have full : D.Nonempty := ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i,hi⟩)⟩
  obtain ⟨t,iso⟩:=isolate_phase M D full (by
    intro v hv; obtain ⟨k,hk,rfl⟩:=mem_image.mp hv
    exact ⟨(reduced k).1,(mem_filter.mp hk).2 ▸ (reduced k).2⟩)
  obtain ⟨target,ht,eq⟩:=mem_image.mp (min'_mem _ full)
  have top:=(mem_filter.mp ht).2
  refine ⟨target,t,top,?_⟩
  intro k hk
  rw [iso _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ k,hk⟩))]
  exact ⟨fun v=>unique (label_eq (hk.trans top.symm) (v.trans eq.symm)),fun h=>h ▸ eq⟩

/-- The selected two sites differ in the combined column sum. L only bounds
numerators strictly below the maximum, so a repeated maximum is allowed. -/
theorem distinguish_gap {ι : Type*} [Fintype ι] {d s M L : ℕ} [Fact d.Prime]
    (odd : Odd d) (cop : s.Coprime d) (sp : 0<s) (floorL : 3≤L) (lower : L<M)
    (room : 2*s*M<d) (gap : 2*s*M*L≤d*(M-L))
    (xs : ι→U d) (labels : ι→Fraction) (unique : Function.Injective labels)
    (fits : ∀ i,Fits s (xs i) (labels i))
    (rivals : ∀ i,(labels i).num=M ∨ (labels i).num≤L) (attained : ∃i,(labels i).num=M) :
    ∃ j : ℕ, 0<j ∧ j+2*s≤d/3 ∧
      (∑ i,column (xs i) (j:ZMod d)) + (∑ i,column (xs i) ((j+2*s:ℕ):ZMod d))=1 := by
  classical
  obtain ⟨target,t,top,iso⟩:=phase_target labels unique attained (fun i=>⟨(fits i).positive,(fits i).reduced⟩)
  obtain ⟨j,jp,ph,ph',lo,cross,hi,tiny⟩:=bracket_gap sp floorL lower room gap t
  have jl := (Nat.mul_le_mul_left (j+2*s) floorL).trans_lt tiny
  have row (i : ι) : column (xs i) (j:ZMod d)+column (xs i) ((j+2*s:ℕ):ZMod d)=
      if i=target then 1 else 0 := by
    have le : (labels i).num≤M := (rivals i).elim Eq.le (fun h=>h.trans lower.le)
    rw [PrimeFactors.OddPrefixRationalWrap.pair_delta odd cop (fits i) ⟨jp,by omega⟩ ⟨by omega,by omega⟩
      ph ph' ((Nat.mul_le_mul_left j le).trans_lt lo) ((Nat.mul_le_mul_left (j+2*s) le).trans_lt hi)]
    rcases rivals i with h|h
    · simp [h,cross,iso i h]
    · have diff : i≠target := by rintro rfl; omega
      have low := (Nat.mul_le_mul_left (j+2*s) h).trans_lt tiny
      simp [Nat.not_le.mpr low,diff]
  refine ⟨j,jp,(Nat.le_div_iff_mul_le (by decide)).mpr jl.le,?_⟩
  rw [←sum_add_distrib]
  simp only [row,sum_ite_eq',mem_univ,if_true]

/-- First-third identification using the gap between the largest reduced
numerator and the next strictly smaller one. -/
theorem identify_gap {d s M L : ℕ} [Fact d.Prime] (odd : Odd d) (sp : 0<s) (cop : s.Coprime d)
    {a b c e : U d} (pr : a*b=c*e) (floorL : 3≤L) (lower : L<M)
    (room : 2*s*M<d) (gap : 2*s*M*L≤d*(M-L))
    (rivals : ∀ i : Fin 4,(canonical s (![a,b,c,e] i)).num=M ∨ (canonical s (![a,b,c,e] i)).num≤L)
    (attained : ∃ i : Fin 4,(canonical s (![a,b,c,e] i)).num=M)
    (read : ∀ j : ℕ, 0<j → j≤ThirdGridFlatProfiles.cutoff d → Agrees a b c e j) :
    Equivalent a b c e := by
  by_contra distinct
  let xs : Fin 4→U d:=![a,b,c,e]
  have unique:=canonical_injective odd sp cop pr read distinct
  obtain ⟨j,jp,le,flip⟩:=distinguish_gap odd cop sp floorL lower room gap xs
    (fun i=>canonical s (xs i)) unique (fun _=>canonical_fits sp cop _) rivals attained
  have cut : d/3≤ThirdGridFlatProfiles.cutoff d := by dsimp [ThirdGridFlatProfiles.cutoff]; omega
  have zero {n : ℕ} (agreement : Agrees a b c e n) : ∑ i,column (xs i) (n:ZMod d)=0 := by
    simp only [xs,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,
      add_zero,Matrix.cons_val_fin_one]
    change column a n+(column b n+(column c n+column e n))=0
    rw [←add_assoc,show column a n+column b n=column c n+column e n from agreement,CharTwo.add_self_eq_zero]
  rw [zero (read j jp (by omega)),zero (read (j+2*s) (by omega) (by omega)),zero_add] at flip
  exact zero_ne_one flip

/-- At d=157 the gap inequalities hold by one at the first inequality,
while the previous quadratic box needs d≥2028. The second probe is the
first distinguishing site. -/
theorem control : Nat.Prime 157 ∧ 2*6*13<157 ∧ 2*6*13*3≤157*(13-3) ∧ 157<2*6*13^2 ∧
    85*105%157=109*79%157 ∧
    reduce 6 (magnitude 157 (6*85%157))=⟨13,2⟩ ∧ reduce 6 (magnitude 157 (6*105%157))=⟨1,3⟩ ∧
    reduce 6 (magnitude 157 (6*109%157))=⟨13,3⟩ ∧ reduce 6 (magnitude 157 (6*79%157))=⟨1,2⟩ ∧
    (∀j : Fin 15,raw 157 85 105 j=raw 157 109 79 j) ∧
    raw 157 85 105 3=1 ∧ raw 157 109 79 3=1 ∧ raw 157 85 105 15=0 ∧ raw 157 109 79 15=1 := by
  exact ⟨by norm_num,by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl,
    by decide +kernel,by decide,by decide,by decide,by decide⟩

open OddPrefixQuarterCollision (measured)
open private PrimeFactors.OddPrefixQuarterCollision.floors from PrimeFactors.OddPrefixQuarterCollision

/-- Two chosen products of 12-bit primes with the same public remainder.
Their actual inclusive prefix parities first disagree at site 15. -/
theorem measured_gap :
    3539*2617=9261563 ∧ 2621*2591=6791011 ∧
    9261563%314=133 ∧ 6791011%314=133 ∧
    (∀j : Fin 15, measured 157 9261563 j=measured 157 6791011 j) ∧
    measured 157 9261563 3=1 ∧ measured 157 6791011 3=1 ∧
    measured 157 9261563 15=0 ∧ measured 157 6791011 15=1 ∧
    15*9261563/157=884862 ∧ 15*6791011/157=648822 := by
  have l (j : ℕ) : measured 157 9261563 j=
      PrimeFactors.OddPrefixQuarterCollision.floors 3539 2617 157 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=3539) (q:=2617)
      (by norm_num) (by norm_num) (by decide) j 157
  have r (j : ℕ) : measured 157 6791011 j=
      PrimeFactors.OddPrefixQuarterCollision.floors 2621 2591 157 j :=
    FiniteRationalPrefixAmbiguity.raw_four_floors (p:=2621) (q:=2591)
      (by norm_num) (by norm_num) (by decide) j 157
  simp only [l,r]
  decide +kernel

end PrimeFactors.OddPrefixRationalGap
