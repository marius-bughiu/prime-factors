import PrimeFactors.OddPrefixRationalWrap
import Mathlib.Data.Nat.Periodic

/-! # Exact periods of two rational ceiling parities with small numerators

All sequences start at zero. Counting rising edges over a common multiple
of two periods detects the least period without assuming a primitive word. -/

namespace PrimeFactors.OddPrefixRationalPeriods

open Finset OddPrefixShiftKernel

noncomputable section

noncomputable def wave (u v t : ℕ) : Bit := (OddPrefixRationalWrap.height u v t:Bit)
noncomputable def pair (v i j t : ℕ) : Bit := wave i v t + wave j v t

theorem wave_shift {v : ℕ} (pos : 0<v) (i t : ℕ) :
    wave i v (t+v)=wave i v t+(i:Bit) := by
  unfold wave OddPrefixRationalWrap.height
  rw [show (t+v)*i+(v-1)=(t*i+(v-1))+v*i by ring,Nat.add_mul_div_left _ _ pos,Nat.cast_add]

theorem pair_shift {v : ℕ} (pos : 0<v) (i j t : ℕ) :
    pair v i j (t+v)=pair v i j t+((i+j:ℕ):Bit) := by
  simp only [pair,wave_shift pos,Nat.cast_add]; ring

private theorem double_period {v : ℕ} (pos : 0<v) (i j : ℕ) :
    Function.Periodic (pair v i j) (2*v) := by
  intro t; rw [show t+2*v=t+v+v by omega,pair_shift pos,pair_shift pos]
  simp [add_assoc,←two_mul,show (2:Bit)=0 from by decide]

private noncomputable def rise (a b : Bit) : ℕ := if a=0 ∧ b=1 then 1 else 0
private noncomputable def flip (a b : Bit) : ℕ := if a=b then 0 else 1
private noncomputable def count (f : ℕ → Bit) (T : ℕ) := ∑ t ∈ range T, rise (f t) (f (t+1))

private theorem rise_both (a b : Bit) : rise a b + rise (a+1) (b+1)=flip a b := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem blocks {f : ℕ → Bit} {p : ℕ} (h : Function.Periodic f p) (n : ℕ) :
    count f (n*p)=n*count f p := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.succ_mul,count,sum_range_add]
    change count f (n*p)+_=_
    rw [ih]
    congr 1
    apply sum_congr rfl; intro t _
    have rep : Function.Periodic f (n*p) := by simpa using h.nat_mul n
    rw [show n*p+t=t+n*p by omega,show t+n*p+1=(t+1)+n*p by omega,
      rep t,rep (t+1)]

private theorem fundamental {f : ℕ → Bit} {T p : ℕ} (word : Function.Periodic f T)
    (cop : T.Coprime (count f T)) (per : Function.Periodic f p) : T ∣ p := by
  apply cop.dvd_of_dvd_mul_right
  rw [←blocks word p,Nat.mul_comm,blocks per]
  exact dvd_mul_right _ _

private theorem two_counts {f : ℕ → Bit} {v : ℕ} (shift : ∀ t,f (t+v)=f t+1) :
    count f (2*v)=∑ t∈range v,flip (f t) (f (t+1)) := by
  rw [count,two_mul,sum_range_add,←sum_add_distrib]
  apply sum_congr rfl; intro t _
  rw [show v+t=t+v by omega,show t+v+1=(t+1)+v by omega,shift t,shift (t+1),rise_both]

private theorem ceil_small {v n : ℕ} (pos : 0<v) (bound : n≤3*v) :
    (n+(v-1))/v=(if n=0 then 0 else if n≤v then 1 else if n≤2*v then 2 else 3) := by
  split_ifs <;> apply Nat.div_eq_of_lt_le <;> omega

/-- On one block the pair 1,2 switches just after floor(v/2). -/
theorem one_two_block {v t : ℕ} (pos : 0<v) (inBlock : t≤v) :
    pair v 1 2 t = if t≤v/2 then 0 else 1 := by
  simp only [pair,wave,OddPrefixRationalWrap.height,Nat.mul_one,ceil_small pos (show t≤3*v by omega),
    ceil_small pos (show t*2≤3*v by omega)]
  split_ifs <;> first | omega | decide +kernel

/-- On one block the pair 1,3 is supported on the middle third. -/
theorem one_three_block {v t : ℕ} (pos : 0<v) (inBlock : t≤v) :
    pair v 1 3 t = if v/3<t ∧ t≤2*v/3 then 1 else 0 := by
  simp only [pair,wave,OddPrefixRationalWrap.height,Nat.mul_one,ceil_small pos (show t≤3*v by omega),
    ceil_small pos (show t*3≤3*v by omega)]
  split_ifs <;> first | omega | decide +kernel

/-- The three cuts of the pair 2,3 in its initial block. -/
theorem two_three_block {v t : ℕ} (pos : 0<v) (inBlock : t≤v) :
    pair v 2 3 t = if (v/3<t ∧ t≤v/2) ∨ 2*v/3<t then 1 else 0 := by
  simp only [pair,wave,OddPrefixRationalWrap.height,ceil_small pos (show t*2≤3*v by omega),
    ceil_small pos (show t*3≤3*v by omega)]
  split_ifs <;> first | omega | decide +kernel

private theorem shift12 {v : ℕ} (pos : 0<v) (t : ℕ) :
    pair v 1 2 (t+v)=pair v 1 2 t+1 := by rw [pair_shift pos]; rfl

private theorem shift23 {v : ℕ} (pos : 0<v) (t : ℕ) :
    pair v 2 3 (t+v)=pair v 2 3 t+1 := by rw [pair_shift pos]; rfl

private theorem periodic13 {v : ℕ} (pos : 0<v) : Function.Periodic (pair v 1 3) v := by
  intro t; rw [pair_shift pos,show ((1+3:ℕ):Bit)=0 by decide,add_zero]

private theorem count12 {v : ℕ} (pos : 0<v) : count (pair v 1 2) (2*v)=1 := by
  rw [two_counts (shift12 pos)]
  have step (t) (ht : t∈range v) :
      flip (pair v 1 2 t) (pair v 1 2 (t+1)) = if t=v/2 then 1 else 0 := by
    have := mem_range.mp ht
    rw [one_two_block pos (by omega),one_two_block pos (by omega)]
    unfold flip; split_ifs <;> norm_num at * <;> omega
  rw [sum_congr rfl step]; simp [show v/2<v by omega]

private theorem count13 {v : ℕ} (large : 2≤v) : count (pair v 1 3) v=1 := by
  have pos : 0<v := by omega
  have step (t) (ht : t∈range v) :
      rise (pair v 1 3 t) (pair v 1 3 (t+1)) = if t=v/3 then 1 else 0 := by
    have := mem_range.mp ht
    rw [one_three_block pos (by omega),one_three_block pos (by omega)]
    unfold rise; split_ifs <;> norm_num at * <;> omega
  rw [count,sum_congr rfl step]; simp [show v/3<v by omega]

private theorem count23 {v : ℕ} (large : 5≤v) : count (pair v 2 3) (2*v)=3 := by
  have pos : 0<v := by omega
  have step (t) (ht : t∈range v) :
      flip (pair v 2 3 t) (pair v 2 3 (t+1)) =
      (if t=v/3 then 1 else 0)+(if t=v/2 then 1 else 0)+(if t=2*v/3 then 1 else 0) := by
    have := mem_range.mp ht
    rw [two_three_block pos (by omega),two_three_block pos (by omega)]
    unfold flip; split_ifs <;> norm_num at * <;> omega
  rw [two_counts (shift23 pos),sum_congr rfl step]
  simp [sum_add_distrib,show v/3<v by omega,show v/2<v by omega,show 2*v/3<v by omega]

/-- Every period is a multiple of 2v, including at v=1. -/
theorem one_two {v p : ℕ} (pos : 0<v) :
    Function.Periodic (pair v 1 2) p ↔ 2*v ∣ p := by
  constructor
  · apply fundamental (double_period pos 1 2); rw [count12 pos]; simp
  · rintro ⟨k,rfl⟩; simpa [Nat.mul_comm] using (double_period pos 1 2).nat_mul k

/-- Every period is a multiple of v. At v=1 the sequence is constant. -/
theorem one_three {v p : ℕ} (pos : 0<v) :
    Function.Periodic (pair v 1 3) p ↔ v ∣ p := by
  constructor
  · intro h
    by_cases one : v=1
    · simp [one]
    · apply fundamental (periodic13 pos) _ h; rw [count13 (by omega)]; simp
  · rintro ⟨k,rfl⟩; simpa [Nat.mul_comm] using (periodic13 pos).nat_mul k

theorem denom_one (t : ℕ) :
    pair 1 1 2 t=(t:Bit) ∧ pair 1 2 3 t=(t:Bit) ∧ pair 1 1 3 t=0 := by
  simp [pair,wave,OddPrefixRationalWrap.height,show (2:Bit)=0 by decide,show (3:Bit)=1 by decide,←two_mul]

/-- The coprimality hypotheses leave v=1 or v≥5, with 3 coprime to 2v. -/
theorem two_three {v p : ℕ} (pos : 0<v) (two : v.Coprime 2) (three : v.Coprime 3) :
    Function.Periodic (pair v 2 3) p ↔ 2*v ∣ p := by
  constructor
  · intro h
    by_cases one : v=1
    · subst v
      exact (one_two (by decide : 0<1)).mp (fun t => by
        simpa only [(denom_one _).1,(denom_one _).2.1] using h t)
    · apply fundamental (double_period pos 2 3) _ h
      have odd := Nat.odd_iff.mp (Nat.coprime_two_right.mp two)
      have th := (Nat.prime_three.coprime_iff_not_dvd.mp three.symm)
      rw [count23 (by omega)]
      exact Nat.coprime_mul_iff_left.mpr ⟨by decide,three⟩
  · rintro ⟨k,rfl⟩; simpa [Nat.mul_comm] using (double_period pos 2 3).nat_mul k

/-- Strictly ordered reduced slopes, with positive shared denominator. -/
def Admissible (v i j : ℕ) : Prop :=
  0 < v ∧ 0 < i ∧ i < j ∧ j ≤ 3 ∧ v.Coprime i ∧ v.Coprime j

def period (v i j : ℕ) := if i=1 ∧ j=3 then v else 2*v

private theorem modes {v i j : ℕ} (h : Admissible v i j) :
    (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by
  obtain ⟨_,_,_,_,_,_⟩:=h; omega

theorem period_iff {v i j p : ℕ} (h : Admissible v i j) :
    Function.Periodic (pair v i j) p ↔ period v i j ∣ p := by
  rcases modes h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [period] using (one_two (p:=p) h.1)
  · simpa [period] using (one_three (p:=p) h.1)
  · simpa [period] using (two_three (p:=p) h.1 h.2.2.2.2.1 h.2.2.2.2.2)

private theorem pair_zero {v : ℕ} (pos : 0<v) (i j : ℕ) : pair v i j 0=0 := by
  simp [pair,wave,OddPrefixRationalWrap.height,Nat.div_eq_of_lt (by omega : v-1<v)]

/-- The measured words can differ by an arbitrary constant independent of t.
Normalization at t=0 then forces that constant to be zero. -/
theorem period_eq {v i j w k l : ℕ} (left : Admissible v i j) (right : Admissible w k l)
    (c : Bit) (same : ∀ t,pair v i j t=pair w k l t+c) :
    period v i j=period w k l := by
  have words : pair v i j=pair w k l:=by
    have z:=same 0
    rw [pair_zero left.1,pair_zero right.1,zero_add] at z
    funext t; simpa [←z] using same t
  apply Nat.dvd_antisymm
  · apply (period_iff left).mp
    rw [words]; exact (period_iff right).mpr (dvd_refl _)
  · apply (period_iff right).mp
    rw [←words]; exact (period_iff left).mpr (dvd_refl _)

/-- The only admissible parameters giving an alternating word. -/
def Alternating (v i j : ℕ) : Prop :=
  (v=1 ∧ ((i=1 ∧ j=2) ∨ (i=2 ∧ j=3))) ∨ (v=2 ∧ i=1 ∧ j=3)

private def cut (v j : ℕ) := if j=2 then v/2 else v/3

private theorem step_at_cut {v i j : ℕ} (h : Admissible v i j)
    (nonflat : 1<period v i j) :
    (∀ t≤cut v j,pair v i j t=0) ∧ pair v i j (cut v j+1)=1 := by
  have pos:=h.1
  rcases modes h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [cut,if_true]
    exact ⟨fun t ht=>by rw [one_two_block pos (by omega),if_pos ht],
      by rw [one_two_block pos (by omega),if_neg (by omega)]⟩
  · simp [period] at nonflat
    have cut_lt : v/3<2*v/3:=by by_cases v=2 <;> omega
    simp only [cut,show ¬(3=2) by decide,if_false]
    exact ⟨fun t ht=>by rw [one_three_block pos (by omega),if_neg (by omega)],
      by rw [one_three_block pos (by omega),if_pos (by omega)]⟩
  · have odd:=Nat.odd_iff.mp (Nat.coprime_two_right.mp h.2.2.2.2.1)
    have th:=Nat.prime_three.coprime_iff_not_dvd.mp h.2.2.2.2.2.symm
    simp only [cut,show ¬(3=2) by decide,if_false]
    exact ⟨fun t ht=>by rw [two_three_block pos (by omega),if_neg (by omega)],
      by rw [two_three_block pos (by omega),if_pos (by omega)]⟩

/-- Apart from the three explicitly alternating descriptions, agreement
at every phase up to a constant determines both reduced numerators and
their common denominator. -/
theorem classify {v i j w k l : ℕ} (left : Admissible v i j) (right : Admissible w k l)
    (c : Bit) (same : ∀ t,pair v i j t=pair w k l t+c) :
    (v=w ∧ i=k ∧ j=l) ∨ (Alternating v i j ∧ Alternating w k l) := by
  have per:=period_eq left right c same
  have zero:=same 0
  rw [pair_zero left.1,pair_zero right.1,zero_add] at zero
  have wordEq (t : ℕ) : pair v i j t=pair w k l t:=by simpa [←zero] using same t
  have cmp : 1<period v i j → cut v j=cut w l:=by
    intro large
    have a:=step_at_cut left large
    have b:=step_at_cut right (per▸large)
    by_contra diff
    rcases lt_or_gt_of_ne diff with lt|gt
    · have eq:=(wordEq (cut v j+1)).trans (b.1 _ (by omega))
      rw [a.2] at eq; exact one_ne_zero eq
    · have eq:=(wordEq (cut w l+1)).symm.trans (a.1 _ (by omega))
      rw [b.2] at eq; exact one_ne_zero eq
  have odd2 {n : ℕ} (h : n.Coprime 2) : n%2=1:=Nat.odd_iff.mp (Nat.coprime_two_right.mp h)
  rcases modes left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases modes right with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    unfold Admissible at left right <;>
    obtain ⟨_,_,_,_,ci,cj⟩:=left <;> obtain ⟨_,_,_,_,ck,cl⟩:=right <;>
    try have _:=odd2 ci
  all_goals try have _:=odd2 cj
  all_goals try have _:=odd2 ck
  all_goals try have _:=odd2 cl
  all_goals try have _:=Nat.prime_three.coprime_iff_not_dvd.mp cj.symm
  all_goals try have _:=Nat.prime_three.coprime_iff_not_dvd.mp cl.symm
  all_goals simp [period,cut,Alternating] at per cmp ⊢; omega

theorem alternating_word {v i j : ℕ} (h : Alternating v i j) (t : ℕ) :
    pair v i j t=(t:Bit) := by
  rcases h with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,rfl,rfl⟩
  · exact (denom_one t).1
  · exact (denom_one t).2.1
  · rw [←(periodic13 (by decide : 0<2)).map_mod_nat t,←ZMod.natCast_mod t 2]
    rcases Nat.mod_two_eq_zero_or_one t with e|e <;> rw [e] <;> decide +kernel

theorem same_iff {v i j w k l : ℕ} (left : Admissible v i j) (right : Admissible w k l) :
    (∃ c : Bit, ∀ t,pair v i j t=pair w k l t+c) ↔
      (v=w ∧ i=k ∧ j=l) ∨ (Alternating v i j ∧ Alternating w k l) := by
  constructor
  · rintro ⟨c,h⟩; exact classify left right c h
  · rintro (⟨rfl,rfl,rfl⟩|⟨a,b⟩)
    · exact ⟨0,fun _=>(add_zero _).symm⟩
    · exact ⟨0,fun t=>by rw [alternating_word a t,alternating_word b t,add_zero]⟩

/-- Two reduced numerators pick up the same extra ceiling bit when the
phase is away from a multiple of their shared denominator. -/
theorem wave_floor {v u : ℕ} (pos : 0<v) (cop : v.Coprime u) (t : ℕ) :
    wave u v t=((t*u/v:ℕ):Bit)+(if v∣t then 0 else 1) := by
  let n:=t*u
  have rem := Nat.mod_add_div n v
  have small := Nat.mod_lt n pos
  have dec : n+(v-1)=(n%v+(v-1))+v*(n/v):=by omega
  change (((n+(v-1))/v:ℕ):Bit)=((n/v:ℕ):Bit)+_
  rw [dec,Nat.add_mul_div_left _ _ pos,Nat.cast_add]
  by_cases z : v∣t
  · have zero : n%v=0:=Nat.mod_eq_zero_of_dvd ((dvd_mul_of_dvd_left z u) : v∣n)
    rw [zero,zero_add,Nat.div_eq_of_lt (by omega : v-1<v),Nat.cast_zero,if_pos z,add_zero,zero_add]
  · have nz : n%v≠0:=fun eq=>z (cop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero eq))
    rw [Nat.div_eq_of_lt_le (k:=1) (by omega) (by omega),Nat.cast_one,if_neg z,add_comm]

theorem pair_floor {v i j : ℕ} (pos : 0<v) (ci : v.Coprime i) (cj : v.Coprime j) (t : ℕ) :
    pair v i j t=((t*i/v:ℕ):Bit)+((t*j/v:ℕ):Bit) := by
  rw [pair,wave_floor pos ci,wave_floor pos cj]
  split_ifs <;> simp [add_assoc,add_comm,add_left_comm,show (1:Bit)+1=0 by decide]

/-- Comparing two periodic functions on the first T+S phases suffices.
Across one S-block the agreement transfers the T-shift to the second word. -/
theorem finite_agreement {α : Type*} {f g : ℕ → α} {T S : ℕ}
    (tp : 0<T) (sp : 0<S) (fp : Function.Periodic f T) (gp : Function.Periodic g S)
    (same : ∀ t<T+S,f t=g t) (t : ℕ) : f t=g t := by
  have other : Function.Periodic g T := by
    intro n
    have low:=Nat.mod_lt n sp
    have step : g (n%S+T)=g (n%S) :=
      (same _ (by omega)).symm.trans ((fp _).trans (same _ (by omega)))
    have eq : (n%S+T)%S=(n+T)%S:=Nat.mod_add_mod n S T
    exact (gp.map_mod_nat _).symm.trans ((congrArg g eq.symm).trans
      ((gp.map_mod_nat _).trans (step.trans (gp.map_mod_nat _))))
  exact (fp.map_mod_nat _).symm.trans ((same _ (by have := Nat.mod_lt t tp; omega)).trans
    (other.map_mod_nat _))

theorem finite_classify {v i j w k l : ℕ} (left : Admissible v i j) (right : Admissible w k l)
    (c : Bit) (same : ∀ t<period v i j+period w k l,pair v i j t=pair w k l t+c) :
    (v=w ∧ i=k ∧ j=l) ∨ (Alternating v i j ∧ Alternating w k l) := by
  have pos {n a b : ℕ} (h : Admissible n a b) : 0<period n a b := by
    have := h.1
    unfold period; split_ifs <;> omega
  apply classify left right c
  apply finite_agreement (pos left) (pos right) ((period_iff left).mpr (dvd_refl _)) _ same
  intro t
  exact congrArg (·+c) (((period_iff right).mpr (dvd_refl _)) t)

end

end PrimeFactors.OddPrefixRationalPeriods
