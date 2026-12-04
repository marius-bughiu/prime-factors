import PrimeFactors.PascalTwoSidedMenu
import Mathlib.Data.Nat.Log

/-! Powers of two bracket the first scaled Pascal hit without knowing
the factor ratio or using the unknown smaller prime as a stopping rule. -/
namespace PrimeFactors.PascalDoublingSearch

open PascalTwoSidedMenu

/-- Some first index T is reached well before the smaller prime's square,
even if the larger prime is arbitrarily far away. -/
theorem threshold {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (budget : 0<B) (small : B<p) :
    ∃ T, p≤T ∧ (B+1)*T≤p^2 ∧ T.gcd (p*q)=p ∧
      (∀ k<p^2, seen (p*q) B k ↔ T≤k) := by
  classical
  let good := fun k : ℕ => ∃ a : ℕ, 0<a ∧ a≤B ∧ p*near p (a*q)≤k
  obtain ⟨a,ap,ab,close⟩ := menu budget hp.pos q
  have some : ∃ k, good k := ⟨_,a,ap,ab,le_rfl⟩
  let T := Nat.find some
  obtain ⟨b,bp,bb,hb⟩ := Nat.find_spec some
  let d := near p (b*q)
  have exactT : T=p*d := le_antisymm (Nat.find_min' some (show good (p*d) from ⟨b,bp,bb,le_rfl⟩)) hb
  have live := PascalTwoSidedThreshold.scale_live hp hq lt.ne bp (bb.trans_lt small)
  have pos : 0<d := lt_min live (Nat.sub_pos_of_lt (Nat.mod_lt _ hp.pos))
  have below : d<q := ((min_le_left _ _).trans_lt (Nat.mod_lt _ hp.pos)).trans lt
  have cop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos below)).symm
  have cost : (B+1)*T≤p^2 := by
    have minT := Nat.find_min' some (show good (p*near p (a*q)) from ⟨a,ap,ab,le_rfl⟩)
    calc
      (B+1)*T ≤ (B+1)*(p*near p (a*q)) := Nat.mul_le_mul_left _ minT
      _ = p*((B+1)*near p (a*q)) := by ring
      _ ≤ p^2 := by simpa [pow_two] using Nat.mul_le_mul_left p close
  refine ⟨T,exactT ▸ Nat.le_mul_of_pos_right p pos,cost,?_,?_⟩
  · rw [exactT,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one]
  · intro k short
    rw [observed_below_square hp hq lt small short]
    exact ⟨fun h => Nat.find_min' some h,fun h => ⟨b,bp,bb,hb.trans h⟩⟩

private theorem next_power {T : ℕ} (large : 1<T) :
    T≤2^(Nat.clog 2 T) ∧ 2^(Nat.clog 2 T)<2*T := by
  have lower := Nat.le_pow_clog (by decide : 1<2) T
  have prev := Nat.pow_pred_clog_lt_self (by decide : 1<2) large
  refine ⟨lower,?_⟩
  cases e : Nat.clog 2 T with
  | zero => simp [e] at lower; omega
  | succ k =>
    rw [e,Nat.pred_succ] at prev
    rw [pow_succ]
    omega

/-- The first public power-of-two probe with a positive answer brackets
the first hit inside the proved monotone range. -/
theorem bracket {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q)
    (budget : 0<B) (small : B<p) :
    ∃ T u, T.gcd (p*q)=p ∧ u=Nat.clog 2 T ∧ T≤2^u ∧ 2^u<2*T ∧ 2^u<p^2 ∧
      seen (p*q) B (2^u) ∧ (∀ j<u, ¬seen (p*q) B (2^j)) ∧
      (∀ k≤2^u, seen (p*q) B k ↔ T≤k) := by
  obtain ⟨T,start,cost,split,reads⟩ := threshold hp hq lt budget small
  have large := hp.one_lt.trans_le start
  obtain ⟨lower,upper⟩ := next_power large
  have short := upper.trans_le ((Nat.mul_le_mul_right T (show 2≤B+1 by omega)).trans cost)
  refine ⟨T,_,split,rfl,lower,upper,short,(reads _ short).mpr lower,?_,fun k h => reads k (h.trans_lt short)⟩
  intro j hj
  have early : 2^j<T := (Nat.pow_lt_iff_lt_clog (by decide : 1<2)).mpr hj
  exact (reads _ (early.trans (lower.trans_lt short))).not.mpr (by omega)

end PrimeFactors.PascalDoublingSearch
