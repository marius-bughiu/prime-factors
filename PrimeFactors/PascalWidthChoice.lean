import PrimeFactors.PascalIntervalStability
import PrimeFactors.PascalWidthFermatFloor

/-! Choosing the observation prime when the factor bit width is known. -/
namespace PrimeFactors.PascalWidthChoice

open PascalIntervalStability
open PascalFiveClassChooser (Vec)
open PascalWidthFermatFloor (upper)

/-- A successful first Fermat midpoint supplies two proper factors whenever
the smaller underlying factor exceeds two. -/
theorem first_hit {p q : ℕ} (three : 2<p) (less : p≤q)
    (hit : fermatWindowMiss (p*q) 1=false) :
    let a := ceilSqrt (p*q)
    let b := (a^2-p*q).sqrt
    1<a-b ∧ a-b≤a+b ∧ (a-b)*(a+b)=p*q := by
  let a := ceilSqrt (p*q)
  let b := (a^2-p*q).sqrt
  change 1<a-b ∧ a-b≤a+b ∧ (a-b)*(a+b)=p*q
  have above : p*q≤a^2 := ceilSqrt_le_iff.mp (le_refl _)
  have below : a≤q := ceilSqrt_le_iff.mpr (by nlinarith only [Nat.mul_le_mul_right q less])
  have sq : b^2=a^2-p*q := by
    simpa [fermatWindowMiss,List.range_succ,a,b] using hit
  have ba : b≤a := by nlinarith only [sq,Nat.sub_le (a^2) (p*q)]
  have fac : (a-b)*(a+b)=p*q := (fermat_split ba (by omega)).symm
  have small : a+b<p*q := by
    have := Nat.mul_lt_mul_of_pos_right three (by omega : 0<q)
    omega
  refine ⟨?_,by omega,fac⟩
  by_contra! h
  interval_cases z : a-b <;> simp_all
  omega

/-- After a first-midpoint miss, every uniform ordering comparison is preserved
by the width-trimmed interval. The bound also covers the entire common
population before any particular reading is supplied. -/
theorem after_miss {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (less : p<q)
    (pl : 2^1023≤p) (qh : q<2^1024) (size : 2^2047≤p*q)
    (miss : fermatWindowMiss (p*q) 1=true) (a : Vec) :
    2^505≤(candidates (p*q).sqrt (upper (p*q))).card ∧
    ∀ i j, uniformScore i (a i)<uniformScore j (a j) →
      intervalScore (p*q).sqrt (upper (p*q)) i (a i) <
        intervalScore (p*q).sqrt (upper (p*q)) j (a j) := by
  have floor := (PascalWidthFermatFloor.full_width pp qp less pl qh size miss).2.1
    0 (fun _ => True) (by simp)
  have total := floor.trans (Finset.card_le_card (subset_candidates _ _ _))
  exact ⟨total,fun _ _ better => strict_order _ _
    ((by decide +kernel : 16934400<2^505).trans_le total) better⟩

/-- With known factor widths, a failed first midpoint still leaves enough
candidates for the public uniform minimizer to win strictly against every
other observation prime. -/
theorem winner {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (less : p<q)
    (pl : 2^1023≤p) (qh : q<2^1024) (size : 2^2047≤p*q)
    (miss : fermatWindowMiss (p*q) 1=true) (a : Vec) {i : Fin 5}
    (best : ∀j,uniformScore i (a i)≤uniformScore j (a j)) {j : Fin 5} (ne : i≠j) :
    intervalScore (p*q).sqrt (upper (p*q)) i (a i) <
      intervalScore (p*q).sqrt (upper (p*q)) j (a j) :=
  (after_miss pp qp less pl qh size miss a).2 i j ((best j).lt_of_ne (no_ties ne _ _))

end PrimeFactors.PascalWidthChoice
