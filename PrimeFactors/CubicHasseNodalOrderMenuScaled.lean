import PrimeFactors.CubicHasseNodalOrderMenu
import PrimeFactors.PrimeGapPopulation

/-! A single small weighted-square check pays for discarding the finest
geometric scales when the prime bit widths are available. -/
namespace PrimeFactors.CubicHasseNodalOrderMenuScaled

open Finset CubicHasseNodalOrderMenu

noncomputable def scaledMenu (N B : ℕ) : Finset ℕ :=
  let A:=anchor N
  insert (A+1) ((range (Nat.log 7 (A/B)+1)).image (fun j=>A-B*7^j))

private theorem atOffset {N B j : ℕ} (size : B*7^j≤anchor N) (pos : 0<B) :
    anchor N-B*7^j∈scaledMenu N B := by
  apply mem_insert_of_mem
  apply mem_image.mpr
  refine ⟨j,mem_range.mpr ?_,rfl⟩
  apply Nat.lt_succ_of_le
  apply Nat.le_log_of_pow_le (by decide : 1<7)
  exact (Nat.le_div_iff_mul_le pos).mpr (by simpa only [Nat.mul_comm B] using size)

private theorem roundUp {B n : ℕ} (pos : 0<B) (lt : B<n) :
    ∃ j : ℕ, n≤B*7^j ∧ B*7^j≤7*(n-1) := by
  let k:=(n-1)/B
  let j:=Nat.log 7 k+1
  have kpos : 0<k := Nat.div_pos (by omega) pos
  have lo : k<7^j := Nat.lt_pow_succ_log_self (by decide) k
  have atLeast := (Nat.div_lt_iff_lt_mul pos).mp lo
  have hi := (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self 7 kpos.ne')
  refine ⟨j,by simpa only [Nat.mul_comm B] using (show n≤7^j*B by omega),?_⟩
  dsimp only [j]
  rw [pow_succ]
  nlinarith

private theorem scaled_upper {p q B : ℕ} (po : Odd p) (band : q < 2*p) (bpos : 0<B)
    (far : p*3/2+B+1<q) : ∃ r∈scaledMenu (p*q) B, Separates p q r := by
  have side : 3*p+1<2*q := by omega
  obtain ⟨m,t,n,hp,tq,tpos,tm,left,right,Aeq,six⟩:=upper_geometry po band side
  have use (j : ℕ) (lo : n≤B*7^j) (hi : B*7^j<n+t) : ∃ r∈scaledMenu (p*q) B, Separates p q r := by
    refine ⟨_,atOffset (by omega : B*7^j≤anchor (p*q)) bpos, Or.inl ?_⟩
    rw [left,right];omega
  by_cases small : n≤B
  · apply use 0 <;> simp only [pow_zero,mul_one] <;> omega
  obtain ⟨j,lo,hi⟩:=roundUp bpos (by omega : B<n)
  exact use j lo (by omega)

/-- The first weighted trace, a two-square-root check using just the product. -/
def weightedHit (N : ℕ) :=
  let s:=ceilSqrt (24*N)
  let z:=(s^2-24*N).sqrt
  s^2=24*N+z^2 ∧ 1<N.gcd ((s+z)/2) ∧ N.gcd ((s+z)/2)<N

/-- A scaled menu suffices whenever B is smaller than the square root of the
weighted center. This statement measures order separation only. -/
theorem covers {p q B : ℕ} (pp:p.Prime) (qp:q.Prime) (big:6<p) (lt:p<q) (band:q<2*p)
    (size : B+1 ≤ (PrimeGapPopulation.center p).sqrt) (positive : 0<B) :
    weightedHit (p*q) ∨ ∃r∈scaledMenu (p*q) B, Separates p q r := by
  have po:=pp.odd_of_ne_two (by omega)
  have qo:=qp.odd_of_ne_two (by omega)
  by_cases low : 2*q<3*p
  · exact Or.inr ⟨_,mem_insert_self ..,lower_band po qo lt low⟩
  have lower : PrimeGapPopulation.center p < q := by
    obtain ⟨m,hm⟩:=po
    unfold PrimeGapPopulation.center; omega
  by_cases near : q ≤ PrimeGapPopulation.center p + (PrimeGapPopulation.center p).sqrt
  · obtain ⟨_,sq,gp|gq⟩ := PrimeGapPopulation.first_trace pp qp big lower near
    · left
      refine ⟨sq, ?_, ?_⟩
      · rw [gp]; exact pp.one_lt
      · rw [gp]; nlinarith
    · left
      refine ⟨sq, ?_, ?_⟩
      · rw [gq]; exact qp.one_lt
      · rw [gq]; nlinarith
  right
  apply scaled_upper po band positive
  unfold PrimeGapPopulation.center at *
  omega

theorem card_bound (N B : ℕ) : (scaledMenu N B).card ≤ Nat.log 7 (anchor N/B)+2 := by
  let A:=anchor N
  let S:=(range (Nat.log 7 (A/B)+1)).image (fun j=>A-B*7^j)
  have b:S.card≤Nat.log 7 (A/B)+1 := card_image_le.trans_eq (card_range _)
  exact (card_insert_le _ _).trans (by change S.card+1≤Nat.log 7 (A/B)+2; omega)

/-- A fixed scale works for 1,024-bit primes and at most 2,048-bit products. -/
theorem full_width {p q : ℕ} (pp:p.Prime) (qp:q.Prime) (low:2^1023≤p)
    (high:p*q<2^2048) (lt:p<q) (band:q<2*p) :
    (weightedHit (p*q) ∨ ∃r∈scaledMenu (p*q) (2^510), Separates p q r) ∧
      (scaledMenu (p*q) (2^510)).card ≤ 184 := by
  let B:ℕ:=2^510
  have pos : 0<B := by decide +kernel
  constructor
  · apply covers pp qp (by omega) lt band _ pos
    apply Nat.le_sqrt'.mpr
    have bound : (B+1)^2 ≤ 2^1023 := by decide +kernel
    unfold PrimeGapPopulation.center
    omega
  · have card:=card_bound (p*q) B
    by_cases zero : anchor (p*q)/B=0
    · rw [zero,Nat.log_zero_right] at card; exact card.trans (by decide)
    have small : anchor (p*q)/B<7^183 := by
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      by_contra! h
      have sq:=Nat.pow_le_pow_left h 2
      have lower : 6*(anchor (p*q))^2≤p*q := by
        have s:=Nat.sqrt_le' ((p*q)/6)
        unfold anchor;omega
      have floor : 2^2048 < 6*(7^183*B)^2 := by decide +kernel
      omega
    have logr:=Nat.log_lt_of_lt_pow zero small
    exact card.trans (by omega)

end PrimeFactors.CubicHasseNodalOrderMenuScaled
