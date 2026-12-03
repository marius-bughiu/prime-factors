import PrimeFactors.CubicHasseTrinomialBlocks

/-! A mixed prime pair whose genuine coefficient vanishes at both primes,
despite a nonzero within-block template at the target. -/
namespace PrimeFactors.CubicHasseTrinomialControl
open CubicHasseTrinomial CubicHasseTrinomialBlocks CubicHasseSextic CubicHasseCoefficient

private def pair : ℕ → ℤ×ℤ
  | 0 => (1,3)
  | k+1 =>
    let (a,b):=pair k
    (b,(3*(2*(k:ℤ)+3)*b+3*(k+1)*a)/(k+2))

private theorem pair_correct (n : ℕ) : pair n=(T ℤ n,T ℤ (n+1)) := by
  induction n with
  | zero=>simp [pair,initial.1,initial.2]
  | succ k ih=>
    rw [pair,ih];dsimp only;rw [←step]
    simp [Int.mul_ediv_cancel_left,show (k:ℤ)+2≠0 by positivity]

theorem half_product {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (po : Odd p) (qo : Odd q)
    (ne : p≠q) : T ℤ ((p*q-1)/2) ≡ T ℤ ((p-1)/2)*T ℤ ((q-1)/2) [ZMOD (p:ℤ)*q] := by
  have deg : (model (-1:ℤ)).natDegree≤3:=by unfold model;compute_degree
  simpa only [reading,root_specialization] using product_congruence po qo ne deg 1

set_option maxRecDepth 8192 in
private theorem small_values : T ℤ 95%64367=0 ∧ T ℤ 168%191=183 ∧ T ℤ 168%337=303 := by
  rw [←show (pair 95).1=T ℤ 95 from congrArg Prod.fst (pair_correct 95),
    ←show (pair 168).1=T ℤ 168 from congrArg Prod.fst (pair_correct 168)]
  decide +kernel

private instance : Fact (Nat.Prime 337) := ⟨by norm_num1⟩

theorem vanishes : T ℤ 32183 ≡ 0 [ZMOD 64367] := by
  letI : Fact (Nat.Prime 191):=⟨by norm_num1⟩
  have h : T ℤ 32183 ≡ T ℤ 95*T ℤ 168 [ZMOD 64367] := half_product (p:=191) (q:=337)
    (by decide) (by decide) (by decide)
  have z : T ℤ 95 ≡ 0 [ZMOD 64367]:=small_values.1
  simpa only [zero_mul] using h.trans (z.mul_right (T ℤ 168))

theorem all_targets (z : ZMod 337) : ∃u : ℕ→ZMod 337,Follows u ∧
    (∀i<32015,u i=T (ZMod 337) i) ∧ u 32183=z := by
  have non : T (ZMod 337) 168≠0:=by
    rw [←map_T (Int.castRingHom (ZMod 337))]
    change ((T ℤ 168:ℤ):ZMod 337)≠0
    intro eq
    have modEq : T ℤ 168 ≡ 0 [ZMOD 337] := (ZMod.intCast_eq_intCast_iff ..).mp (by simpa using eq)
    have val := small_values.2.2
    change T ℤ 168%337=0%337 at modEq
    omega
  exact ambiguity 95 168 (by decide) non z

end PrimeFactors.CubicHasseTrinomialControl
