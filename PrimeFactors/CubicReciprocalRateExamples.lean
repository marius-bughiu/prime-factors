import PrimeFactors.CubicReciprocalRateGap
import PrimeFactors.PartialOrder
import Mathlib.Tactic.ReduceModChar

/-! Two planted full-width prime products realizing the first two reduced predecessor ratios. -/
namespace PrimeFactors.CubicReciprocalRateExamples

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev highG : ℕ := 2576982697*2^991
abbrev highP : ℕ := 2*highG+1

theorem highP_prime : highP.Prime := by
  let z : ZMod highP := 21158441470254328472445660952781509391516631239735467204631541192632915170175489538381211114885470444142450592260132838700846858580378050139441427499132898801241570334447446135612817519495787626289702737246111501240703964493628522151305973470440460713250060000816128835711994788189891985946545067444391234713
  have half : z^(2^511)=((highP-1:ℕ):ZMod highP) := by
    unfold z highP highG
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^512) (ps:=[2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Covers.cons 512 (by decide : Nat.Prime 2) covers_one
  · rw [show (2:ℕ)^512=2^511*2 by decide +kernel,pow_mul,half]
    decide +kernel
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    rw [show (2:ℕ)^512/2=2^511 by decide +kernel,half]
    decide +kernel

abbrev highQ : ℕ := 3*highG+1

theorem highQ_prime : highQ.Prime := by
  let z : ZMod highQ := 137682391258674647046521755972827104609976077680616565644162359556655345757020991643257639084277230122656671482896650721216468191181721169607239412388492324335980516727614678379050368403071196884298402663768168926699725138953184163390167312212757758027799919635829789074790097255739445478688777454844076021174
  have half : z^(2^511)=((highQ-1:ℕ):ZMod highQ) := by
    unfold z highQ highG
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^512) (ps:=[2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Covers.cons 512 (by decide : Nat.Prime 2) covers_one
  · rw [show (2:ℕ)^512=2^511*2 by decide +kernel,pow_mul,half]
    decide +kernel
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    rw [show (2:ℕ)^512/2=2^511 by decide +kernel,half]
    decide +kernel

theorem high_sizes : 2^1023≤highP ∧ highP<highQ ∧ highQ<2^1024 ∧
    2^2047≤highP*highQ ∧ highP*highQ<2^2048 ∧
    (highP-1).gcd (highQ-1)=highG := by decide +kernel

abbrev nextG : ℕ := 1933149104*2^991
abbrev nextP : ℕ := 3*nextG+1

theorem nextP_prime : nextP.Prime := by
  let z : ZMod nextP := 23809990948741701875110280339553038785308606763874053864247617601517445736786965793605339490149064221225874795555939477538085885093242973558506958165352633795904584573481265925930232955436894419565322692429051294657730653438099437122600660873912493715871762236323534131782424510566371398687668658488457741398
  have half : z^(2^511)=((nextP-1:ℕ):ZMod nextP) := by
    unfold z nextP nextG
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^512) (ps:=[2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Covers.cons 512 (by decide : Nat.Prime 2) covers_one
  · rw [show (2:ℕ)^512=2^511*2 by decide +kernel,pow_mul,half]
    decide +kernel
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    rw [show (2:ℕ)^512/2=2^511 by decide +kernel,half]
    decide +kernel

abbrev nextQ : ℕ := 4*nextG+1

theorem nextQ_prime : nextQ.Prime := by
  let z : ZMod nextQ := 3802805506682691463375337166653442937553335728683061397518310204873094778011892340313320916776037879875915766216285900744967559592420519739417165733163422965214999173483933385509787519755500132384819444199180349655243082936070385637247672154694367485411944168791660761893448333873636631197800713369633933522
  have half : z^(2^511)=((nextQ-1:ℕ):ZMod nextQ) := by
    unfold z nextQ nextG
    reduce_mod_char
  apply prime_of_partial_order_cover z (F:=2^512) (ps:=[2])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact Covers.cons 512 (by decide : Nat.Prime 2) covers_one
  · rw [show (2:ℕ)^512=2^511*2 by decide +kernel,pow_mul,half]
    decide +kernel
  · intro l hl
    simp only [List.mem_singleton] at hl
    subst l
    rw [show (2:ℕ)^512/2=2^511 by decide +kernel,half]
    decide +kernel

theorem next_sizes : 2^1023≤nextP ∧ nextP<nextQ ∧ nextQ<2^1024 ∧
    2^2047≤nextP*nextQ ∧ nextP*nextQ<2^2048 ∧
    (nextP-1).gcd (nextQ-1)=nextG := by decide +kernel

open CubicReciprocalRateGap CubicCoefficientPopulation

/-- Both sides of the separated constant are attained to the finite error
at the target width, using the genuine prime products above. -/
theorem observed_bands (b : Bool) :
    let L:=(2:ℚ)^1006
    (L/(36*L+1))^2<rate b (highP,highQ) ∧ rate b (highP,highQ)<(L/(36*L-1))^2 ∧
    (L/(72*L+1))^2<rate b (nextP,nextQ) ∧ rate b (nextP,nextQ)<(L/(72*L-1))^2 := by
  have highBand:=full_width_precision highP_prime highQ_prime high_sizes.2.1 high_sizes.1 high_sizes.2.2.1 b
  have nextBand:=full_width_precision nextP_prime nextQ_prime next_sizes.2.1 next_sizes.1 next_sizes.2.2.1 b
  have yes : high (highP*highQ):=(square_iff highP_prime highQ_prime high_sizes.2.1).mpr ⟨highG,rfl,rfl⟩
  have no : ¬high (nextP*nextQ):=by
    intro hit
    obtain ⟨g,P,Q⟩:=(square_iff nextP_prime nextQ_prime next_sizes.2.1).mp hit
    have neq : 2*nextQ+1≠3*nextP:=by decide +kernel
    exact neq (by omega)
  simp only [if_pos yes] at highBand
  simp only [if_neg no] at nextBand
  exact ⟨highBand.1.1,highBand.1.2,nextBand.2 ⟨nextG,rfl,rfl⟩,nextBand.1⟩

end PrimeFactors.CubicReciprocalRateExamples
