import PrimeFactors.DegenerateCosetWindow
import Mathlib.Data.Nat.Choose.Factorization

/-! Multiplying one supplied square-class representative by small prime squares
produces many distinct targets modulo `T`. An independent CRT choice modulo
seven makes the unique optimal projected pair on every resulting lane degenerate.
The prime count uses the central binomial coefficient without enumerating a sieve. -/
namespace PrimeFactors.ScaledCosetPopulation
open Finset DegenerateCosetWindow
set_option exponentiation.threshold 2048

/-- Prime scalars up to and including `X`. -/
noncomputable def primesTo (X : ℕ) : Finset ℕ := (range (X+1)).filter Nat.Prime

/-- Bound every prime-power contribution to the middle binomial coefficient
by `2n`. Its exponential lower bound then forces many distinct primes. -/
theorem dyadic_prime_count (d : ℕ) (large : 4≤2^d) :
    2^(d+1) < d+(d+1)*(primesTo (2^(d+1))).card := by
  let n := 2^d
  let S := primesTo (2*n)
  have factor : (∏ p ∈ S, p^n.centralBinom.factorization p)=n.centralBinom := by
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ h
    contrapose! h
    rw [Nat.factorization_eq_zero_of_non_prime _ h,pow_zero]
  have upper : n.centralBinom ≤ (2*n)^S.card := by
    rw [←factor,← prod_const]
    apply prod_le_prod' fun p _ => ?_
    exact Nat.pow_factorization_choose_le (by dsimp [n]; positivity : 0<2*n)
  have identity : 2*n=2^(d+1) := by simp [n,pow_succ,mul_comm]
  have card : S.card=(primesTo (2^(d+1))).card := by dsimp [S]; rw [identity]
  rw [←card,←identity]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
  calc
    2^(2*n) = 4^n := by rw [pow_mul]; rfl
    _ < n*n.centralBinom := Nat.four_pow_lt_mul_centralBinom n large
    _ ≤ n*(2*n)^S.card := Nat.mul_le_mul_left n upper
    _ = _ := by rw [pow_add,pow_mul,←identity]

/-- Regardless of the factorization of `T`, at most 62 scalars in the list
can be removed by its prime divisors. -/
noncomputable def scales (T : ℕ) : Finset ℕ := primesTo (2^26) \ T.primeFactors

theorem scale_count {T : ℕ} (pos : 0<T) (odd : Odd T) (hi : T<2^410) :
    2581048 ≤ (scales T).card := by
  have num := dyadic_prime_count 25 (by decide)
  have omitted := ProjectedSlopeMenuPopulation.prime_budget pos odd hi
  have total := Finset.card_le_card_sdiff_add_card (s:=primesTo (2^26)) (t:=T.primeFactors)
  norm_num only [Nat.reduceAdd] at num
  change (primesTo (2^26)).card ≤ (scales T).card + T.primeFactors.card at total
  rw [show 2^26=67108864 by decide] at total
  omega

private theorem of_scale {T b : ℕ} (pos : 0<T) (hb : b∈scales T) :
    b.Prime ∧ b≤2^26 ∧ b.Coprime T := by
  obtain ⟨hl,hm⟩ := mem_sdiff.mp hb
  obtain ⟨bound,prime⟩ := mem_filter.mp hl
  exact ⟨prime,Nat.lt_succ_iff.mp (mem_range.mp bound),prime.coprime_iff_not_dvd.mpr
    (fun d => hm ((Nat.mem_primeFactors_of_ne_zero pos.ne').mpr ⟨prime,d⟩))⟩

/-- The properties of the signed optimum at the natural square-root cap. -/
def Forced (T N j E : ℕ) : Prop :=
  0<E ∧ E<2^193 ∧ j.Coprime (7*T) ∧ j^2 ≡ E*N [MOD T] ∧
  ForcedSeven N T j E

/-- Actual canonical unit lanes with a certified optimum; a lane is counted once. -/
noncomputable def lanes (T N : ℕ) : Finset ℕ := by
  classical
  exact (range (7*T)).filter (fun j => ∃ E, Forced T N j E)

private theorem realize {T N e j₀ b : ℕ} (size : 2^406≤T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (cop : Nat.Coprime 7 T) (ep : 0<e) (ju : j₀.Coprime T)
    (sq : j₀^2 ≡ e*N [MOD T]) (bp : 0<b) (bu : b.Coprime T) (boundE : e*b^2<2^193) :
    ∃ j : ℕ, j<7*T ∧ Forced T N j (e*b^2) := by
  have pos : 0<T := by omega
  let E := e*b^2
  have epos : 0<E := Nat.mul_pos ep (pow_pos bp _)
  have congr : (b*j₀)^2 ≡ E*N [MOD T] := by
    rw [mul_pow,show E*N=b^2*(e*N) by dsimp [E]; ring]
    exact sq.mul_left _
  obtain ⟨j,bound,unitJ,same,diff⟩ := SmallCosetSlopeWitness.lift_seven pos cop
    (Nat.coprime_mul_iff_left.mpr ⟨bu,ju⟩) congr
  exact ⟨j,bound,epos,boundE,unitJ,same,from_witness size hi unit epos
    (boundE.trans (by decide : 2^193<2^199)) unitJ same diff⟩

/-- Every positive unit scalar whose target remains below the cutoff gives
a distinct forced lane. This applies to any supplied finite scalar set. -/
theorem of_scalars {T N e j₀ : ℕ} (size : 2^406≤T) (hi : 7*T<2^410) (unit : N.Coprime T)
    (cop : Nat.Coprime 7 T) (ep : 0<e) (ju : j₀.Coprime T) (sq : j₀^2 ≡ e*N [MOD T])
    (S : Finset ℕ) (valid : ∀ b∈S, 0<b ∧ b.Coprime T ∧ e*b^2<2^193) :
    S.card ≤ (lanes T N).card := by
  classical
  have each (b : ↥S) : ∃ j, j<7*T ∧ Forced T N j (e*b.val^2) := by
    obtain ⟨pos,bu,bound⟩ := valid b b.property
    exact realize size hi unit cop ep ju sq pos bu bound
  choose j data using each
  let pick (b : ↥S) : ↥(lanes T N) :=
    ⟨j b,mem_filter.mpr ⟨mem_range.mpr (data b).1,_,(data b).2⟩⟩
  have inj : Function.Injective pick := by
    intro b c eq
    have same : j b=j c := congrArg Subtype.val eq
    have left := (data b).2.2.2.2.1
    have right := (data c).2.2.2.2.1
    rw [same] at left
    have congr := Nat.ModEq.cancel_right_of_coprime unit.symm (left.symm.trans right)
    have exactEq := congr.eq_of_lt_of_lt ((data b).2.2.1.trans_le (by omega)) ((data c).2.2.1.trans_le (by omega))
    have powers := Nat.eq_of_mul_eq_mul_left ep exactEq
    exact Subtype.ext ((Nat.pow_left_injective (by decide : 2≠0)) powers)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj

/-- The selected prime scalars are all units and keep the target below `2^193`. -/
theorem of_representative {T N e j₀ : ℕ} (size : 2^406≤T) (hi : 7*T<2^410) (unit : N.Coprime T)
    (cop : Nat.Coprime 7 T) (ep : 0<e) (short : e<2^141) (ju : j₀.Coprime T)
    (sq : j₀^2 ≡ e*N [MOD T]) : (scales T).card ≤ (lanes T N).card := by
  apply of_scalars size hi unit cop ep ju sq
  intro b hb
  obtain ⟨prime,small,bu⟩ := of_scale (by omega) hb
  exact ⟨prime.pos,bu,(Nat.mul_lt_mul_of_lt_of_le short (Nat.pow_le_pow_left small 2) (by positivity)).trans_eq (by decide)⟩

/-- On every odd 410-bit modulus of the form `7T` with `7` coprime to `T`,
the specified least-prime-in-a-coset bound forces at least 2,581,048 distinct
unit lanes with the same separation. They need not be true factor lanes. -/
theorem population {T N : ℕ} (odd : Odd T) (lo : 2^409≤7*T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (cop : Nat.Coprime 7 T) (least : SmallCosetSlopeWitness.LeastCosetBound T) :
    2581048 ≤ (lanes T N).card := by
  have size : 2^406≤T := by omega
  obtain ⟨e,j,ep,short,_,_,ju,sq⟩ := SmallCosetSlopeWitness.full_width odd size (by omega) unit least
  exact (scale_count (by omega) odd (by omega)).trans (of_representative size hi unit cop ep.pos short ju sq)

/-- If `T` is prime, every integer scalar from one through `2^41` is a unit.
Treviño's published bound makes the initial representative smaller than `2^111`,
so all `2^41` scalars still give distinct targets below `2^193`. -/
theorem prime_population {T N : ℕ} (prime : T.Prime) (lo : 2^409≤7*T) (hi : 7*T<2^410)
    (unit : N.Coprime T) (published : PrimeCompanionSlope.TrevinoBound T) :
    2^41 ≤ (lanes T N).card := by
  have size : 2^406≤T := by omega
  obtain ⟨e,j,choice,short,_,_,ju,sq,_⟩ := PrimeCompanionSlope.with_seven prime size (by omega) unit published
  have ep : 0<e := choice.elim (fun h => h ▸ Nat.zero_lt_one) Nat.Prime.pos
  have cop : Nat.Coprime 7 T := (Nat.coprime_primes (by decide) prime).mpr (by omega)
  have cap := of_scalars size hi unit cop ep (Nat.coprime_mul_iff_right.mp ju).2 sq (Icc 1 (2^41))
  rw [Nat.card_Icc] at cap
  apply cap
  intro b hb
  obtain ⟨bp,bmax⟩ := mem_Icc.mp hb
  have bu := (prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bp (by omega : b<T))).symm
  exact ⟨bp,bu,(Nat.mul_lt_mul_of_lt_of_le short (Nat.pow_le_pow_left bmax 2) (by positivity)).trans_eq (by decide)⟩

end PrimeFactors.ScaledCosetPopulation
