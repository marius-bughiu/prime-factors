import PrimeFactors.SquareRootPhasePopulation

/-!
# Affine predictors with an encoded prime

Fix the greatest 1,024-bit prime Q in the eligible population. The rational
affine function of N with slope 1/Q and intercept Q returns the factor sum for
every eligible product whose larger prime is Q. Its coefficients supply Q.
The population lower bound counts products sharing that particular prime.
-/

namespace PrimeFactors.AffineProductExamples
open Finset MixedPrefixSample
set_option exponentiation.threshold 4096

/-- Ordered eligible pairs with larger prime q. -/
noncomputable def fiber (q : ℕ) := eligible.filter fun z => z.2=q

/-- The rational affine function has exact division, including off the chosen fiber. -/
noncomputable def predict (a b : ℚ) (q n : ℕ) : ℚ := (a/q)*n+b*q

theorem weighted_exact (a b : ℚ) {q p : ℕ} (qp : 0<q) :
    predict a b q (p*q) = a*p+b*q := by
  have h : (q:ℚ)≠0 := by exact_mod_cast qp.ne'
  unfold predict
  push_cast
  field_simp
  ring

private theorem upper_supply : 2^1011 < upperPrimes.card-1 := by
  have h := ChebyshevPrimeSample.prime_count
  change 11*X<35500*(upperPrimes.card-1) at h
  have small : 35500*2^1011≤11*X := by decide +kernel
  omega

private theorem inhabited : primes.Nonempty := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<upperPrimes.card by have := upper_supply; omega)
  exact ⟨u,(mem_filter.mp hu).1⟩

/-- A specific prime, characterized by its position in the finite prime set. -/
noncomputable def greatest := primes.max' inhabited

theorem greatest_spec : greatest∈primes ∧ ∀ p∈primes,p≤greatest :=
  ⟨max'_mem ..,fun p hp => le_max' _ p hp⟩

private theorem eligible_iff {p q : ℕ} : (p,q)∈eligible ↔
    p∈primes ∧ q∈primes ∧ p<q ∧ 2*X^2≤p*q := by
  change (p,q)∈(ordered (fun _ => True)).filter _ ↔ _
  rw [mem_filter,mem_ordered]
  simp only [and_true]
  exact ⟨fun ⟨⟨pm,qm,_,sz⟩,h⟩ => ⟨pm,qm,h,sz⟩,
    fun ⟨pm,qm,h,sz⟩ => ⟨⟨pm,qm,h.ne,sz⟩,h⟩⟩

private noncomputable def partners := primes.filter fun p =>
  p<greatest ∧ 2*X^2≤p*greatest

private theorem mem_partners {p : ℕ} : p∈partners ↔ p∈primes ∧ p<greatest ∧ 2*X^2≤p*greatest := mem_filter
private theorem mem_fiber {q : ℕ} {z : ℕ×ℕ} : z∈fiber q ↔ z∈eligible ∧ z.2=q := mem_filter
private theorem mem_upper {p : ℕ} : p∈upperPrimes ↔ p∈primes ∧ 283*X≤200*p := mem_filter
private theorem greatest_prime : greatest.Prime := (mem_filter.mp greatest_spec.1).2

attribute [local irreducible] primes upperPrimes sample ordered eligible greatest partners fiber

private theorem partners_count : partners.card=(fiber greatest).card := by
  apply card_nbij' (fun p => (p,greatest)) Prod.fst
  · intro p hp
    obtain ⟨hm,low,size⟩ := mem_partners.mp hp
    exact mem_fiber.mpr ⟨eligible_iff.mpr ⟨hm,greatest_spec.1,low,size⟩,rfl⟩
  · rintro ⟨p,q⟩ hz
    obtain ⟨he,hq⟩ := mem_fiber.mp hz
    change q=greatest at hq
    subst q
    obtain ⟨hm,_,low,size⟩ := eligible_iff.mp he
    exact mem_partners.mpr ⟨hm,low,size⟩
  · intro _ _; rfl
  · rintro ⟨p,q⟩ hz
    exact Prod.ext rfl (mem_fiber.mp hz).2.symm

private theorem no_self : greatest∉partners := fun h => (mem_partners.mp h).2.1.false

private theorem upper_included : upperPrimes ⊆ insert greatest partners := by
  intro p hp
  obtain ⟨pm,large⟩ := mem_upper.mp hp
  rcases lt_or_eq_of_le (greatest_spec.2 p pm) with h|rfl
  · apply mem_insert_of_mem
    apply mem_partners.mpr
    refine ⟨pm,h,?_⟩
    have sq := Nat.mul_le_mul large large
    have size : 2*X^2≤p*p := by nlinarith only [sq,Nat.zero_le (X*X)]
    exact size.trans (Nat.mul_le_mul_left _ h.le)
  · exact mem_insert_self _ _

/-- Both primes in an eligible pair are either Q or eligible partners of Q. -/
private theorem ordered_inside :
    ordered (fun _ => True) ⊆ (insert greatest partners).offDiag := by
  rintro ⟨p,q⟩ hz
  obtain ⟨pm,qm,ne,size,_⟩ := mem_ordered.mp hz
  have endpoint (a b : ℕ) (am : a∈primes) (bm : b∈primes) (sz : 2*X^2≤a*b) :
      a∈insert greatest partners := by
    rcases lt_or_eq_of_le (greatest_spec.2 a am) with h|rfl
    · exact mem_insert_of_mem (mem_partners.mpr ⟨am,h,sz.trans (Nat.mul_le_mul_left _ (greatest_spec.2 b bm))⟩)
    · exact mem_insert_self _ _
  exact mem_offDiag.mpr ⟨endpoint p q pm qm size,endpoint q p qm pm (by simpa [mul_comm] using size),ne⟩

private theorem double_count : 2*eligible.card≤primes.card*partners.card := by
  have in_primes : insert greatest partners ⊆ primes := by
    intro p hp
    rcases mem_insert.mp hp with rfl|in_partners
    · exact greatest_spec.1
    · exact (mem_partners.mp in_partners).1
  have h := card_le_card ordered_inside
  rw [two_orders,←eligible,offDiag_card,card_insert_of_not_mem no_self] at h
  rw [show (partners.card+1)*(partners.card+1)-(partners.card+1)=(partners.card+1)*partners.card by rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]] at h
  have cap := card_le_card in_primes
  rw [card_insert_of_not_mem no_self] at cap
  calc
    2*eligible.card ≤ (partners.card+1)*partners.card := h
    _ ≤ primes.card*partners.card := Nat.mul_le_mul_right _ cap

/-- The lcm gains at least one full factor p for each prime X < p < 2X,
in addition to retaining the prime powers it already had at X. -/
private theorem lcm_growth :
    ChebyshevPrimePowers.L X * X^primes.card ≤ ChebyshevPrimePowers.L (2*X) := by
  let S (n : ℕ) := (range (n+1)).filter Nat.Prime
  let f := fun p => p^(Nat.log p (2*X))
  have pm {p} (h : p∈primes) : X<p ∧ p<2*X ∧ p.Prime := by
    obtain ⟨⟨low,hi⟩,pr⟩ : (X≤p ∧ p<2*X) ∧ p.Prime := by simpa [primes] using h
    have comp : ¬X.Prime := Nat.Prime.not_prime_pow (by decide : 2≤1023)
    exact ⟨lt_of_le_of_ne low (fun e => comp (e ▸ pr)),hi,pr⟩
  have old : ChebyshevPrimePowers.L X ≤ ∏ p∈S X, f p := by
    apply prod_le_prod'
    intro p hp
    exact Nat.pow_le_pow_right (mem_filter.mp hp).2.pos (Nat.log_mono_right (by omega))
  have new : X^primes.card ≤ ∏ p∈primes, f p := by
    rw [←prod_const]
    apply prod_le_prod'
    intro p hp
    obtain ⟨low,hi,pr⟩ := pm hp
    have exponent : 1≤Nat.log p (2*X) := Nat.le_log_of_pow_le pr.one_lt (by simpa using hi.le)
    exact low.le.trans (by simpa [f] using Nat.pow_le_pow_right pr.pos exponent)
  have disjoint : Disjoint (S X) primes := disjoint_left.mpr fun p a b =>
    (Nat.not_lt.mpr (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp a).1))) (pm b).1
  have incl : S X ∪ primes ⊆ S (2*X) := by
    intro p hp
    apply mem_filter.mpr
    rcases mem_union.mp hp with old | this
    · obtain ⟨range,pr⟩ := mem_filter.mp old
      exact ⟨mem_range.mpr (by have := mem_range.mp range; omega),pr⟩
    · exact ⟨mem_range.mpr (by have := (pm this).2.1; omega),(pm this).2.2⟩
  calc
    _ ≤ (∏ p∈S X, f p)*(∏ p∈primes, f p) := Nat.mul_le_mul old new
    _ = ∏ p∈S X ∪ primes, f p := (prod_union disjoint).symm
    _ ≤ ∏ p∈S (2*X), f p := prod_le_prod_of_subset_of_one_le' incl
      (fun p h _ => Nat.one_le_pow _ _ (mem_filter.mp h).2.pos)
    _ = _ := rfl

/-- Checked Chebyshev bounds at both dyadic endpoints reduce the elementary
1023·P ≤ 2X bound to 102300·P < 191X. -/
theorem prime_cap : 102300*primes.card<191*X := by
  let m := X/30
  have low := (ChebyshevPrimePowers.lower m).trans (Nat.mul_le_mul_left _
    (ChebyshevPrimePowers.L_mono (show 30*m≤X by dsimp [m]; omega)))
  have high := ChebyshevPrimeSample.upper ChebyshevPrimePowers.L ChebyshevPrimePowers.L_mono
    (fun _ h => ChebyshevPrimePowers.L_crude h) ChebyshevPrimePowers.step 7 (2*X) (by decide +kernel)
  have mid : 2^(39*m+1023*primes.card) ≤ 2^(32768+ChebyshevPrimeSample.budget 7 (2*X)) := calc
    _ = 2^(39*m)*X^primes.card := by rw [pow_add,pow_mul 2 1023 primes.card,X]
    _ ≤ (2^32768*ChebyshevPrimePowers.L X)*X^primes.card := Nat.mul_le_mul_right _ low
    _ = 2^32768*(ChebyshevPrimePowers.L X*X^primes.card) := Nat.mul_assoc ..
    _ ≤ 2^32768*2^ChebyshevPrimeSample.budget 7 (2*X) :=
      Nat.mul_le_mul_left _ (lcm_growth.trans high)
    _ = _ := (pow_add ..).symm
  have exponents := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp mid
  have bound : 100*(32768+ChebyshevPrimeSample.budget 7 (2*X)) < 100*(39*m)+191*X := by decide +kernel
  omega

/-- This count is unconditional and all these products have the same larger prime. -/
theorem population : 2^1011 < (fiber greatest).card := by
  have h := card_le_card upper_included
  rw [card_insert_of_not_mem no_self,partners_count] at h
  have := upper_supply
  omega

/-- Lower bound for the fraction of all sorted eligible pairs in this one fiber. -/
theorem share : 204600*eligible.card<191*X*(fiber greatest).card := by
  rw [←partners_count]
  have d := Nat.mul_le_mul_left 102300 double_count
  have pos : 0<partners.card := by rw [partners_count]; exact (by decide +kernel : 0<2^1011).trans population
  have c := Nat.mul_lt_mul_of_pos_right prime_cap pos
  nlinarith only [d,c]

theorem dyadic_share : eligible.card<2^1013*(fiber greatest).card := by
  have pos := population
  have room : 191*X<204600*2^1013 := by decide +kernel
  have step := Nat.mul_lt_mul_of_pos_right room (show 0<(fiber greatest).card by omega)
  have h := share
  nlinarith only [step,h]

/-- On this population the rational affine sum decoder is exact precisely when
the product contains the encoded prime. The greatest prime can occur only second. -/
theorem exact_iff {p q : ℕ} (he : (p,q)∈eligible) :
    predict 1 1 greatest (p*q)=(p:ℚ)+q ↔ (p,q)∈fiber greatest := by
  obtain ⟨_,qm,ord,_⟩ := eligible_iff.mp he
  have qg := greatest_spec.2 q qm
  have gp := greatest_prime.pos
  constructor
  · intro eqn
    have gn : (greatest:ℚ)≠0 := by exact_mod_cast gp.ne'
    have below : (p:ℚ)<greatest := by exact_mod_cast ord.trans_le qg
    have identity : ((greatest:ℚ)-p)*(greatest-q)=0 := by
      unfold predict at eqn
      push_cast at eqn
      field_simp [gn] at eqn
      nlinarith only [eqn]
    have same : (greatest:ℚ)=q := sub_eq_zero.mp ((mul_eq_zero.mp identity).resolve_left (sub_pos.mpr below).ne')
    exact mem_fiber.mpr ⟨he,by exact_mod_cast same.symm⟩
  · intro hit
    have same : q=greatest := (mem_fiber.mp hit).2
    subst q
    simpa using weighted_exact 1 1 (p:=p) gp

/-- The first K primes of the upper interval can pair with the following J.
Each of the J decoders stores its own larger prime. -/
theorem many_fibers {K J : ℕ} (room : K+J≤upperPrimes.card) :
    ∃ Q : Finset ℕ, Q⊆upperPrimes ∧ Q.card=J ∧ ∀ q∈Q, K≤(fiber q).card := by
  classical
  let rank := upperPrimes.orderEmbOfFin rfl
  let small (i : Fin K) : Fin upperPrimes.card := ⟨i,by have := i.isLt; omega⟩
  let large (j : Fin J) : Fin upperPrimes.card := ⟨K+j,by have := j.isLt; omega⟩
  let high : Fin J ↪ ℕ := ⟨fun j => rank (large j),by
    intro i j h
    have ee := congrArg Fin.val (rank.injective h)
    dsimp only [large] at ee
    exact Fin.ext (Nat.add_left_cancel ee)⟩
  refine ⟨univ.map high, ?_, by simp, ?_⟩
  · intro q hq
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    exact upperPrimes.orderEmbOfFin_mem rfl (large j)
  · intro q hq
    obtain ⟨j,_,rfl⟩ := mem_map.mp hq
    let pair (i : Fin K) := (rank (small i),high j)
    have inside (i : Fin K) : pair i∈fiber (high j) := by
      have sl := mem_upper.mp (upperPrimes.orderEmbOfFin_mem rfl (small i))
      have sh := mem_upper.mp (upperPrimes.orderEmbOfFin_mem rfl (large j))
      have less : rank (small i)<high j := by
        apply rank.strictMono
        change (i:ℕ)<K+j
        omega
      apply mem_fiber.mpr
      refine ⟨eligible_iff.mpr ⟨sl.1,sh.1,less,?_⟩,rfl⟩
      have sz := Nat.mul_le_mul sl.2 sh.2
      change 2*X^2≤rank (small i)*rank (large j)
      nlinarith only [sz,Nat.zero_le (X*X)]
    have inj : Set.InjOn pair (↑(univ : Finset (Fin K)) : Set (Fin K)) := by
      intro i _ j _ eqn
      have vals := congrArg Fin.val (rank.injective (congrArg Prod.fst eqn))
      exact Fin.ext vals
    simpa only [card_univ,Fintype.card_fin] using
      card_le_card_of_injOn (s:=univ) (t:=fiber (high j)) pair (fun i _ => inside i) inj

/-- More than 2^1010 choices of encoded prime each work on more than 2^1010
eligible products. Distinct larger-prime fibers are disjoint. -/
theorem large_family : ∃ Q : Finset ℕ, Q⊆upperPrimes ∧ 2^1010<Q.card ∧
    ∀ q∈Q, 2^1010<(fiber q).card := by
  have supply := upper_supply
  have two : 2^1010+2^1010=(2:ℕ)^1011 := by decide +kernel
  obtain ⟨Q,sub,num,each⟩ := many_fibers (K:=2^1010+1) (J:=2^1010+1) (by omega)
  exact ⟨Q,sub,by omega, fun q hq => each q hq⟩

/-- Two classroom products share the supplied larger prime 13. -/
theorem classroom : Nat.Prime 7 ∧ Nat.Prime 11 ∧ Nat.Prime 13 ∧
    7*13=91 ∧ 11*13=143 ∧ predict 1 1 13 91=20 ∧ predict 1 1 13 143=24 := by
  norm_num [predict]

end PrimeFactors.AffineProductExamples
