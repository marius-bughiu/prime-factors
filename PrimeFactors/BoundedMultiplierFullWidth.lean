import PrimeFactors.BoundedMultiplierPrimeControl
import PrimeFactors.InitialPowerMultiplierMenu
import PrimeFactors.ShiftedPowerMenuCeiling

/-! Simultaneous success rate for the entire bounded shifted-power menu on
one certified, deliberately constructed 2,048-bit input. -/
namespace PrimeFactors.BoundedMultiplierFullWidth

open Finset OptimalShiftedPowerMultiplier FermatPowerBirthday BoundedMultiplierPrimeControl
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxRecDepth 8192

/-- The denominator of our probability is all original units of the public
modulus. A unit is counted once if some allowed multiplier gives a proper gcd. -/
noncomputable def successes (n T : ℕ) [NeZero n] : Finset (ZMod n)ˣ :=
  univ.filter (fun u => ∃ k∈Set.Icc 1 T, u∈properSeeds n k)

theorem mem_successes {n T : ℕ} [NeZero n] {u : (ZMod n)ˣ} :
    u∈successes n T ↔ ∃ k∈Set.Icc 1 T, u∈properSeeds n k := by simp [successes]

private def exponents (n T : ℕ) : Set ℕ := (fun k => (n-1)*k) '' Set.Icc 1 T

/-- The event on the original seed is exactly the event of a split between
its two CRT coordinates for one multiplier in the range. -/
private theorem crt_count {P Q : ℕ} [Fact P.Prime] [Fact Q.Prime] (lt : P<Q) (T : ℕ) :
    (successes (P*Q) T).card =
      (ShiftedPowerMenuCeiling.proper (ZMod P)ˣ (ZMod Q)ˣ (exponents (P*Q) T)).card := by
  let e := crt (Fact.out : P.Prime) (Fact.out : Q.Prime) lt.ne
  apply card_bijective e e.bijective
  intro u
  rw [mem_successes]
  simp only [ShiftedPowerMenuCeiling.proper,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨_,⟨k,hk,rfl⟩,(separates lt k u).mp h⟩
  · rintro ⟨_,⟨k,hk,rfl⟩,h⟩
    exact ⟨k,hk,(separates lt k u).mpr h⟩

/-- The two protected primes exclude every positive multiplier through `T`
if they already exceed `T` and neither divides the public predecessor. -/
theorem bound {P Q A B T : ℕ} [Fact P.Prime] [Fact Q.Prime] (lt : P<Q)
    (ap : A.Prime) (bp : B.Prime) (ad : A∣P-1) (bd : B∣Q-1)
    (an : ¬A∣P*Q-1) (bn : ¬B∣P*Q-1) (atop : T<A) (btop : T<B) :
    (((successes (P*Q) T).card : ℚ)+1)/Fintype.card (ZMod (P*Q))ˣ ≤ ShiftedPowerMenuCeiling.ceiling A B := by
  have excludes {c : ℕ} (cp : c.Prime) (cn : ¬c∣P*Q-1) (ct : T<c) {v : ℕ}
      (hv : v∈exponents (P*Q) T) : c.Coprime v := by
    obtain ⟨k,hk,rfl⟩ := hv
    exact cp.coprime_iff_not_dvd.mpr (fun z => (cp.dvd_mul.mp z).elim cn
      (Nat.not_dvd_of_pos_of_lt hk.1 (hk.2.trans_lt ct)))
  have cap := ShiftedPowerMenuCeiling.proper_bound (ZMod P)ˣ (ZMod Q)ˣ (K:=exponents (P*Q) T)
    (by simpa only [ZMod.card_units] using ad) (by simpa only [ZMod.card_units] using bd)
    (fun _ hv => ⟨excludes ap an atop hv,excludes bp bn btop hv⟩)
  rw [crt_count lt,SingleBaseRepeat.unit_count Fact.out Fact.out lt.ne,Nat.cast_mul]
  simpa only [ZMod.card_units] using cap

local instance : Fact p.Prime := ⟨p_prime⟩
local instance : Fact q.Prime := ⟨q_prime⟩
local instance : NeZero N := ⟨(Nat.mul_pos p_prime.pos q_prime.pos).ne'⟩

/-- On the certified input, fewer than one original unit in `2^1009`
works for even one of the `2^1010` allowed multipliers. -/
theorem rare : ((successes N (2^1010)).card : ℚ)/Fintype.card (ZMod N)ˣ < 1/(2:ℚ)^1009 := by
  obtain ⟨ld,md,ln,mn,tl,tm⟩ := protection
  have cap : (((successes N (2^1010)).card : ℚ)+1)/Fintype.card (ZMod N)ˣ ≤ ShiftedPowerMenuCeiling.ceiling L M :=
    bound ordered L_prime M_prime ld md ln mn tl tm
  have drop : ((successes N (2^1010)).card : ℚ)/Fintype.card (ZMod N)ˣ ≤ ShiftedPowerMenuCeiling.ceiling L M :=
    (div_le_div_of_nonneg_right (by linarith : ((successes N (2^1010)).card : ℚ) ≤ _ + 1)
      (Nat.cast_nonneg (Fintype.card (ZMod N)ˣ))).trans cap
  have reciprocal {c : ℕ} (h : 2^1010<c) : 1/(c:ℚ)<1/(2:ℚ)^1010 :=
    one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast h)
  have overlap : 0 ≤ 1/((L:ℚ)*M) := by positivity
  apply drop.trans_lt
  unfold ShiftedPowerMenuCeiling.ceiling
  have twice : 1/(2:ℚ)^1010+1/(2:ℚ)^1010=1/(2:ℚ)^1009 := by norm_num
  linarith only [reciprocal tl,reciprocal tm,overlap,twice]

private theorem same_interval (T : ℕ) : (successes N T).card =
    (SharedMultiplierMenu.hits (ZMod p)ˣ (ZMod q)ˣ (N-1) (Icc 1 T)).card := by
  rw [show (successes N T).card=_ from crt_count ordered T]
  apply congrArg Finset.card
  ext z
  rw [SharedMultiplierMenu.mem_hits]
  simp only [ShiftedPowerMenuCeiling.proper,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨k,hk,rfl⟩,sep⟩
    exact ⟨k,mem_Icc.mpr hk,by simpa only [←pow_mul] using sep⟩
  · rintro ⟨k,hk,sep⟩
    exact ⟨_,⟨k,mem_Icc.mp hk,rfl⟩,by simpa only [pow_mul] using sep⟩

private theorem hits_and_failures (G H : Type*) [Group G] [Group H] [Fintype G] [Fintype H]
    [IsCyclic G] [IsCyclic H] (E T : ℕ) (tp : 0<T)
    (cop : (SharedMultiplierMenu.residual (Fintype.card G) E).Coprime (SharedMultiplierMenu.residual (Fintype.card H) E)) :
    (Fintype.card G).gcd E * (Fintype.card H).gcd E *
      (InitialPowerMultiplierMenu.lateSize (SharedMultiplierMenu.residual (Fintype.card G) E) T *
       InitialPowerMultiplierMenu.lateSize (SharedMultiplierMenu.residual (Fintype.card H) E) T + 1) +
       (SharedMultiplierMenu.hits G H E (Icc 1 T)).card = Fintype.card G * Fintype.card H := by
  rw [← InitialPowerMultiplierMenu.cyclic_failures G H E T tp cop,
    card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_prod]

/-- The neutral powered pair has 22² original preimages. Every other
failure has local powered orders above the horizon on both sides. -/
theorem exact_count : (successes N (2^1010)).card = 22^2*(569*513*(L+M-1)-1) := by
  let E := N-1
  let T : ℕ := 2^1010
  have left : (p-1).gcd E=22 := by decide +kernel
  have right : (q-1).gcd E=22 := by decide +kernel
  have r : SharedMultiplierMenu.residual (Fintype.card (ZMod p)ˣ) E=569*L := by
    rw [SharedMultiplierMenu.residual,ZMod.card_units,left,sides.2.1]
  have s : SharedMultiplierMenu.residual (Fintype.card (ZMod q)ˣ) E=513*M := by
    rw [SharedMultiplierMenu.residual,ZMod.card_units,right,sides.2.2]
  have cop : (569*L).Coprime (513*M) := by decide +kernel
  have total := hits_and_failures (ZMod p)ˣ (ZMod q)ˣ E T
    (Nat.two_pow_pos _) (by rwa [r,s])
  rw [r,s,ZMod.card_units,ZMod.card_units,left,right,
    InitialPowerMultiplierMenu.lateSize_large_prime (by decide : 0<569) (by decide +kernel : 569≤T)
      protection.2.2.2.2.1 L_prime,
    InitialPowerMultiplierMenu.lateSize_large_prime (by decide : 0<513) (by decide +kernel : 513≤T)
      protection.2.2.2.2.2 M_prime] at total
  rw [same_interval]
  exact Nat.add_left_cancel (total.trans (by decide +kernel))

/-- Exact probability for uniform original units. The final term removes
those whose two common first powers already equal one. -/
theorem exact_fraction : ((successes N (2^1010)).card : ℚ)/Fintype.card (ZMod N)ˣ =
    ShiftedPowerMenuCeiling.ceiling L M - 1/((569*(L:ℚ))*(513*M)) := by
  rw [exact_count,show Fintype.card (ZMod N)ˣ=(p-1)*(q-1) from SingleBaseRepeat.unit_count p_prime q_prime ordered.ne]
  decide +kernel

private theorem orient {d e a b U V T k : ℕ} (uPrime : U.Prime) (vPrime : V.Prime)
    (smallA : 0<a) (aT : a≤T) (ut : T<U) (vt : T<V) (cop : a.Coprime b)
    (dr : d∣a*U) (es : e∣b*V) (pos : 0<k) (kt : k≤T) (yes : d∣k) (no : ¬e∣k) :
    d∣a ∧ ¬e∣a := by
  have remove {n m c j : ℕ} (cp : c.Prime) (jpos : 0<j) (jsmall : j<c) (h : n∣m*c) (jdiv : n∣j) : n∣m :=
    (cp.coprime_iff_not_dvd.mpr (fun z => Nat.not_dvd_of_pos_of_lt jpos jsmall (z.trans jdiv))).symm.dvd_of_dvd_mul_right h
  refine ⟨remove uPrime pos (kt.trans_lt ut) dr yes,?_⟩
  intro ea
  have eb := remove vPrime smallA (aT.trans_lt vt) es ea
  have one := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd ea eb)
  exact no (by rw [one]; exact one_dvd k)

private theorem two_test_reduction {P Q a b U V T : ℕ} [Fact P.Prime] [Fact Q.Prime]
    (lt : P<Q) (uPrime : U.Prime) (vPrime : V.Prime) (aPos : 0<a) (bPos : 0<b) (aT : a≤T) (bT : b≤T)
    (ut : T<U) (vt : T<V) (cop : a.Coprime b) (pr : side P Q=a*U) (qs : side Q P=b*V) :
    successes (P*Q) T = properSeeds (P*Q) a ∪ properSeeds (P*Q) b := by
  ext u
  rw [mem_successes,mem_union]
  constructor
  · rintro ⟨k,hk,h⟩
    let x := (crt (Fact.out : P.Prime) (Fact.out : Q.Prime) lt.ne u).1^(P*Q-1)
    let y := (crt (Fact.out : P.Prime) (Fact.out : Q.Prime) lt.ne u).2^(P*Q-1)
    have localTest (j : ℕ) : u∈properSeeds (P*Q) j ↔ (orderOf x∣j ↔ ¬ orderOf y∣j) := by
      simpa only [x,y,orderOf_dvd_iff_pow_eq_one,←pow_mul] using separates lt j u
    have xp : orderOf x∣a*U := by rw [←pr]; exact order_product_predecessor_dvd (Fact.out : P.Prime) (Fact.out : Q.Prime).pos _
    have yq : orderOf y∣b*V := by
      rw [←qs]
      have div := order_product_predecessor_dvd (Fact.out : Q.Prime) (Fact.out : P.Prime).pos
        (crt (Fact.out : P.Prime) (Fact.out : Q.Prime) lt.ne u).2
      rwa [Nat.mul_comm Q P] at div
    have separate := (localTest k).mp h
    by_cases dk : orderOf x∣k
    · have h' := orient uPrime vPrime aPos aT ut vt cop xp yq hk.1 hk.2 dk (separate.mp dk)
      exact Or.inl ((localTest a).mpr (iff_of_true h'.1 h'.2))
    · have ek : orderOf y∣k := by by_contra v; exact dk (separate.mpr v)
      have h' := orient vPrime uPrime bPos bT vt ut cop.symm yq xp hk.1 hk.2 ek dk
      exact Or.inr ((localTest b).mpr (iff_of_false h'.2 (fun n => n h'.1)))
  · rintro (h|h)
    · exact ⟨a,⟨aPos,aT⟩,h⟩
    · exact ⟨b,⟨bPos,bT⟩,h⟩

/-- The two small multipliers reproduce the whole bounded menu on every
original seed, including both directions of a proper split. -/
theorem two_tests : successes N (2^1010) = properSeeds N 569 ∪ properSeeds N 513 :=
  two_test_reduction ordered L_prime M_prime (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    protection.2.2.2.2.1 protection.2.2.2.2.2 (by decide) (by decide +kernel) (by decide +kernel)

end PrimeFactors.BoundedMultiplierFullWidth
